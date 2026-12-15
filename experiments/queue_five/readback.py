"""A syntax-only recognizer for the predicted successful substitutions.

This inspects the replacement, without applying any supplied interpretation.
Input is beta-normal with operation parameters, their child abstractions
and any nontrivial fields and references fully exposed. A field or tag
variable is also accepted in eta-short form.
"""
from stlc import B, D, O


class Reject(Exception):
    pass


def require(p):
    if not p:
        raise Reject()


def lambdas(t, n):
    names = []
    for _ in range(n):
        require(t.op == "l")
        names.append(t.left)
        t = t.right
    return tuple(names), t


def application(t):
    args = []
    while t.op == "@":
        args.append(t.right)
        t = t.left
    require(t.op == "v")
    return t, tuple(reversed(args))


def strip(t, ops, ends=(), side=None):
    """Read just a single path, stripping moves without opening any arguments."""
    trail, steps = [], []
    while True:
        h, args = application(t)
        if h in ops:
            ins = ops[h]
            if ins.op == "=":
                return steps + [(ins, args, ())], trail, None
            fresh, t = lambdas(args[-1], len(ins.child()))
            steps.append((ins, args[:-1], fresh))
        elif h in ends:
            return steps, trail, h
        elif h.ty == D:
            require(side is None)
            trail.append(h)
            t = args[0]
        elif h.ty == B:
            require(side is not None)
            trail.append(h)
            t = args[side]
        else:
            raise Reject()


def letters(t, ops, side=None):
    if t.op == "v":
        return [t]
    ends, body = lambdas(t, 1 if side is None else 2)
    require(all(z.ty == O for z in ends))
    _, trail, leaf = strip(body, ops, ends, side)
    require(leaf is ends[side or 0])
    return trail


def read(e, answer, structural=False):
    """Return the active trace with tag uses, or None for a malformed answer."""
    try:
        names, term = lambdas(answer, len(e.params))
        ops = dict(zip(names[:-5], e.ops))
        steps, trail, leaf = strip(term, ops)
        require(not trail and leaf is None and steps)
        frames = [names[-5:]] + [fresh for _, _, fresh in steps[:-1]]
        levels = {tuple(entry[:4]): index for index, entry in enumerate(frames)}
        cursor = len(steps) - 1
        result = []
        while True:
            ins, args, fresh = steps[cursor]
            fields = [letters(field, ops) for field in args[:4]]
            require(all(len(word) == 1 for word in fields))
            dest = levels.get(tuple(word[0] for word in fields))
            require(dest is not None and dest <= cursor)
            refs = []
            for address in args[4:]:
                seq = letters(address, ops, 0)
                require(seq and letters(address, ops, 1))
                refs.append(seq)
            result.append((ins, refs, fresh[4:]))
            if not dest:
                break
            cursor = dest - 1
        result.reverse()
        seen = {names[-1]}
        for _, refs, tags in result:
            require(all(t in seen for seq in refs for t in seq))
            seen.update(tags)
        if not structural:
            q, bits, state = e.machine.start, [], names[-1]
            up = down = 0
            for ins, refs, tags in result:
                require(ins.state == (q, up, down))
                require(refs[0] == [state])
                if ins.op == "=":
                    require(q in e.machine.final and not bits)
                    continue
                if ins.op == "+":
                    bits.append((ins.bit, tags[1]))
                    up ^= 1
                else:
                    require(bits and (bits[0][0], [bits[0][1]]) == (ins.bit, refs[1]))
                    bits.pop(0)
                    down ^= 1
                state = tags[0]
                q = e.machine.step(q, ins.op, ins.bit)
        return [ins for ins, _, _ in result]
    except Reject:
        return None
