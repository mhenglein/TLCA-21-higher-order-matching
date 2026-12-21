"""Three exits with two independent letters per later tag. Section 23.3.

Python 3.9+ without -O. These are positive witnesses and controls.
The argument for arbitrary pruned answers is in the paper.

The earlier labels are 0,...,n-1 and the last label is n. The symbol
2*c is Y at label c and 2*c+1 is X there. The low bit therefore flips
when we take the other letter. A singleton (2*a,) encodes an exit
at label a. All subsequent symbols have label strictly greater than a.
"""
from collections import Counter
import sys

from both_chains import request
from both_inclusive import (FIVE, ROW, SEVEN, argument, at_left, b, close, cost,
                            equation_check, exact, g, iterative, last_part, multi,
                            node, normal, order, pair, pruned, seen,
                            source_call, supply, swap, tagged, tags, validate, witness)


def subsets(a, n):
    def post(path):
        start = 2*a+2 if len(path) == 1 else path[-1]+1
        for v in range(start, 2*n+2):
            yield from post(path+(v,))
        yield path
    return post((2*a,))


def skipped(path, cap):
    return (v for v in range(path[0]+2, cap) if v not in path)


def switches(n):
    return tuple((a, row) for a in range(n) for row in (9, 5))


def count(n, extra=()):
    assert len(set(extra)) == len(extra) and set(extra) <= set(switches(n))
    return 4**(n+1)+3+max(0, len(extra)-4)


def allocate(n):
    t, q, i, k = {}, {}, {}, {}
    idx = 0
    for a in range(n):
        for r in (0, 1, 2):
            for path in subsets(a, n):
                if len(path) == 1:
                    (q, i, k)[r][a] = idx
                t[r, path] = idx
                idx += 1
    assert idx+7 == count(n)
    return t, q, i, k


def ending(m, n, extra, labels, xx, yy, i, k):
    """The first three final indices are distinct from the extra tests.
    Place up to four extras just before the return on the short right arm.
    """
    e = labels[n]
    share = min(len(extra), 4)
    start = count(n)-7
    end = count(n, extra)-7

    def step(tagidx, idx, tree):
        a, row = tagidx
        ret = node(k[a], xx[a]) if row == 9 else node(i[a], yy[a])
        return tagged(idx, labels[a], node(idx, yy[a] if row == 9 else xx[a], ret, tree))

    depth = 7*(m-2)
    tail = at_left(last_part(m, e, end), depth, node(k[n-1], xx[n-1]))
    for _ in range(depth):
        tail = tail[2]
    first, left, right = tail
    second, inner, outer = right
    assert first == (end+1, xx[n]) and second == (end+2, yy[n])
    assert outer[0] == (end+2, xx[n])
    for offset in reversed(range(share)):
        idx = end+7-share+offset
        inner = tagged(idx, e, inner)
        outer = step(extra[len(extra)-share+offset], idx, outer)
    tail = first, left, (second, inner, outer)
    for idx in reversed(range(end, end+7-share)):
        tail = tagged(idx, e, tail)
    for idx in reversed(range(start, end)):
        tail = step(extra[idx-start], idx, tail)
    return tail


def make(m, n, extra=()):
    labels = tags(m)
    assert 0 < n < len(labels)
    xx, yy = zip(*(pair(m, w) for w in labels))
    d, blocks = count(n, extra), allocate(n)
    t, q, i, k = blocks
    # Keep every selected switch of n-1 off the last boundary path.
    chosen = tuple(item for item in switches(n) if item in extra)
    ans = ending(m, n, chosen, labels, xx, yy, i, k)

    def primary(v):
        return xx[v//2] if v%2 else yy[v//2]

    def mate(v):
        return primary(v ^ 1)

    for a in reversed(range(n)):
        back = node(k[a-1], xx[a-1]) if a else None

        def side(r, path, v):
            if v <= 2*n+1:
                u = path+(v,)
                return node(t[r, u], primary(v), side(r, u, v+1), side(r, path, v+1))
            s = path[-1]
            later, earlier = None, None if r else back
            for z in skipped(path, 2*n+2):
                idx = t[r, seen(path, z)]
                rest = later if z > s else earlier
                item = (node(idx, mate(z), rest) if (z ^ 1) in path
                        else node(idx, mate(z), None, rest))
                if z > s:
                    later = item
                else:
                    earlier = item
            # The terminal first handles the last selected symbol,
            # then a return at this exit or the skipped symbols.
            if s == 2*a:
                if r == 2:
                    return node(i[a], yy[a], None, node(k[a], xx[a], later))
                if r == 1:
                    return node(i[a], yy[a], node(q[a], xx[a]), later)
                return node(i[a], yy[a], node(q[a], xx[a], back, later))
            if r == 2:
                right = node(i[a], yy[a], None, node(k[a], xx[a], earlier))
            elif r == 1:
                right = node(i[a], yy[a], node(q[a], xx[a]), earlier)
            else:
                right = node(i[a], yy[a], node(q[a], xx[a], earlier))
            if (s ^ 1) in path:
                return node(t[r, path], mate(s), right, later)
            return node(t[r, path], mate(s), later, right)

        for r in (2, 1, 0):
            if r == 2:
                ans = node(k[a], yy[a], side(2, (2*a,), 2*a+2), ans)
            if r == 1:
                left = node(q[a], yy[a], side(0, (2*a,), 2*a+2), side(1, (2*a,), 2*a+2))
                ans = node(i[a], xx[a], left, ans)
            ans = tagged(t[r, (2*a,)], labels[a], ans)
            for path in reversed(list(subsets(a, n))):
                if len(path) > 1:
                    ans = tagged(t[r, path], labels[path[-1]//2], ans)
    pruned(ans, m, d)
    return d, ans, blocks


def inputs(m, n, blocks, extra=()):
    t, q, i, k = blocks
    labels = tags(m)
    d = count(n, extra)

    def test(active):
        assert n in active
        return multi(m, {labels[z]: v for z, v in active.items()})

    for a in range(n):
        later = range(a+1, n+1)
        for row, (core, idx) in enumerate(zip(FIVE, (i, i, q, q, i, i, k, k, k)), 1):
            if row in (5, 9):
                continue
            rules = {v: "DD" if row in (1, 3, 7) else "RR" for v in later}
            rules[a] = core
            yield ("ordinary", a, row), test(rules), idx[a]
        if a:
            z = {v: "RR" for v in later}
            z[a-1] = ('r-', '!r')
            z[a] = ('+ll', '+ll')
            yield ("root-age", a), test(z), k[a-1]

        for r in (0, 1, 2):
            first = [('l-', 'l-'), ('l-', 'r-'), ('r-', 'l-')][r]
            variants = [
                [("root", ('+ll', '!l'), q[a]), ("extra", ('!l', '*l-'), i[a])],
                [("root", ('!l', '*r-'), i[a]), ("extra", ('+ll', '!r'), q[a])],
                [("root", ('+rr', '!l'), k[a]), ("extra", ('!r', 'l-'), i[a])],
            ]
            for path in subsets(a, n):
                u = path[-1]
                target = t[r, path]
                syms = range(2*a+2, 2*n+2)

                def direction(v, prefix=path):
                    return "l" if v in prefix else "r"

                def specify(root, fields, prefix=path):
                    info = {a: root}
                    for v in later:
                        x, y = 2*v+1, 2*v
                        if x in fields or y in fields:
                            info[v] = (fields[x], fields[y])
                        else:
                            info[v] = (direction(x, prefix)+direction(y, prefix)).upper()
                    return info

                words = {v: direction(v)+"-" for v in syms}
                if len(path) == 1:
                    if r == 0:
                        yield ("empty-self", r, path), test(specify(variants[0][0][1], {})), target
                    start = [('+ll', 'l!'), ('l!', 'r-'), ('+rr', 'l!')][r]
                    yield ("late", r, path), test(specify(start, words)), target
                    continue
                parent = path[:-1]
                s = parent[-1]
                trial = {v: words[v] if v < u else "!" if v == u else "-" for v in syms}
                yield ("witness", r, path), test(specify(first, trial)), target
                for role, base, index in variants[r]:
                    yield (role, r, path), test(specify(base, {})), index
                self_words = {u: "!l", u ^ 1: "*"+direction(u ^ 1)+"-"}
                yield ("self", r, path), test(specify(first, self_words)), target
                words[u] = "l!"
                yield ("late", r, path), test(specify(first, words)), target

                root = first
                beta = {u: "!r", u ^ 1: "+rr"}
                if s == 2*a:
                    root = [('+ll', 'l+lr'), ('l+lr', '*r-'), ('+rr', 'l+ll')][r]
                else:
                    # If s and u are complementary, both specific readings apply.
                    beta[s] = "l+l"+("r" if (s ^ 1) in parent else "l")
                    if (s ^ 1) != u:
                        beta[s ^ 1] = direction(s ^ 1, parent)+"-"
                yield ("older", r, path), test(specify(root, beta, parent)), target

                def ordered(p=None):
                    slots = {}
                    for v in [u] if p is None else [u, p]:
                        slots[v] = "+"+direction(v)+direction(v ^ 1)
                        slots[v ^ 1] = "+"+direction(v ^ 1)+direction(v)
                    if p is not None:
                        slots[p] = "!r"
                    return slots
                if a or r:
                    root = [('+ll', '+ll'), ('+ll', '!r'), ('!r', 'l-')][r]
                    req = specify(root, ordered())
                    if not r:
                        req[a-1] = ('r-', '!r')
                    prev = (q[a] if r == 1 else i[a]) if r else k[a-1]
                    yield ("younger", r, path), test(req), prev
                for p in skipped(path, u):
                    z = specify(["LL", "LR", ('+rr', '+ll')][r], ordered(p))
                    yield ("separate", r, path, p), test(z), t[r, seen(path, p)]

    yield ("last-age",), test({n-1: ('r-', '!r'), n: ('+ll', '+ll')}), k[n-1]
    shifts = (1, 1, 1, 4, 4, 4, 2, 3, 5, 2, 3, 2, 1, 2, 2)
    for row, (core, shift) in enumerate(zip(SEVEN, shifts), 1):
        yield ("last", row), supply(m, labels[n], argument(core)), d-7+shift
    for a, row in extra:
        rules = {v: ('r-', 'r-') for v in range(a+1, n+1)}
        rules[a] = FIVE[row-1]
        yield ("plus", a, row), test(rules), k[a] if row == 9 else i[a]



def comparisons(m, n, expected):
    d, tree, blocks = make(m, n)
    t, q, i, k = blocks
    counts = Counter()

    def control(label, u, older, younger):
        assert older < younger
        term = witness(m, d, swap(tree, older, younger))
        value = close(term, u)
        assert not exact(value), (label, older, younger)
        counts[label[0]] += 1

    for label, u, _ in inputs(m, n, blocks):
        if label[0] == 'older':
            _, r, path = label
            control(label, u, t[r, path], t[r, path[:-1]])
        elif label[0] == 'younger':
            _, r, path = label
            a = path[0]//2
            prev = (i[a] if r == 2 else q[a]) if r else k[a-1]
            control(label, u, prev, t[r, path])
        elif label[0] == 'separate':
            _, r, path, p = label
            left = seen(path, p)
            control(label, u, t[r, left], t[r, path])
        elif label[0] == 'root-age':
            a = label[1]
            control(label, u, k[a-1], q[a])
            control(label, u, k[a-1], i[a])
        elif label[0] == 'last-age':
            for j in (d-7, d-6, d-5):
                control(label, u, k[n-1], j)
    assert sum(counts.values()) == expected
    print('order reversals rejected', counts, sum(counts.values()))


def mate_controls():
    """Compare a restored opposite field with the same letter in a fresh block."""
    def x(idx, child=None):
        return node(idx, 0, child)

    def y(idx, child=None):
        return node(idx, 1, child)

    for turn in ('l', 'r'):
        def start(idx, rest):
            return node(idx, 1, rest) if turn == 'l' else node(idx, 1, None, rest)

        for word, after in [('!', None), ('l!', y(0)), ('!l', y(0))]:
            fields = word, ('*' if word == '!l' else '')+turn+'-'
            u = request(*fields)
            for d, wanted in [(1, False), (2, True)]:
                t = start(d-1, x(0, after))
                value = close(witness(2, d, t), u)
                assert exact(value) == (normal(value) == normal(ROW)) == wanted
    print('same and fresh block controls', 12)


def mixed_control():
    """A skipped Y whose X was selected must pass left on the way to a pin."""
    m, n = 3, 2
    d, tree, blocks = make(m, n)
    t = blocks[0]
    wanted = ('separate', 0, (0, 5), 2)
    _, u, pin = next(it for it in inputs(m, n, blocks) if it[0] == wanted)
    assert source_call(m, d, tree, u) == pin == t[0, (0, 2)]
    test = (t[0, (0, 4)], pair(m, tags(m)[2])[0])
    count_changes = 0

    def change(v):
        nonlocal count_changes
        if v is None:
            return None
        head, left, right = v
        if head == test and left is not None and right is None:
            count_changes += 1
            return head, None, left
        return head, change(left), change(right)

    wrong = change(tree)
    assert count_changes == 1
    pruned(wrong, m, d)
    value = close(witness(m, d, wrong), u)
    assert not exact(value) and not iterative(value)
    print("mixed direction control rejected")


def layout(n):
    t, q, i, k = allocate(n)
    assert sorted(t.values()) == list(range(count(n)-7))
    for a in range(n):
        assert q[a] < i[a] < k[a]
        if a:
            assert k[a-1] < q[a]
        for r in (0, 1, 2):
            assert t[r, (2*a,)] == (q, i, k)[r][a]
            for path in subsets(a, n):
                if len(path) == 1:
                    continue
                u = path[-1]
                idx = t[r, path]
                assert idx < t[r, path[:-1]] <= k[a]
                assert idx < (q[u//2] if u//2 < n else k[n-1])
                if r or a:
                    prev = (i[a] if r == 2 else q[a]) if r else k[a-1]
                    assert prev < idx
                for p in skipped(path, u):
                    assert t[r, seen(path, p)] < idx
    print('earlier, base, with switches', n, count(n), count(n, switches(n)))


def run(m, n, expected, extra=(), product=False):
    d, tree, blocks = make(m, n, extra)
    ans = witness(m, d, tree)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    cases = list(inputs(m, n, blocks, extra))
    assert len(cases) == expected
    print('slots, earlier, extras, calls, requests', m, n, len(extra), d, expected)
    for label, u, idx in cases:
        validate(u, {b, g})
        assert order(u.ty) == 4
        value = close(ans, u)
        assert exact(value), label
        if m == 3:
            assert iterative(value, limit=4_000_000), label
            assert source_call(m, d, tree, u) == idx, label
    if product:
        t = blocks[0]
        a = 2*n-2
        other = swap(tree, t[0, (a, a+2, a+3)], t[0, (a, a+2)])
        wrong = witness(m, d, other)
        equation_check([u for _, u, _ in cases], ans, wrong, d, product_limit=70_000_000)
    print('passed', expected, 'including sources' if m == 3 else 'head only')



def large_source(m, d, tree, u, limit=32_000_000):
    """Mark guards by their written source, as in both_strict.source_call.
    Use linked environments and omit unused arguments as in both_landmarks.
    """
    from bounded_returns import G, P, Term, lam, p
    from lists_prepare import replace
    from prefix_three import emit

    names = [Term(G, 'var') for _ in range(d)]
    indices = {v: i for i, v in enumerate(names)}

    def build(fs):
        if len(fs) == d:
            return emit(tree, fs, b)
        arg = replace(u, {g: names[len(fs)]})
        return arg(lam([P]*m, lambda *vs: build(fs+(vs,))))

    used = set()

    def references(v):
        if v.head == 'var':
            used.add(v)
        elif v.head == 'lam':
            references(v.args[1])
        else:
            references(v.args[0])
            references(v.args[1])

    term, env, stack = build(()), None, []
    references(term)
    found = None
    for steps in range(1, limit+1):
        if term.head == 'app':
            term, a = term.args
            stack.append((a, env))
        elif term.head == 'lam':
            v, term = term.args
            arg = stack.pop()
            if v in used:
                env = (v, arg, env)
        elif term is p:
            assert found is not None and not stack
            return found, steps
        elif term in indices:
            assert found is None and len(stack) == 1
            found = indices[term]
            term, env = stack.pop()
            stack.append((p, None))
        else:
            assert term is not b
            while env is not None and env[0] is not term:
                env = env[2]
            assert env is not None
            term, env = env[1]
    raise RuntimeError('source step budget exceeded')


def sample():
    """Exercise all switches and the last group with four shared indices.
    Also select mixed X/Y assignments on the earlier exits.
    """
    m, n = 4, 3
    extra = switches(n)
    d, tree, blocks = make(m, n, extra)
    assert make(m, n, extra[::-1]) == (d, tree, blocks)
    ans = witness(m, d, tree)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d == 261
    wanted = {('separate', r, (0, 3, 5, 7), p) for r in range(3) for p in (2, 4, 6)}
    wanted |= {('older', r, (0, 2, 5, 7)) for r in range(3)}
    wanted |= {('late', r, (0, 4, 7)) for r in range(3)}
    wanted |= {('self', r, (0, 2, 5, 7)) for r in range(3)}
    # In the next case the parent and child are the two letters of one label.
    wanted |= {('older', r, (0, 6, 7)) for r in range(3)}
    types = Counter()
    longest = 0
    for label, u, idx in inputs(m, n, blocks, extra):
        if label[0] not in ('last-age', 'last', 'plus') and label not in wanted:
            continue
        validate(u, {b, g})
        got, steps = large_source(m, d, tree, u)
        assert got == idx, (label, got, idx)
        types[label[0]] += 1
        wanted.discard(label)
        longest = max(longest, steps)
    assert not wanted and sum(types.values()) == 43
    print('sample at 261 calls, sources, longest', types, longest)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    sys.setrecursionlimit(max(5500, sys.getrecursionlimit()))
    mate_controls()
    mixed_control()
    for size in (1, 2, 3, 5, 7):
        layout(size)
    run(3, 1, 90, product=True)
    run(3, 2, 456, product=True)
    run(3, 2, 460, extra=switches(2), product=True)
    run(4, 2, 460, extra=switches(2))
    comparisons(3, 1, 21)
    comparisons(3, 2, 152)
    comparisons(4, 2, 152)
    sample()
