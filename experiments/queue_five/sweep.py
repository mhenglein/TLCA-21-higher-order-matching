"""Small finite differential tests, without a decision claim.

Compare the head reduction of the typed row terms to stripping and
reading the substitution directly. All successes are checked against
the full Church product as well.
"""
from itertools import product
from random import Random

from adversary import END, ONE, PAIR, PUT, UNREACHABLE, WRONG, chain, raw, unary, verify
from equation import SLOT, Equation
from stlc import D, I, O, arrow, lam, var


def report(e, terms, title):
    count = shapes = hits = 0
    for t in terms:
        count += 1
        errors = verify(e, t)
        shapes += not errors or errors[0][0][0] == "word"
        if not errors:
            assert e.matches(t)
            hits += 1
    print(title, count, "structure", shapes, "hits", hits, flush=True)
    return count, shapes, hits


def repeated(e):
    # Up to three moves, all four fields take the same arbitrary
    # earlier-frame word (possibly empty), independently at each step.
    # Make the references point at the root state so full successes
    # can only be empty runs.
    for n in range(4):
        domains = [list(word for length in range(3)
                       for word in product(range(j + 1), repeat=length))
                   for j in range(n + 1)]
        for words in product(*domains):
            def alter(j, u, v, frames, tags, ops):
                for i in SLOT:
                    u[i] = unary([frames[l][i] for l in words[j]])
                v[0] = tags[0][0]
            yield raw(e, [PUT] * n + [END], alter=alter)


def patterns(e):
    # A genuinely different forwarding map in each field.
    for put in product(range(2), repeat=4):
        for end in product(range(3), repeat=4):
            yield raw(e, chain(), parent=[0, put, end])


def trees(e):
    # Mutate the two addresses of the get. Off the two extreme paths
    # a function is free to use other earlier variables.
    indices = list(range(3))
    shapes = [None] + [(i,) for i in indices] + list(product(indices, repeat=2))

    def term(pool, path, rev, swapped):
        def apply(l, r):
            if not path:
                return r if swapped else l
            t = r if swapped else l
            for i in reversed(path[1:]):
                t = pool[i](t, r)
            return pool[path[0]](t, pool[rev](l, r))
        return lam((O, O), apply)

    for state, datum in product(shapes, repeat=2):
        for branch in indices:
            for swapped in (False, True):
                def alter(j, u, v, frames, tags, ops):
                    if j == 1:
                        pool = [p for row in tags for p in row]
                        v[:] = [term(pool, state, branch, False),
                                term(pool, datum, branch, swapped)]
                yield raw(e, chain(), alter=alter)


def random_terms(e, seq, count, rng):
    # Arbitrary moves behind lambdas can end at an old or current
    # ground variable. Hidden stops and rigid heads can also occur.
    stops = [i for i, s in enumerate(e.ops) if s.op == "="]
    steps = [i for i, s in enumerate(e.ops) if s.op != "="]
    rigid = var(arrow(D, O))

    def alter(j, u, v, frames, tags, ops):
        if j != focus:
            return

        def ground(depth, field_rows, tag_rows, ends):
            branch = rng.randrange(10 if depth else 3)
            if branch < 3:
                return rng.choice(ends)
            if branch == 3:
                return rigid(I)
            if branch < 6:
                field = rng.choice(rng.choice(field_rows))
                return field(ground(depth-1, field_rows, tag_rows, ends))
            if branch == 6:
                p = rng.choice(rng.choice(tag_rows))
                return p(*(ground(depth-1, field_rows, tag_rows, ends) for _ in range(2)))

            idx = rng.choice(stops if branch == 7 else steps)
            ins = e.ops[idx]
            args = list(rng.choice(field_rows))
            for i in rng.sample(range(4), rng.randrange(3)):
                args[i] = lam((O,), lambda z: ground(depth-1, field_rows, tag_rows,
                                                     ends + [z]))
            refs = [rng.choice(rng.choice(tag_rows)) for _ in ins.request]
            if rng.randrange(2):
                refs[0] = lam((O, O), lambda l, r: ground(depth-1, field_rows, tag_rows,
                                                         ends + [l, r]))
            if ins.op == "=":
                return ops[idx](*args, *refs)

            def child(*fresh):
                return ground(depth-1, field_rows + [fresh[:4]],
                              tag_rows + [fresh[4:]], ends)
            return ops[idx](*args, *refs, lam(ins.child(), child))

        if rng.randrange(3) != 0:
            i = rng.randrange(4)
            old = u[i]
            rhs = rng.randrange(3)

            def body(z):
                t = ground(4, frames, tags, [z])
                if rhs == 0:
                    return old(t)
                if rhs == 1:
                    return t
                idx = rng.choice(steps)
                ins = e.ops[idx]
                # A reference to a captured input can cut off the
                # body before a different fresh field is evaluated.
                args = list(frames[-1])
                args[i] = lam((O,), lambda y: old(z) if rng.randrange(2) else old(y))
                return ops[idx](*args, *[tags[0][0]] * len(ins.request),
                                lam(ins.child(), lambda *q: q[i](t)))
            u[i] = lam((O,), body)
        else:
            i = rng.randrange(len(v))
            old = v[i]

            def body(l, r):
                t = ground(4, frames, tags, [l, r])
                return rng.choice([old(l, t), old(t, r), t])
            v[i] = lam((O, O), body)

    for _ in range(count):
        focus = rng.randrange(len(seq))
        yield raw(e, seq, alter=alter)


def main():
    rng = Random(521215)
    e = Equation(ONE)
    report(e, repeated(e), "frame words")
    report(e, patterns(e), "field choices")
    report(e, trees(e), "reference trees")
    report(e, random_terms(e, chain(), 1600, rng), "one state")
    for name, machine, seq in [
        ("no access", UNREACHABLE, [((1, 0, 0), "=", 0)]),
        ("accepted", PAIR, chain(after=1, finish=2)),
        ("wrong bit", WRONG, chain(after=1, finish=2, take=0)),
    ]:
        e = Equation(machine)
        report(e, random_terms(e, seq, 600, rng), name)


if __name__ == "__main__":
    main()
