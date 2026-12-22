"""Local scan vs assignment enumeration for synthetic least tuples, Python 3.9+."""

from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")
D, H = -1, -2


def shapes(slots):
    yield None
    for s, arity in slots:
        rest = tuple(shapes(tuple(a for a in slots if a[0] != s)))
        for arms in product(rest, repeat=arity):
            yield s, arms  # arity zero gives a node with no children


def extends(t, u):
    return t is None or (
        u is not None
        and t[0] == u[0]
        and all(extends(x, y) for x, y in zip(t[1], u[1]))
    )


def follow(t, assignment):
    path = ()
    while t is not None:
        slot, children = t
        d = assignment[slot]
        if d < 0:
            return d
        path += (d,)
        t = children[d]
    return path


def scan(rows):
    _, k, _, rho = rows[0]
    for T, j, v, xi in rows[1:]:
        w = follow(T[k], rho)
        if w == D:
            return True
        if k != j or w != v:
            return False
        if any(a != b and min(a, b) >= 0 for a, b in zip(rho, xi)):
            return False
        rho = tuple(map(max, rho, xi))
    return True


def invariant(column):
    # Every projection continues unchanged. H and D shift to the same miss.
    return (D in column or (column[0] >= 0 and len(set(column)) == 1)) and all(
        a < 0 or a == b for a, b in zip(column, column[1:])
    )


def hit(row, j, assignment):
    T, k, v, xi = row
    outcome = follow(T[j], assignment)
    if outcome == H:
        return True
    if outcome == D or k != j or v != outcome:
        return False
    # The guard of the least successful tuple checks all prescribed directions.
    return all(d == D or d == x for d, x in zip(xi, assignment))


def check(signature, n=3):
    profiles = list(
        product(*(tuple(shapes(tuple(enumerate(slots)))) for slots in signature))
    )

    def options(T):
        yield (T, None, None, None)  # base success
        for k, slots in enumerate(signature):
            for xi in product(*(range(D, s) for s in slots)):
                v = follow(T[k], xi)
                if v != D:
                    yield (T, k, v, xi)

    choices = {t: tuple(options(t)) for t in profiles}
    larger = {
        t: [u for u in profiles if all(extends(x, y) for x, y in zip(t, u))]
        for t in profiles
    }

    def chains(prefix):
        if len(prefix) == n:
            yield prefix
        else:
            for t in larger[prefix[-1]] if prefix else profiles:
                yield from chains(prefix + (t,))

    # Enumerate invariant assignments independently of the scan, including
    # initial H, later actual misses and arity-zero columns. Use masks for speed.
    matrices = []
    for slots in signature:
        cols = [
            [c for c in product(range(H, s), repeat=n) if invariant(c)] for s in slots
        ]
        matrices.append([tuple(zip(*cs)) if cs else ((),) * n for cs in product(*cols)])

    @lru_cache(None)
    def mask(row, j, i):
        return sum(1 << l for l, m in enumerate(matrices[j]) if hit(row, j, m[i]))

    def possible(rows, j):
        bits = -1
        for i, row in enumerate(rows):
            bits &= mask(row, j, i)
        return bool(bits)

    yes = no = 0
    for ts in chains(()):
        for rows in product(*(choices[t] for t in ts)):
            if rows[0][1] is None:
                continue
            actual = any(possible(rows, j) for j in range(len(signature)))
            assert actual == scan(rows), (signature, rows, actual)
            if actual:
                yes += 1
            else:
                no += 1
    print(signature, "accepted", yes, "rejected", no, "disagreements 0")


for sig in (((2, 2),), ((2, 0), (1,)), ((), (0,)), ((3,), (0, 1))):
    check(sig)
