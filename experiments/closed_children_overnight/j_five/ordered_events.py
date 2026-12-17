"""The finite game of ordered_events.md. All checks are small Python 3.9 tests."""
from itertools import combinations, product


# sizes[i][d] is the number of places at type i on line d.
# needs[i] lists requests. An alternative (j, inequalities) targets type j.
# (d, p, sign, q) means parent p < child q for sign=1, > for sign=-1.
def compatible(src, dst, inequalities):
    for d, a in enumerate(src):
        edges = {((i, p), (i, p+1)) for i, n in enumerate((a, dst[d]))
                 for p in range(n-1)}
        for k, p, sign, q in inequalities:
            if k == d:
                x, y = (0, p), (1, q)
                edges.add((x, y) if sign == 1 else (y, x))
        while edges:
            lo, hi = (set(xs) for xs in zip(*edges))
            roots = lo - hi
            if not roots:
                return False
            edges = {(x, y) for x, y in edges if x not in roots}
    return True


def game(sizes, needs, root=0):
    """Reachable states only. Return winning flag, state count and descent count."""
    nd = len(sizes[0])
    assert nd and len(needs) == len(sizes)
    assert all(len(s) == nd and all(n >= 0 for n in s) for s in sizes)
    ok = {}
    for i, rs in enumerate(needs):
        for req in rs:
            for j, cs in req:
                assert all(0 <= d < nd and sign in (-1, 1) and
                           0 <= p < sizes[i][d] and 0 <= q < sizes[j][d]
                           for d, p, sign, q in cs)
                ok[i, j, cs] = compatible(sizes[i], sizes[j], cs)

    start = (root, 0, 0)
    edges = {}
    pending = [start]
    while pending:
        s = i, turn, pos = pending.pop()
        if s in edges:
            continue
        d = turn//2
        sign = 1 if turn % 2 == 0 else -1
        edges[s] = []
        for req in needs[i]:
            options = set()
            for j, cs in req:
                if not ok[i, j, cs]:
                    continue
                targets = [q if sign == 1 else sizes[j][d]-1-q
                           for k, p, r, q in cs if k == d and r == sign and
                           (p if sign == 1 else sizes[i][d]-1-p) >= pos]
                if targets:
                    new = (j, turn, min(targets))
                else:
                    new = (j, (turn+1) % (2*nd), 0)
                pending.append(new)
                options.add((not targets, new))
            edges[s].append(options)

    z = set(edges)
    depth = 0
    while True:
        x = set()
        while True:
            more = {s for s in z-x if all(
                any(new in (z if br else x) for br, new in req)
                for req in edges[s])}
            if not more:
                break
            x.update(more)
        if x == z:
            return start in z, len(edges), depth
        z = x
        depth += 1


def grid(sizes, needs, height, root=0):
    """Independent exact question with given coordinate range, no game or cycle test."""
    available = [list(product(*(combinations(range(height), n) for n in s)))
                 for s in sizes]

    def ok(i, a):
        return all(any(all(sign*(b[d][q]-a[d][p]) > 0 for d, p, sign, q in cs)
                       for j, cs in req for b in available[j]) for req in needs[i])

    while True:
        reduced = [[a for a in vals if ok(i, a)] for i, vals in enumerate(available)]
        if reduced == available or not reduced[root]:
            return bool(reduced[root])
        available = reduced


def choice(j, signs):
    return j, tuple((d, 0, s, 0) for d, s in enumerate(signs) if s)


def tests():
    single = ((1, 1),)
    one = [choice(0, signs) for signs in product((-1, 0, 1), repeat=2)]
    up, down = choice(0, (1, 1)), choice(0, (-1, -1))
    # Alternating two choices can witness every request. Requiring both fails.
    assert game(single, [[(up, down)]])[0]
    assert not grid(single, [[(up, down)]], 1)
    assert grid(single, [[(up, down)]], 2)
    assert not game(single, [[(up,), (down,)]])[0]
    assert not game(single, [[(down,)]])[0]  # checking just increases would accept
    assert game(((0,),), [[((0, ()),)]])[0]
    assert not game(((0,),), [[()]])[0]

    # A child interval strictly inside its parent. Both ends need monitoring.
    two = ((2,),)
    inner = (0, ((0, 0, 1, 0), (0, 1, -1, 1)))
    outer = (0, ((0, 0, -1, 0), (0, 1, 1, 1)))
    assert not game(two, [[(inner,)]])[0]
    assert game(two, [[(inner, outer)]])[0]
    assert not grid(two, [[(inner, outer)]], 3)
    assert grid(two, [[(inner, outer)]], 4)

    # All pairs of up to two replies on two lines. Also try two requests.
    reqs = [*combinations(one, 1), *combinations(one, 2)]
    families = [(single, [rs], 3) for n in (1, 2) for rs in combinations(reqs, n)]
    # All comparisons on two ordered places of each endpoint on one line.
    # Test each singly, with a reverse alternative and with a return edge.
    for vals in product((-1, 0, 1), repeat=4):
        cs = tuple((0, k//2, s, k % 2) for k, s in enumerate(vals) if s)
        rev = tuple((d, q, -s, p) for d, p, s, q in cs)
        families.append((two, [[((0, cs),)]], 4))
        families.append((two, [[((0, cs), (0, rev))]], 4))
        families.append((two*2, [[((1, cs),)], [((0, rev),)]], 4))

    wins = unknown = 0
    for sizes, needs, height in families:
        answer = game(sizes, needs)[0]
        found = grid(sizes, needs, height)
        assert not found or answer, (sizes, needs)
        if answer and not found:
            found = grid(sizes, needs, 6)
        wins += answer
        unknown += answer and not found
    assert (len(families), wins, unknown) == (1278, 433, 0)
    return len(families), wins, unknown


if __name__ == "__main__":
    print("games, wins, wins without small witness", tests())
