"""Bounded tests of turns.md, using the typed evaluator in ../check.py."""
from itertools import combinations, permutations, product

from insertion import observe
from joint import C
from lists import comp
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word

Y = arrow(S, S, S, C, o)


def extends(lists):
    names = sorted(set().union(*lists))
    # Deliberately enumerate all orders on this tiny alphabet.
    return any(all(tuple(v for v in perm if v in xs) == xs for xs in lists)
               for perm in permutations(names))


def admissible(stops, passes):
    if not extends(passes):
        return False
    return not any(v in p and w in p and p.index(w) < p.index(v)
                   for p in passes for s in stops for v, w in combinations(s, 2))


def geometry():
    cases = stable = changes = turns = cycle = 0
    for raw in product(codes(3), repeat=3):
        # Two actual stops. A third track passes this placement.
        stops, passes = raw[:2], raw[2:]
        if not admissible(stops, passes):
            continue
        for a, b in product(*stops):
            xs = (stops[0][:stops[0].index(a)+1],
                  stops[1][:stops[1].index(b)+1], passes[0])
            readers = {v: {i for i, y in enumerate(xs) if v in y} for v in range(3)}
            loss = min(len(readers[a]), len(readers[b])) < 3
            cases += 1
            if loss or a != b:
                changes += 1
                if not loss:
                    # No loss, but the two marks part company.
                    assert len(readers[a] & readers[b]) == 3
                    assert not extends(stops)
                continue
            stable += 1
            turns += not extends(raw)
            assert a == b and all(a in x for x in xs)
            left = set().union(*(x[:x.index(a)] for x in xs))
            right = set().union(*(x[x.index(a)+1:] for x in xs))
            assert left.isdisjoint(right)
            for i, x in enumerate(xs):
                assert all(i in readers[v] for v in x)
                assert tuple(v for v in x if v in left) + (a,) == x[:x.index(a)+1]
                assert i == 2 or x[-1] == a
    for s, p, q in product(codes(3), repeat=3):
        if admissible([s], [p, q]) and not extends([s, p, q]):
            cycle += 1
    assert stable and changes and turns and cycle
    assert not admissible([], [(0, 1), (1, 0)])
    assert not admissible([(0, 1)], [(1, 0)])
    assert admissible([(0, 1), (1, 0)], [])
    # Both see both successors, even after clipping to their own last one.
    assert not extends([(0, 1), (1, 0)])
    print(cases, "marked layouts,", stable, "stable,", changes, "changes,",
          turns, "stable with disagreement,", cycle, "mixed cycles")


def supply(t, first, b):
    def body(a, f, w, c):
        if t == "d":
            return c(I, lam([o], lambda x: f(a(w(x)))))
        if t == "t":
            return c(I, K(f(a(w(b)))))
        if t == "u":
            return c(I, K(a(f(w(b)))))
        if t == "v":
            return c(I, w)
        if t == "r" or (t == "s" and first):
            return c(I, lam([o], lambda x: w(a(f(x)))))
        assert t == "s"
        return c(f, lam([o], lambda x: w(a(x))))
    return lam([S, S, S, C], body)


def probe_tests():
    count = 0
    for t in "dtuvrs":
        for first in (False, True):
            for rho in codes(2):
                result = observe(3, lambda b, p, z, a, f, w:
                                 supply(t, first, b)(a, f, w, lam([S,S],
                                     lambda *vs: word(rho, vs, z))))
                expected = {
                    'd': (1,0,2), 't': (1,0,2), 'u': (0,1,2),
                    'v': (2,), 'r': (2,0,1), 's': (2,0,1) if first else (2,0)
                }[t]
                if t == "s" and not first:
                    ls = ((1,), expected)
                    xs = tuple(i for j in rho for i in ls[j])
                else:
                    xs = expected if 1 in rho else ()
                assert result == (xs, 'Z' if t in 'tu' and 1 in rho else 'I')
                count += 1
    print(count, "typed probes")


def witness(parent):
    """0-based parents, root marked -1. A_i,F_i have levels 2i,2i+1 in readings."""
    n = len(parent)
    assert parent[0] == -1 and all(0 <= parent[i] < i for i in range(1,n))

    def root(y0, y, e, *values):
        def lower(i, mark, pending):
            if i < 0:
                return e(mark)
            anchor = comp([values[2*i]] + [pending[j] for j in range(i+1,n)
                                            if parent[j] == i])
            def body(u, v):
                return lower(i-1, v, {**pending, i:u})
            return (y0 if i == 0 else y)(anchor, values[2*i+1], mark,
                                         lam([S,S], body))
        return lower(n-1, values[-1], {})
    return lam([Y, Y, arrow(S,o)]+[S]*(2*n+1), root)


def execute(x, t, b, z, vals, g=None):
    e = lam([S], lambda a: g(a) if t == "d" else a(z))
    return x(supply(t, True, b), supply(t, False, b), e, *vals)


def closed(x, n, tracks):
    family = []
    for t in "d"+tracks:
        def body(b, g, p):
            vals = [I]*(2*n)+[I if t == 'd' else K(p)]
            return execute(x, t, b, b, vals, g)
        row = read(body, t != 'd')
        check_row(row, True)
        family.append(row)
    assert normal(pack(family)) == normal(J)
    return len(family)


def check_typed():
    total = reads = rows = packed = 0
    assert order(Y) == 4 and order(J.ty) == 4
    for n in range(1,7):
        for parent in product([-1], *(range(i) for i in range(1,n))):
            x = witness(parent)
            assert order(x.ty) == 5
            total += 1
            forward = tuple(k for i in range(n) for k in (2*i+1, 2*i))
            s = [2*n]
            for i in reversed(range(n)):
                s.append(2*i)
                s.extend(2*j+1 for j in range(i+1,n) if parent[j] == i)
                if i == 0:
                    s.append(1)
            wanted = dict(t=(forward+(2*n,), 'Z'),
                          r=((2*n,)+forward[::-1], 'I'), s=(tuple(s), 'I'))
            chain = parent == tuple(range(-1,n-1))
            if chain:
                wanted.update(u=(tuple(range(2*n+1)), 'Z'), v=((2*n,), 'I'))
            for track, expected in wanted.items():
                got = observe(2*n+1, lambda b,p,z,*vals:
                              execute(x, track, b, z, vals))
                assert got == expected, (parent, track, got, expected)
                reads += 1
            if n <= 5 or chain:
                rows += closed(x, n, "trs")
                packed += 1
            if chain:
                rows += closed(x, n, "tuv")
                packed += 1
    print(total, "terms,", reads, "open readings,", rows, "closed rows,",
          packed, "packed equations at J")


def reverse_test():
    pairs = maps = 0
    for m in range(2,12):
        for n in range(m,13):
            pairs += 1
            possible = False
            for xs in combinations(range(1,n-1), m-2):
                f = (0,)+xs+(n-1,)
                # The actual target of letter f[i] is f[i]-1.
                possible |= all(f[i]-1 <= f[i-1] for i in range(1,m))
                maps += 1
            assert possible == (n == m)
    print(pairs, "chain pairs,", maps, "end-preserving injections")


if __name__ == '__main__':
    geometry()
    probe_tests()
    check_typed()
    reverse_test()
