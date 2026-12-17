"""Controls for vectors.md, using Python 3.9+ and the local checks."""
from collections import Counter
from itertools import combinations, permutations, product

from domains import thin
from merge import m
from ray import branch, path_tests, value
from replay import I, K, S, arrow, lam, normal, o, order
from rows import P, left, read, right
from siblings import D, H, L, R
from support import check_row

X = [P, S, S]
Y = [P, P]
TYPES = [arrow(arrow(*X, o), o), arrow(arrow(*Y, o), P, o),
         arrow(*X, *Y, o), o]


def subsets(seq):
    seq = sorted(seq)
    return [frozenset(t) for k in range(1, len(seq) + 1)
            for t in combinations(seq, k)]


SETS = subsets(range(3))


def data(i, b, g, p):
    miss, z = K(K(b)), K(b)

    def w(c):
        return (c(left, I, I), c(miss, z, K(c(right, z, I))),
                c(miss, K(c(left, I, z)), z), c(right, I, z), c(left, z, z))[i]

    def y(c, d):
        flip = lam([o, o], lambda l, r: d(r, l))
        return (c(left, left), c(right, right), c(left, flip),
                c(left, flip), c(right, left))[i]

    def e(x, s, v, f, h):
        return (g(lam([o], lambda a: f(h(s(v(a)), b), b))),
                v(g(lam([o], lambda a: f(b, h(b, a))))),
                s(f(h(b, p), b)), f(h(p, b), b), x(f(b, h(p, b)), b))[i]

    return (lam([arrow(*X, o)], w), lam([arrow(*Y, o), P], y),
            lam(X + Y, e), b)


def queries(w, y):
    first = lam([o, o], lambda l, r: y(lam(Y, lambda f, h: f(l, r)), left))
    q = lam([o, o], lambda l, r: w(lam(X, lambda x, s, v: s(x(l, r)))))
    second = lam([o, o], lambda l, r: y(lam(Y, lambda f, h: h(l, r)), q))
    return q, first, second


def combine(saved, fresh, E):
    def body(l, r):
        x = saved(fresh(l, E), fresh(E, r))
        return fresh(x, x)
    return lam([o, o], body)


def witness(keep):
    def body(w, y, e, b):
        if not keep:
            return w(lam(X, lambda x, s, v: y(lam(Y, lambda f, h:
                                                     e(x, s, v, f, h)), x)))
        _, f0, h0 = queries(w, y)
        hit = e(left, I, I, f0, h0)

        def joint(X0, s0, v0):
            def block(labels, guards):
                if len(labels) < len(SETS):
                    group = SETS[len(labels)]
                    return w(lam(X, lambda Xg, sg, vg:
                                 block({**labels, group: Xg}, guards + [(sg, vg)])))

                def fresh(x, s, v):
                    old = combine(X0, x, hit)

                    def guarded(j, new, saved):
                        def unary(a):
                            out = saved(a)
                            for g in reversed(guards):
                                out = g[j](out)
                            return new(out)
                        return lam([o], unary)

                    vs, vv = guarded(0, s, s0), guarded(1, v, v0)
                    E = e(old, vs, vv, f0, h0)

                    def inner(F, H0):
                        def sub(i):
                            if i == 2 * len(SETS):
                                return y(lam(Y, lambda f, h:
                                             e(old, vs, vv, combine(F, f, E),
                                               combine(H0, h, E))), old)
                            need = SETS[i % len(SETS)] & {0, 1} if i >= len(SETS) else set()
                            # Subset for f has no older tags. For h only the
                            # intersection with the first two inputs is used.
                            d = labels[frozenset(need)] if need else f0
                            return y(lam(Y, lambda u, a: sub(i+1)), d)
                        return sub(0)
                    return y(lam(Y, inner), labels[frozenset({0, 1})])
                return w(lam(X, fresh))
            return block({}, [])
        return w(lam(X, joint))
    return lam(TYPES, body)


def examples():
    assert list(map(order, TYPES)) == [4, 4, 3, 1]
    for keep in (False, True):
        t = witness(keep)
        assert order(t.ty) == 5
        for i in range(5):
            check_row(read(lambda *v: t(*data(i, *v)), int(i >= 2)), True)
    for i in (2, 3, 4):
        def inside(b, g, p):
            w, y, e, b = data(i, b, g, p)
            _, f0, h0 = queries(w, y)
            return e(left, I, I, f0, h0)
        check_row(read(inside, 1), True)
    replies = [(1, 1, 1), (0, 2, 2), (1, 1, 2), (2, 1, 1), (0, 2, 1)]
    for i, reply in enumerate(replies):
        for j, out in enumerate(reply):
            def test(b, l, r):
                w, y, _, _ = data(i, b, lam([S], lambda z: b), b)
                return queries(w, y)[j](l, r)
            assert normal(lam([o]*3, test)) == normal(
                lam([o]*3, lambda *a: a[out]))
    # T still names f on a missing sibling, but then h misses.
    for active, out in ((False, 1), (True, 0)):
        def probe(b, z):
            _, y, _, _ = data(2, b, lam([S], lambda z: b), b)
            return y(lam(Y, lambda f, h: f(h(b, z) if active else z, b)), K(K(b)))
        assert normal(lam([o, o], probe)) == normal(lam([o, o], lambda *a: a[out]))
    print("10 typed conversions, 3 answers, 15 queries and 2 later-tag controls")


def checks_for_paths():
    # Test with two unary slots, two branching slots and a ground slot.
    # The second branch has an extra arm. t may cut before its full path.
    sizes = (1, 1, 2, 3, 0)
    n = len(sizes)
    counts = Counter()
    for k in range(n):
        for slots in permutations(range(n-1), k):
            front = next((i for i, v in enumerate(slots) if v >= 2), k)
            if min(slots[front:], default=2) < 2:
                continue
            for arms in product(*(range(L, L+sizes[v]) for v in slots)):
                path = tuple(zip(slots, arms))
                mu = path[:front]
                available = [(v, a) for v, a in path[front:] if a in (L, R)]
                # Test proper subset outside (mu) and inside (eta).
                for v, a in available:
                    for c in thin(mu+((v, a),), n):
                        if all(c[u] == L for u, _ in mu):
                            assert c[v] in (H, a)
                        counts["label"] += 1
                controllers = {tuple(c[:2]) for c in thin(mu, n)}
                for v, a in available:
                    controllers |= {tuple(c[:2]) for c in thin(mu+((v, a),), n)}
                for cut in range(len(path)+1):
                    short = path[:cut]
                    # F may have more projections than the current row needs.
                    for end in [None, 4]:
                        for f, c, d, z in product(thin(path, n), controllers,
                                                   controllers, path_tests(short, end, sizes)):
                            for literal in (False, True):
                                out = list(z)
                                for i in range(4):
                                    if i < 2:
                                        out[i] = m(m(m(z[i], c[i]), d[i]), f[i])
                                    else:
                                        a = m(z[i], f[i])
                                        if a > R or (literal and i == 3 and a == R):
                                            a = H
                                        out[i] = a
                                for v, a in short:
                                    if out[v] == H:
                                        break
                                    assert out[v] == a
                                    if v >= 2:
                                        assert c == d
                                        assert all(c[u] == L for u, _ in mu)
                                        assert a in (L, R)
                                        assert not (literal and v == 3 and a != L)
                                        counts["passes"] += 1
                                else:
                                    if end is not None:
                                        assert out[end] == H
                                counts["joint"] += 1
                counts["paths"] += 1
    print("path and monitor checks", dict(counts))


def induced():
    # Three inputs. Up to two older labels per tag, one required
    # at the first reading and a possibly different tag at the second.
    # Enumerate varying domains, including partial availability.
    stats = Counter()
    all_t = frozenset(range(3))
    for first, second in product([frozenset()] + SETS, repeat=2):
        tags = (first, second)
        for group in SETS:
            inherited = [t & group for t in tags]
            for idx in all_t:
                need = [k for k in range(2) if idx in tags[k]]
                for flags in product((False, True), repeat=4):
                    # Per t only. Projection requires both listed domains.
                    dom = [flags[0] and flags[1], flags[2] and flags[3]]
                    for current in product((False, True), repeat=2):
                        if any(a and not b for a, b in zip(current, dom)):
                            continue
                        # A row can now name any prefix if all its tags pass,
                        # even if the row named no prefix at first placement.
                        for cut in range(3):
                            if any(not current[k] for k in need if k < cut):
                                continue
                            for which in (0, 1):
                                joint = [flags[2*k + which] for k in range(2)]
                                paid = next((k for k in need if not joint[k]), 2)
                                assert cut <= paid
                            if idx in group and cut == 2:
                                assert all(dom[k] for k, t in enumerate(inherited) if idx in t)
                                stats["active"] += 1
                            # Any tag inherited for this whole group is a
                            # valid label at this projected member.
                            if idx in group and cut == 2:
                                assert all(dom[k] for k, t in enumerate(inherited) if t == group)
                            stats["rows"] += 1
    print("subset domains", dict(stats))


def citations():
    # Every permutation of vectors for up to three inputs. A chain is
    # extended exactly when the proposed vector is absent. The lists
    # already contain the transitive citations of their own support.
    total = Counter()
    for n in range(1, 4):
        d = 2**n
        for order_ in permutations(range(d)):
            used = set()
            for v in order_ + order_:
                if v not in used:
                    used.add(v)
                    total["added"] += 1
                else:
                    total["reused"] += 1
                assert len(used) <= d
            assert len(used) == d
            total["complete"] += 1
    print("same-support chains", dict(total))


def failed():
    # c D (K (d (c L I) b)), d a binary sibling. The only
    # path supported at bottom is empty. At d=L the named path
    # u f requires an early unary. With that unary missed at B
    # no binary expression can use it first.
    sizes = (2, 1)
    paths = [(), ((1, L),), ((0, L),), ((0, R),),
             ((1, L), (0, L)), ((1, L), (0, R)),
             ((0, L), (1, L)), ((0, R), (1, L))]

    def y(path, d, z):
        c = branch(path, z, sizes, D)
        return value(c, (D, value(c, (L, L)) if d == L else D))
    assert [p for p in paths if y(p, D, H)] == [()]
    named = [p for p in paths if y(p, L, H) and not y(p, L, D)]
    assert named == [(), ((1, L),), ((1, L), (0, L))]
    # Exhaust every pruned tree of positive arity 2,1. Terminals
    # stand for b and the two distinct free names.
    def trees(free):
        ans = [D, L, R]
        for i in free:
            sub = trees(free - {i})
            ans += [(i, v) for v in product(sub, repeat=sizes[i])]
        return ans

    ps = [p for p in trees({0, 1})
          if value(p, (L, L)) == L and value(p, (R, D)) == R]
    assert ps and all(p[0] == 0 for p in ps)
    for path in named:
        assert all(value(p, thin(path, 2)[0]) == D for p in ps)
    print("failed test", len(ps), "possible choices on", len(named), "named paths")


if __name__ == "__main__":
    examples()
    checks_for_paths()
    induced()
    citations()
    failed()
