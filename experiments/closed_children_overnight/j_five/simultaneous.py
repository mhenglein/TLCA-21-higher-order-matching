"""Local checks for simultaneous.md. Python 3.9+, standard library only."""
from collections import Counter
from itertools import permutations

from domains import thin
from replay import I, K, S, arrow, lam, o, order
from rows import P, left, right, read
from siblings import D, H, L, R
from support import check_row

BLOCK = [P, S, S]
C = arrow(*BLOCK, o)
TYPES = [arrow(C, P, o), arrow(*(BLOCK * 2), o), o]


def data(i, b, g, p):
    miss, fail = K(b), K(K(b))

    def y(c, d):
        l = c(fail, K(c(fail, I, K(c(left, I, I)))), miss)
        j = right if i == 1 else left
        r = c(fail, miss, K(c(fail, K(c(j, I, I)), I)))
        return [c(left, I, I), r, l, r, c(lam([o, o], lambda u, v: d(b, v)), miss, miss)][i]

    def end(x, s, t, h, u, v):
        return [g(lam([o], lambda z: u(v(s(t(h(x(z, b), b))))))),
                v(u(t(s(g(lam([o], lambda z: h(b, x(b, z)))))))),
                u(v(h(s(t(x(p, b))), b))),
                v(u(h(t(s(x(p, b))), b))),
                h(p, p)][i]

    return (lam([C, P], y), lam(BLOCK * 2, end), b)


def term(mode):
    def body(y, e, b):
        if mode == 'raw':
            return y(lam(BLOCK, lambda x, s, t:
                     y(lam(BLOCK, lambda h, u, v: e(x, s, t, h, u, v)), x)), right)
        E = e(left, I, I, left, I, I)

        def outer(X, S0, T):
            def first(x, s, t):
                x0 = lam([o, o], lambda l, r: x(*[X(x(l, E), x(E, r))]*2))
                s0 = lam([o], lambda z: s(S0(z)))
                t0 = lam([o], lambda z: t(T(z)))

                def inner(F, U, V):
                    def second(h, u, v):
                        def at_h(l, r):
                            if mode != 'none':
                                l = X(l, l)
                            if mode == 'full':
                                r = X(r, r)
                            return h(*[F(h(l, E), h(E, r))]*2)

                        def at_u(z):
                            return u(U(S0(z) if mode in ('full', 'both', 'only-s') else z))

                        def at_v(z):
                            return v(V(T(z) if mode in ('full', 'both', 'only-t') else z))
                        return e(x0, s0, t0, lam([o, o], at_h),
                                 lam([o], at_u), lam([o], at_v))
                    return y(lam(BLOCK, second), x0)
                return y(lam(BLOCK, inner), X)
            return y(lam(BLOCK, first), right)
        return y(lam(BLOCK, outer), right)
    return lam(TYPES, body)


def typed():
    assert [order(t) for t in TYPES] == [4, 3, 1]
    failures = {'raw': (), 'full': (), 'both': (), 'only-s': (1, 2, 3),
                'only-t': (2, 3), 'arm': (2, 3), 'none': ()}
    for mode, errors in failures.items():
        witness = term(mode)
        assert order(witness.ty) == 5
        for i in range(5):
            row = read(lambda *args: witness(*data(i, *args)), int(i >= 2))
            check_row(row, i not in errors)
    print(5*len(failures), 'typed rows')


def paths():
    # Vertices 0,1 are full unaries. 2 and 3 are different slots
    # with the arm prescribed on the path. Vary W independently.
    cnt = Counter()
    for n in range(1, 5):
        for vs in permutations(range(4), n):
            for w in ((), (0,), (1,), (0, 1), (1, 0)):
                anc = [{v} for v in range(4)]
                for a in (vs, w):
                    for j, v in enumerate(a):
                        anc[v].update(a[:j])
                for i in range(4):
                    for v in range(4):
                        if i in anc[v]:
                            anc[v].update(anc[i])
                for mask in range(16):
                    chosen = {x for x in range(4) if mask >> x & 1}
                    if any(not anc[x] <= chosen for x in chosen):
                        continue
                    cnt['downward sets'] += 1
                    # On the ordinary path, the older block has to pay
                    # only through the last replayed position.
                    end = sum(x in chosen for x in vs)
                    assert set(vs[:end]) == set(vs) & chosen
                    for passed in range(end, len(vs)+1):
                        path = tuple((x, L+(x == 3)) for x in vs[:passed])
                        for row in thin(path, 4):
                            out = next((row[x] for x in vs[:end] if row[x] < L), L)
                            assert out == H or all(row[x] == a for x, a in path[:end])
                            cnt['ordinary'] += 1
                    # W's own prefix need not be in the ordinary order.
                    for row in thin(tuple((x, L) for x in w), 4):
                        seq = [row[x] for x in w if x in chosen]
                        assert next((a for a in seq if a < L), L) != D
                        cnt['shifts'] += 1
    print(dict(cnt))


def history():
    # Three vertices. Two possible records, one with a cycle in
    # coordinates 0 and 1. The last vertex supplies the label.
    # Each coordinate has zero or one old label as a direct parent.
    cnt = Counter()
    ancestors = [((0,), (0, 1), (0, 1, 2)),
                 ((0, 1), (0, 1), (0, 1, 2))]

    def step(log, record, parents):
        i = len(log)
        anc = ancestors[record]
        need = tuple(frozenset() if a == -1 else log[a][2][2] for a in parents)
        have = []
        for v in range(3):
            assert all(need[u] <= need[v] for u in anc[v])
            facts = {(i, v)} | need[v]
            for j, (r, n, _) in enumerate(log):
                if r != record:
                    continue
                ok = all(n[a] <= need[a] for a in anc[v])
                if ok:
                    facts.add((j, v))
                    cnt['comparisons'] += 1
                    # Replaying a later vertex requires replay on its
                    # entire prefix, including any other side of a cycle.
                    for u in anc[v]:
                        assert all(n[a] <= need[a] for a in anc[u])
                elif n[v] <= need[v]:
                    cnt['blocked by earlier cost'] += 1
            for j, u in facts:
                if j < i:
                    assert log[j][2][u] <= facts
            have.append(frozenset(facts))
        return log+((record, need, tuple(have)),)

    def visit(log):
        i = len(log)
        if i == 4:
            cnt['histories'] += 1
            return
        for r in range(2):
            # Give one chosen parent from its first needed vertex on.
            choices = {(-1,)*3}
            for a in range(i):
                for k in range(3):
                    if not r or k != 1:
                        choices.add((-1,)*k+(a,)*(3-k))
            for par in sorted(choices):
                visit(step(log, r, par))

    visit(())
    assert cnt['blocked by earlier cost'] > 0
    print(dict(cnt))

    # Retained history for these same parent menus, one supported
    # arm per record. The two records use opposite arms.
    depth = Counter()

    def retained(log):
        i = len(log)
        assert i < 8
        depth[i] += 1
        for r in range(2):
            for par in [(-1,)*3] + [(-1,)*k+(a,)*(3-k)
                                      for k in range(3) if not r or k != 1
                                      for a in range(i)]:
                new = step(log, r, par)
                if not any(u == 2 and j < i and log[j][0] == r
                           for j, u in new[-1][2][2]):
                    retained(new)
    retained(())
    print('two-record tree', dict(depth))


if __name__ == '__main__':
    typed()
    paths()
    history()
