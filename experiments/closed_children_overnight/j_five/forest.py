"""Bounded checks for forest.md. Python 3.9+, no external packages."""
from collections import Counter
from itertools import product

from domains import thin
from replay import I, K, S, arrow, lam, o, order
from rows import P, left, read, right
from siblings import D, H, L, R
from support import check_row


CALL = arrow(P, S, S, o)
HEAD = arrow(CALL, o)
TYPES = [HEAD, HEAD, arrow(P, S, S, P, S, S, o), S, S, P, o]


def data(i, b, g, p):
    miss, stop = K(b), K(K(b))

    def y(c):
        return (c(left, I, miss), c(right, miss, I),
                c(stop, miss, K(c(left, miss, I))))[min(i, 2)]

    def end(x, s, t, h, u, v):
        return (g(lam([o], lambda z: x(s(h(u(z), b)), b))),
                g(lam([o], lambda z: x(b, t(h(b, v(z)))))),
                v(h(t(x(p, b)), b)))[min(i, 2)]

    a = [I, miss, I, K(p), I][i]
    d = [miss, I, K(p), I, I][i]
    flag = [stop, stop, left, right, stop][i]
    return (lam([CALL], y), lam([CALL], y), lam([P, S, S]*2, end),
            a, d, flag, b)


def term(mode):
    def implement(y, w, e, a, d, flag, b):
        E = y(lam([P, S, S], lambda x, s, t:
              w(lam([P, S, S], lambda h, u, v: e(x, s, t, h, u, v)))))
        if mode == 'raw':
            return E

        def saved(X, S0, T):
            def first(x, s, t):
                x0 = lam([o, o], lambda l, r:
                         x(*[X(x(a(l), E), x(E, r))]*2))
                s0 = lam([o], lambda z: s(S0(a(z))))
                t0 = lam([o], lambda z: t(T(d(z))))

                def second(H0, U, V):
                    def last(h, u, v):
                        def binary(l, r):
                            # Force X after the replay of T at v. Agreement
                            # on the right has no such test.
                            tail = X(l, l) if mode != 'none' else l
                            if mode == 'wrong':
                                tail = T(tail)
                            return h(*[H0(h(a(tail), E), h(E, r))]*2)

                        def at_v(z):
                            if mode in ('good', 'wrong'):
                                z = T(z)
                            return v(V(d(z)))
                        h0 = lam([o, o], binary)
                        u0 = lam([o], lambda z: u(U(a(z))))
                        v0 = lam([o], at_v)
                        return e(x0, s0, t0, h0, u0, v0)
                    return w(lam([P, S, S], last))
                return w(lam([P, S, S], second))
            return y(lam([P, S, S], first))
        return y(lam([P, S, S], saved))
    return lam(TYPES, implement)


def typed():
    assert list(map(order, TYPES)) == [4, 4, 3, 2, 2, 2, 1]
    failures = {'raw': (), 'good': (), 'early': (4,), 'wrong': (0,), 'none': ()}
    for mode, errors in failures.items():
        obj = term(mode)
        assert order(obj.ty) == 5
        for i in range(5):
            row = read(lambda *args: obj(*data(i, *args)), int(i >= 2))
            check_row(row, i not in errors)
    print(len(failures)*5, 'typed rows')


def add(log, c, S0, parents):
    """Vertices carry arm, bit set of inputs, prerequisites, certificates."""
    k = len(log)
    pre = frozenset().union(*(log[a][3] for a in parents))
    assert S0 and all((log[a][1] & S0) == S0 for a in pre)
    have = set(pre)
    for h, (j, U, need, _) in enumerate(log):
        if c == j and S0 == U and need <= have:
            have.add(h)
    have.add(k)
    for h, (j, U, need, all_h) in enumerate(log):
        if h in have:
            assert all_h <= have
        if c == j and S0 == U and need <= have:
            assert h in have
    return log+((c, S0, pre, frozenset(have)),)


def families():
    counts = Counter()

    def extend(log):
        n = len(log)
        if n == 4:
            counts['logs'] += 1
            return
        for c, s, mask in product((L, R), (1, 2, 3), range(1 << n)):
            par = [i for i in range(n) if (mask >> i) & 1]
            if any(log[a][1] & s != s for a in par):
                continue
            new = add(log, c, s, par)
            pre, total = new[-1][2:]
            counts['steps'] += 1
            counts['replays'] += len(total - pre) - 1
            counts['several'] += len(total - pre) > 2
            extend(new)
    extend(())
    print(dict(counts))


def toy_bound():
    # One input. One choice per batch, after zero or one restricted
    # unary, with zero or one older choice as a prerequisite.
    depth = Counter()

    def visit(log, labels):
        depth[len(labels)] += 1
        for arm, un, old in product((L, R), (None, L, R), (None,)+labels):
            gs = () if old is None else (old,)
            cur = log
            if un is not None:
                cur = add(cur, un, 1, gs)
                gs += (len(log),)
            cur = add(cur, arm, 1, gs)
            if any(log[e][0] == arm and e in cur[-1][3] for e in labels):
                continue
            visit(cur, labels+(len(cur)-1,))
    visit((), ())
    print('toy extensions by depth', dict(depth))


def sample_tests():
    # When every prerequisite projects, a guard can transmit (L)
    # and establish its own projection, or hit (H). Model any other
    # situation by a miss (D), the worst case. Only the replayed
    # guards after the last vertex's prerequisites are in question.
    def run(log):
        n = len(log)
        counts = Counter()
        pre, have = log[-1][2:]
        for mask in range(1 << n):
            passed = {h for h in range(n) if (mask >> h) & 1}
            if not pre <= passed:
                continue

            def ask(h):
                if not log[h][2] <= passed:
                    return D
                return L if h in passed else H

            out = next((ask(h) for h in sorted(have-pre) if ask(h) != L), L)
            assert out == H or out == L and have <= passed
            counts['scans'] += 1
            counts['hits'] += out == H
            counts['reverse misses'] += next(
                (ask(h) for h in sorted(have-pre, reverse=True) if ask(h) != L), L
            ) == D
        return counts

    total = Counter()
    for cs in product((L, R), repeat=4):
        for ms in product(range(2), range(4), range(8)):
            log = ()
            for i, (c, mask) in enumerate(zip(cs, (0,)+ms)):
                log = add(log, c, 1, [j for j in range(i) if mask >> j & 1])
            total.update(run(log))
    assert total['reverse misses'] > 0
    print(dict(total))


def local_paths():
    # A,B restricted unaries numbered 0,1, full unary 2, and
    # binary and ternary slots 3,4. Compare tails between events.
    from itertools import permutations
    cnt = Counter()
    for n in range(1, 6):
        for v in permutations(range(5), n):
            if v[-1] == 2:
                continue
            for a, b in product((L, R), repeat=2):
                arm = (L, L, L, a, b)
                path = tuple((x, arm[x]) for x in v)
                prev = [x for x in v[:-1] if x != 2]
                start = v.index(prev[-1])+1 if prev else 0
                tail = v[start:]
                for F in thin(path, 5):
                    cnt['through'] += 1
                    if prev and F[prev[-1]] != arm[prev[-1]]:
                        cnt['blocked'] += 1
                        continue
                    result = next((F[x] for x in tail if F[x] < L), L)
                    assert result == H or result == L and F[v[-1]] == arm[v[-1]]
                    cnt['hits'] += result == H
                    cnt['pass'] += result == L
                # Earlier restricted letters may miss on the new arm.
                d = (L, R, None, a, b)[v[-1]]
                assert all(x >= 2 or (L, R)[x] == d for x in tail)
                cnt['wrong dark'] += any(x < 2 and (L, R)[x] != d for x in v)
    # Two inputs, each with a different first full unary. Without
    # any old test there is no safe first diagonal for their common arm.
    first = (H, D, D)
    second = (D, H, D)
    assert all(D in (first[j], second[j]) for j in range(3))
    print(dict(cnt))


if __name__ == '__main__':
    typed()
    local_paths()
    families()
    sample_tests()
    toy_bound()
