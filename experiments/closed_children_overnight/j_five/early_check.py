"""Small typed, comparison and placement checks for early_check.md. Python 3.9+."""
from itertools import product

from domains import thin
from siblings import D, H, L, R
from replay import I, K, S, arrow, lam, o, order
from rows import P, left, read, right
from simultaneous import BLOCK, C
from support import check_row

Y = arrow(C, P, o)
TYPES = [arrow(C, o), Y, Y, C, o]


def data(i, b, g, p):
    miss, fail = K(b), K(K(b))

    def at(k, c, d):
        a = lam([o], lambda z: d(z, b))
        if i == 0:
            return c(left, a if k == 0 else I, a if k == 1 else I)
        if i == 1:
            return c(right, I, I)
        if i == 2:
            body = c(left, I, miss)
            return c(fail, K(d(body, b) if k == 0 else body), miss)
        body = c(left, miss, I)
        return c(fail, miss, K(d(body, b) if k == 1 else body))

    def end(x, s, t):
        return [g(lam([o], lambda z: s(t(x(z, b))))),
                g(lam([o], lambda z: s(t(x(b, z))))),
                s(x(p, b)), t(x(p, b))][i]

    return (lam([C], lambda c: at(2, c, left)),
            lam([C, P], lambda c, d: at(0, c, d)),
            lam([C, P], lambda c, d: at(1, c, d)),
            lam(BLOCK, end), b)


def history(n, early):
    # Entry k gives the label used, block placed or reused, and replays per index.
    cost, cert, kept, joint, trace = {}, {}, [], {}, []
    for j in range(n+1):
        prev = trace[-1][0] if j else -1
        rec = (j+1) % 2 if j else 2
        block = joint.setdefault((rec, prev), j)
        for t in range(2):
            cost[j, t] = cert[prev, t] if t == rec else set()
        replay = []
        for t in range(2):
            checks = (t,) if early else (0, 1)
            old = [i for i in kept if i and (i+1) % 2 == rec
                   and all(cost[i, a] <= cost[j, a] for a in checks)]
            cert[j, t] = cost[j, t] | {(j, t)} | {(i, t) for i in old}
            assert all(cert[e] <= cert[j, t] for e in cert[j, t])
            replay.append(old)
        label = next((i for i in kept if all((i, t) in cert[j, t] for t in range(2))), j)
        if label == j:
            kept.append(j)
        trace.append((label, block, replay))
    return trace


def term(n, mode):
    actions = history(n, True)

    def body(root, y0, y1, e, b):
        E = e(left, I, I)

        def step(j, written, saved):
            if j > n:
                def word(k):
                    def run(z):
                        for f in reversed(written):
                            z = f[k](z)
                        return z
                    return lam([o], run)

                def choose(l, r):
                    for x, _, _ in reversed(written[1:]):
                        l, r = x(l, b), x(b, r)
                    return written[0][0](l, r)
                return e(lam([o, o], choose), word(1), word(2))

            def call(c, d):
                return (y0, y1)[(j+1) % 2](c, d) if j else root(c)
            actual = written[-1][0] if j else left
            if mode == 'raw':
                return call(lam(BLOCK, lambda *w: step(j+1, written+[w], saved)), actual)
            _, idx, replay = actions[j]

            def use(X, U, V):
                table = dict(saved)
                table[idx] = (X, U, V)

                def fresh(x, u, v):
                    def test(t, z):
                        for i in reversed(replay[t]):
                            F, S0, T = table[i]
                            w = F(z, z)
                            if mode == 'bare':
                                z = w
                            elif mode == 'cross':
                                z = (T, S0)[t](w)
                            else:
                                z = (S0, T)[t](w)
                        return z
                    X1 = lam([o, o], lambda l, r: x(*[X(x(l, E), x(E, r))]*2))
                    U1 = lam([o], lambda z: u(U(test(0, z))))
                    V1 = lam([o], lambda z: v(V(test(1, z))))
                    return step(j+1, written+[(X1, U1, V1)], table)
                return call(lam(BLOCK, fresh), actual)
            if idx < j:
                return use(*saved[idx])
            substitute = saved[actions[j-1][0]][0] if j else left
            return call(lam(BLOCK, use), substitute)
        return step(0, [], {})
    return lam(TYPES, body)

def typed():
    assert list(map(order, TYPES)) == [4, 4, 4, 3, 1]
    count = 0
    for n, mode in product(range(9), ('raw', 'early', 'bare', 'cross')):
        obj = term(n, mode)
        assert obj.ty == arrow(*TYPES, o) and order(obj.ty) == 5
        for i in range(4):
            row = read(lambda *args: obj(*data(i, *args)), int(i >= 2))
            ok = mode != 'cross' or n < 3 or i < 2 or n == 3 and i == 2
            check_row(row, ok)
            count += 1
    print(count, 'typed rows')


def scan(used, row):
    return next((row[i] for i in used if row[i] < L), L)


def schedules():
    # f,u,v numbered 0,1,2. Path lengths after shortening at U and V.
    # The replay for group T at vertex a_T is the old unary then old f.
    records = quiet = ordinary = 0
    for head in (0, 1, 2):
        for slots in product((D, L), repeat=4):
            darks = [(L, *slots[:2]), (R, *slots[2:])]
            for sizes in product(range(3), repeat=2):
                if any(k and darks[0][t+1] == darks[1][t+1] == D
                       for t, k in enumerate(sizes)):
                    continue
                records += 1
                for t in range(2):
                    if sizes[t] < 2:
                        continue
                    site = t+1
                    for dark in darks:
                        if dark[site] == L:
                            assert scan((site, 0), dark) == L
                            quiet += 1
                    for a, k in enumerate(sizes):
                        path = (a+1, 0)[:k]
                        for length in range(1, k+1):
                            # Both costs at t already paid through f at the unary.
                            # At the other index allow any paid length, even empty.
                            for paid in ([2] if a == t else [0, 1, 2]):
                                for row in thin(tuple((v, L) for v in (a+1, 0)[:paid]), 3):
                                    word = (site, 0) if site in path[:length] else ()
                                    val = scan(word, row)
                                    assert val != D
                                    if a == t and length == 2 and val != H:
                                        assert row[0] == L
                                    ordinary += 1
    print(records, 'cases,', quiet, 'quiet and', ordinary, 'ordinary prefix checks')
    # A stop at the old unary makes the unguarded projection fail.
    assert scan((0,), (D, H, D)) == D
    # Requiring f after u on a reserved path with only u also fails.
    assert scan((1, 0), (D, L, D)) == D


def direct_limit():
    # A quiet test alone does not suffice on the nested before supply.
    for side in (0, 1):
        for repair in (0, 1):
            def body(b, g, p):
                dead = K(K(b))

                def y(c):
                    return c(lam([o, o], lambda l, r: c(dead, K((l, r)[side]))), I)

                def use(f, u):
                    base = g(lam([o], lambda z: f(b, z) if side else f(z, b)))
                    return u(base) if repair else base
                return y(lam([P, S], use))
            check_row(read(body, 0), bool(repair))
    print(4, 'typed shift controls')


def chains():
    n = 80
    basic, early = history(n, False), history(n, True)
    assert all(label == j == block for j, (label, block, _) in enumerate(basic))
    for j, (label, block, _) in enumerate(early):
        assert label == (j if j < 4 else 2+j%2)
        assert block == (j if j < 5 else 4-j%2)
    print(n+1, 'steps. New labels and placements by rule:',
          [(len({x for x, _, _ in h}), len({y for _, y, _ in h})) for h in (basic, early)])


if __name__ == '__main__':
    typed()
    direct_limit()
    schedules()
    chains()
