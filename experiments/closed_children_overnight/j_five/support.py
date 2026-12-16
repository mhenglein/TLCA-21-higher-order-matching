"""Typed and finite checks for support.md. Standard library, Python 3.9+."""
from itertools import product

from crossing import iterative
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, check_row as compare, left, read, right

D = arrow(S, S, o)
T = arrow(D, o)
Z, H, ID = 0, 1, 2
II, ZH, ZZ = (ID, ID), (Z, H), (Z, Z)
UNARIES = list(product(range(3), repeat=2))


def exact(row):
    """Iterative head reduction under the three binders of the goal."""
    from replay import ROW
    assert row.ty == ROW.ty
    spare, rigid, pin = object(), object(), object()
    stack = [(rigid, {}), (spare, {})]
    t, env = row, {}
    inside = False
    for _ in range(2_000_000):
        if t is spare:
            return False
        if t is pin:
            return inside and not stack
        if t is rigid:
            if inside or len(stack) != 1:
                return False
            inside = True
            t, env = stack.pop()
            stack.append((pin, {}))
        elif t.head == 'var':
            t, env = env[t]
        elif t.head == 'lam':
            v, t = t.args
            env = {**env, v: stack.pop()}
        else:
            assert t.head == 'app'
            t, x = t.args
            stack.append((x, env))
    raise RuntimeError("head reduction budget exceeded")


def check_row(row, ok):
    compare(row, ok)
    assert exact(row) == ok


def global_heads(b):
    z = lam([D], lambda d: d(lam([o], lambda x: d(K(b), K(x))),
                             lam([o], lambda z: d(K(z), I))))
    y = lam([C], lambda c: c(left, K(c(right, K(b)))))
    assert z.ty == T and y.ty == Y and order(T) == order(Y) == 4
    return z, y


def gate_checks():
    # Every inside body is a word without repetitions ending in b or p.
    def word(w, u, v, e):
        for i in reversed(w):
            e = [u, v][i](e)
        return e

    def val(w, u, v, e):
        for i in w:
            if (u, v)[i] != ID:
                return (u, v)[i]
        return e

    count = 0
    inside = []
    for w in ((), (0,), (1,), (0, 1), (1, 0)):
        for e in (0, 1):
            tests = {s for s in UNARIES if val(w, *s, e)}
            ok = II in tests and ZH in tests
            # Record the actual result too. The special moves are forced
            # by counterprobes, without assuming a uniform conjunction.
            def un(arg):
                if arg[0] == arg[1]:
                    return arg[0]
                assert arg == [Z, H]
                return ID
            a = un([val(w, Z, x, e) for x in [Z, H]])
            b0 = un([val(w, x, ID, e) for x in [Z, H]])
            result = bool(val(w, a, b0, e))
            assert not ok or result
            inside.append((tests, result))
            for s in UNARIES + [None]:
                def body(b, g, p):
                    d = lam([S, S], lambda u, v: word(w, u, v, p if e else b))
                    vs = [K(b), K(p), I]
                    return global_heads(b)[0](d) if s is None else d(*(vs[i] for i in s))
                check_row(read(body, 1), result if s is None else s in tests)
                count += 1

    actual = {s for s in UNARIES if val((1, 0), *s, 1)}
    for x in (II, ZH):
        assert any(not ok and actual - {x} <= t for t, ok in inside)

    for s in (ZZ, (Z, ID), (ID, Z), II, None):
        for j in (0, 1, 2, 3):
            def body(b, g, p):
                d = lam([S, S], lambda u, v: (g(u), g(v), g(I), v(u(g(I))))[j])
                return global_heads(b)[0](d) if s is None else d(*[I if i == ID else K(b) for i in s])
            if s is None:
                ok = j >= 2
            else:
                ok = s[j] == ID if j < 2 else j == 2 or s == II
            check_row(read(body, 0), ok)
            count += 1
    return count


def edge(index, n):
    """Zero-based level of the rightmost left choice. Index is zero-based too."""
    assert 0 <= index < 2**n-1
    return n - ((index+1) & -(index+1)).bit_length()


def descent(n, y, leaves):
    def walk(fs, hs):
        if len(fs) != n:
            return y(lam([P, S], lambda f, h: walk(fs+[f], hs+[h])))
        values = leaves(hs)
        for f in reversed(fs):
            values = [f(x, z) for x, z in zip(values[::2], values[1::2])]
        return values[0]
    return walk([], [])


def witness(n):
    k = 2**n

    def body(z, y, b, *es):
        def extend(pairs):
            if len(pairs) < k-1:
                return z(lam([S, S], lambda u, v: extend(pairs+[(u, v)])))

            def leaves(hs):
                return [es[j](v(u(hs[edge(j, n)](b)))) for j, (u, v) in
                        enumerate(pairs)] + [es[-1]]
            return descent(n, y, leaves)
        return extend([])
    return lam([T, Y, o]+[S]*(k-1)+[o], body)


def direct(n):
    k = 2**n

    def body(z, y, b, *es):
        value = es[-1]
        for e in reversed(es[:-1]):
            value = e(value)
        return value
    return lam([T, Y, o]+[S]*(k-1)+[o], body)


def whole(n, x, i):
    k = 2**n

    def body(b, g, p):
        z, y = global_heads(b)
        if i == k:
            es = [I]*(k-1) + [p]
        else:
            es = [I if j < i else K(g(I)) if j == i else K(b) for j in range(k-1)]
            es.append(g(I) if i == k-1 else b)
        return x(z, y, b, *es)
    return read(body, int(i == k))


def sample(n, i, inside, drop=False):
    """After the unary prefix at the specified row. Omit just its chosen leaf."""
    def body(b, g, p):
        def leaves(hs):
            def leaf(j):
                if i == j:
                    return b if drop else p if inside else g(I)
                if j < i or (inside and j < 2**n-1):
                    return hs[edge(j, n)](b)
                return p if inside else b
            return [leaf(j) for j in range(2**n)]
        return descent(n, global_heads(b)[1], leaves)
    return read(body, int(inside))


def assignments(n):
    k = 2**n
    total = changes = 0
    for values in product(product(range(4), range(3)), repeat=n):
        def eval_tree(leaves):
            for f, _ in reversed(values):
                leaves = [f if f < 2 else leaves[i+f-2]
                          for i in range(0, len(leaves), 2)]
            return leaves[0]

        for i in range(k):
            leaves = [int(values[edge(j, n)][1] == H) for j in range(k-1)] + [H]
            leaves[i] = H
            actual = eval_tree(leaves)
            leaves[i] = Z
            weakened = eval_tree(leaves)
            chosen = all(a == 2+((i >> (n-1-r)) & 1)
                         for r, (a, _) in enumerate(values))
            assert chosen == (actual != weakened)
            changes += int(chosen)
            total += 1
    assert changes == k * 3**n
    return total


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    print('unary gate typed tests', gate_checks())
    for n in (1, 2, 3):
        k = 2**n
        x = witness(n)
        assert order(x.ty) == 5 and order(J.ty) == 4
        rows = [whole(n, x, i) for i in range(k+1)]
        if n <= 2:
            for row in rows:
                check_row(row, True)
            assert normal(pack(rows)) == normal(J)
        else:
            # At depth three the unshared beta expansions of the seven
            # outer calls exceed the small normalization budget.
            assert all(exact(row) and iterative(row, 3_000_000) for row in rows)
        packed = lam([o, G], lambda b, g: pack(rows)(g))
        assert exact(packed) and iterative(packed, 3_000_000)
        other = direct(n)
        assert x.ty == other.ty
        plain = [whole(n, other, i) for i in range(k+1)]
        for row in plain:
            check_row(row, True)
        assert normal(pack(plain)) == normal(J)
        assert exact(lam([o, G], lambda b, g: pack(plain)(g)))
        bad = [sample(n, 0, True, True)] + rows[1:]
        assert not exact(lam([o, G], lambda b, g: pack(bad)(g)))
        for i, inside, drop in product(range(k), (0, 1), (False, True)):
            check_row(sample(n, i, inside, drop), not drop)
        print('depth', n, 'typed', len(rows)+4*k, 'packed', True, 'direct', len(plain),
              'mask comparisons', assignments(n))
    print('PASS')


if __name__ == '__main__':
    main()
