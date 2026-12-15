"""Small order-five checks for unbounded.md. Python 3.9+, no packages."""
from itertools import product
from _unbounded import argument_trees, corners, data, read, realize, unbounded
from _powers import a, c, power
from replay import G, I, K, S, Term, arrow, lam, normal, o, order


L = arrow(o, o, o)


def relation(n, i, j):
    return i == j or i > n or (i == n and j == 0)


def preorder():
    checked = 0
    for n, i, j, k in product(range(1, 7), range(9), range(9), range(9)):
        assert relation(n, i, i)
        if relation(n, i, j):
            assert relation(n, i+1, j+1)
            assert not relation(n, j, k) or relation(n, i, k)
        assert (not relation(n, i, j)) == (i != j and i+int(min(i, j) == 0) <= n)
        checked += 1
    print('relation:', checked, 'bounded tests')
    return checked


def profiles():
    # Label every prefix and terminal by a distinct symbol. Evaluate the
    # actual term on each shape, then count letters and identify the leaf.
    def sample(t, rs):
        def slot(i, r, j):
            h, e = Term(S, 'h'+str(i)), Term(o, 'e'+str(i))
            return lam([o]*r, lambda *v: h(e if j == -1 else v[j]))

        def run(sel):
            v = [slot(i, r, j) for i, (r, j) in enumerate(zip(rs, sel))]
            h, args = normal(t(*v))[1]
            counts = [0]*(len(rs)+1)
            while args:
                counts[0 if h == 'c' else 1+int(h[1:])] += 1
                h, args = args[0]
            return h, tuple(counts)
        return tuple(run(s) for s in product(*(range(-1, r) for r in rs)))

    checked = 0
    for rs, ts in (((1, 1), (S, S)), ((2,), (L,))):
        got = set()
        for tree in argument_trees(rs, 2, 20000):
            term = lam(ts, lambda *xs: realize(tree, xs))
            got.add(sample(term, rs))

        # Direct syntax through height three. No run compression or
        # tracking of active shapes in this independent enumeration.
        leaves = [lambda *xs: a]
        for _ in range(3):
            prev = leaves
            leaves = [lambda *xs: a]
            leaves += [lambda *xs, f=f: c(f(*xs)) for f in prev]
            for i, r in enumerate(rs):
                leaves += [lambda *xs, fs=fs, i=i: xs[i](*(f(*xs) for f in fs))
                           for fs in product(prev, repeat=r)]
        for expr in leaves:
            assert sample(lam(ts, expr), rs) in got
            checked += 1
        print('profiles:', rs, len(got), 'on grid,', len(leaves), 'short trees covered')
    return checked


def reentry():
    f = lam([G, L, o], lambda d, h, z: h(c(z), z))
    g = lam([G, L, o], lambda d, h, z: h(z, c(c(z))))
    d = lam([S], lambda s: a)
    left = lam([o, o], lambda x, y: x)
    right = lam([o, o], lambda x, y: y)
    z = lam([f.ty], lambda y: y(d, left, y(d, right, a)))
    assert order(z.ty) == 5 and (read(z(f)), read(z(g))) == (1, 2)
    info = {}
    assert set(unbounded([f], [g], info)) == {(1, 2), (2, 1)}
    assert info['box'] == (2, 3) and (1, 2) not in info['direct']
    assert sorted(x for x, term in corners([f], [g])) == [(1, 3), (2, 1)]
    print('two calls beat direct tests:', info)


def across():
    def iteration(x, n, v):
        for _ in range(n):
            v = x(v)
        return v

    y = lam([G], lambda d: d(I))
    w = lam([G], lambda d: d(K(d(I))))
    charged = lam([G], lambda d: d(lam([o], lambda x: d(K(c(x))))))
    # These use an inner constant and a translation respectively.
    lost = lam([G], lambda d: d(lam([o], lambda x: d(c))))
    restart = lam([G], lambda d: d(lam([o], lambda x: d(K(x)))))
    assert data(y) == (1, {0}) and data(charged) == data(lost) == (2, {0})
    # Constant s kills both suffixes. A translation commutes with c.
    same1 = lam([G, S], lambda d, s: s(s(c(a))))
    same2 = lam([G, S], lambda d, s: s(c(s(a))))
    assert normal(same1) != normal(same2) and not unbounded([same1], [same2])
    # The analogous guess that a restart is invisible fails with a prefix.
    pref = lam([S], lambda s: c(s(a)))
    assert read(y(pref)) == 1 and read(restart(pref)) == 2
    assert set(unbounded([y], [w])) == {(1, 2)}
    assert set(unbounded([y], [charged])) == {(1, 2)}
    count = arrow(S, o, o)
    sq = lam([count], lambda d: d(lam([o], lambda x: d(c, x)), a))
    once = lam([count], lambda d: d(lam([o], lambda x: d(c, a)), a))
    assert data(sq) == data(once) == (2, {0})
    for n in range(10):
        d = lam([S], lambda x: iteration(x, n, a))
        assert read(charged(d)) == read(lost(d)) == n
        num = lam([S, o], lambda f, x: iteration(f, n, x))
        assert read(sq(num)) == n*n
        assert read(once(num)) == n
    tested = unequal = 0
    for f, g in product([y, w, charged, lost, restart], repeat=2):
        info = {}
        corners([f], [g], info)
        for l, m, n in product((0, 1, 6), (0, 3, 7), (0, 5, 9)):
            term = lam([S], lambda x: power(l, iteration(x, m, power(n, a))))
            i, j = read(f(term)), read(g(term))
            if i != j:
                extra = int(min(i, j) == 0)
                assert any(u <= i+extra and v <= j+extra for u, v in info['direct'])
                unequal += 1
            tested += 1
    print('longer arguments:', tested, 'of which', unequal, 'unequal')
    return tested


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    reentry()
    print('PASS:', preorder(), 'triples,', profiles(), 'trees,', across(), 'direct calls')
