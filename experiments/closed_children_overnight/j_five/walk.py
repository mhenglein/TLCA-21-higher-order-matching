"""A walk on first entries at J. Finite checks for walk.md."""
from itertools import permutations, product

from crossing import iterative
from graph import P, R, left, check_long
from replay import G, I, J, K, ROW, S, arrow, lam, normal, o, order, pack

# Pilot port 0 and two data ports 1,2. Ordinary data continuations
# can branch and can pass through vertices outside the walk.
OPS = [P]*3 + [S]*3
C = arrow(*OPS, o)
Y = arrow(P, P, P, C, o)
X = arrow(Y, Y, R, o)


def printed(model):
    labels, incoming, vword, hword = model
    ids = tuple(range(len(labels)))
    assert len(incoming) == len(ids)
    assert set(vword) == set(hword) == set(ids)
    assert all(0 <= j < i for i, row in enumerate(incoming) for port in row for j in port)

    def build(a, b, r):
        def go(data):
            i = len(data)
            if i == len(ids):
                def run(q, seq, x):
                    for j in reversed(seq):
                        x = data[j][q](x)
                    return x
                return r(*(lam([o], lambda x: run(q, seq, x))
                           for q, seq in enumerate((vword, ids, hword), 3)))

            def fold(q, x, z):
                for j in reversed(incoming[i][q]):
                    x = data[j][q](x, z)
                return x

            args = [lam([o, o], lambda x, z: fold(q, x, z)) for q in range(3)]
            return (a, b)[labels[i]](*args, lam(OPS, lambda *f: go(data+[f])))
        return go([])
    return lam([Y, Y, R], build)


def row(term, make):
    def build(b, g):
        def call(supply, reader):
            def alloc(l):
                return lam([P, P, P, C], lambda a, i, j, c: supply(l, (a, i, j), c))
            return term(alloc(0), alloc(1), lam([S]*3, reader))
        return make(b, g, call)
    return lam([o, G], build)


def structural(term):
    # Prefix, each Word, six directed rings, two guards and the list
    # ring for each of the three ports. No nonemptiness constraints.
    def build(b, g, call):
        z = K(b)
        dead = [K(z)]*3 + [z]*3

        def send(c, updates):
            a = list(dead)
            for q, t in updates.items():
                a[q] = t
            return c(*a)

        if key == 'prefix':
            return call(lambda l, p, c: send(c, {}), lambda *w: g(I))
        kind, i, j = key
        if kind == 'word':
            return call(lambda l, p, c: send(c, {3+i: I}), lambda *w: g(w[i]))
        if kind == 'ring':
            def hop(l, p, c):
                return send(c, {3+i: lam([o], lambda x: send(c, {3+j: K(x)})), 3+j: I})
            return g(lam([o], lambda x: call(hop, lambda *w: w[j](w[i](x)))))
        if kind == 'guard':
            def guard(l, p, c):
                return send(c, {i: left, 3+j: lam([o], lambda x: p[i](x, b))})
            return call(guard, lambda *w: g(w[j]))
        assert kind == 'list'

        def ring(l, p, c):
            f = lam([o, o], lambda x, y: send(c, {4: K(x)}))
            return send(c, {i: f, 3: lam([o], lambda x: p[i](x, b)), 4: I})
        return g(lam([o], lambda x: call(ring, lambda v, t, h: t(v(x)))))

    for key in (['prefix'] + [('word', i, 0) for i in range(3)] +
                [('ring', i, j) for i, j in permutations(range(3), 2)] +
                [('guard', i, j) for i in range(3) for j in range(2)] +
                [('list', i, 0) for i in range(3)]):
        yield row(term, build)


def walk(model):
    _, incoming, _, hword = model
    path = []
    todo = hword
    while todo:
        i = todo[0]
        path.append(i)
        todo = incoming[i][0]
    return tuple(path)


def reference(model, test):
    """Direct graph evaluation without restarts."""
    labels, edges, vword, _ = model
    route, selected, lists, signs, default = test
    path = walk(model)

    def pass_at(d):
        def events(i, q):
            if i == d and signs[q] is not None:
                yield from signs[q]  # '' is skip.
                return
            for a in lists[q][labels[i]]:
                for j in edges[i][a]:
                    yield from events(j, a)
        scan = vword if route == 'V' else (j for j in path if j > d)
        return next((event for j in scan for event in events(j, 0)), default) == '+'
    return all(pass_at(i) for i in path if labels[i] in selected)


def query(term, test):
    route, selected, lists, signs, default = test

    def build(b, g, call):
        def run(x):
            def supply(l, p, c):
                predecessor = p[0](x, b)

                def linked(slot, y, marked=False):
                    if marked and signs[slot] is not None:
                        return {'+': predecessor, '-': b, '': y}[signs[slot]]
                    for a in reversed(lists[slot][l]):
                        y = p[a](y, b)
                    return y

                def enter(marked):
                    if marked:
                        value = predecessor if default == '+' else b
                    else:
                        value = enter(True) if l in selected else predecessor
                        if route == 'chain':
                            value = linked(0, value)
                    command = K(K(value))
                    send = [lam([o, o], lambda w, _: linked(q, w, marked)) for q in (1, 2)]
                    if route == 'V':
                        v = lam([o], lambda y: linked(0, y, marked))
                        t = K(value) if marked else I
                    else:
                        v = t = K(b)
                    return c(command, *send, v, t, K(value))
                return enter(False)

            def reader(v, t, h):
                return v(t(h(x))) if route == 'V' else h(x)
            return call(supply, reader)
        return g(lam([o], run))
    return row(term, build)


def cases():
    n = ()
    e = (n, n, n)
    # First chain 4 2 1 0. Position 3 can be seen as a receiver
    # in V, or in a recursive list, but not as a body on this chain.
    labels = (0, 0, 1, 1, 1)
    v = (3, 2, 0, 1, 4, 0)
    h = (4, 3, 1, 0, 2, 4)
    edges = (e, ((0,), (0,), ()), ((1, 0), (1, 0), (1, 1)),
             ((1,), (), (0,)), ((2, 3, 2), (0,), (3,)))
    yield labels, edges, v, h
    yield labels, edges[:-1]+(((3, 2, 2), (0,), (3,)),), v, h
    yield labels, edges, v, (1, 2, 3, 4, 0)
    yield (0, 0, 1), (e, ((0,), (0,), ()), ((1,), (), (1,))), (1, 2, 0), (2, 1, 0)
    yield (0, 0, 0), (e, ((0,), (0,), ()), ((1,), (1,), (0,))), (1, 2, 0), (2, 1, 0)
    yield (0,), (e,), (0,), (0,)
    yield (), (), (), ()
    for size in range(2, 7):
        ids = tuple(range(size))
        yield ((0,)*size, tuple(((i-1,), (), ()) if i else e for i in ids),
               ids, ids[::-1])


ZERO = ((), ())
ONE = ((1,), (1,))
TWO = ((2,), (2,))
BOTH = ((1, 2), (1, 2))
ONLY = ((), (1, 2))


def tests():
    for route, default in product(('chain', 'V'), '+-'):
        for lists in [(BOTH, ZERO, ZERO), (ONLY, ONE, TWO),
                      (ONE, ZERO, ZERO), (TWO, TWO, ONE),
                      (((2, 1), (2, 1)), TWO, ONE)]:
            for pair in [('+', '-'), ('-', '+'), ('+', None), ('', '-')]:
                yield route, (0,), lists, (None, *pair), default
        yield route, (0, 1), (ZERO, ZERO, ZERO), (None, '+', '-'), default
        yield route, (1,), (BOTH, ZERO, ZERO), ('+', '-', '-'), default


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert list(map(order, [P, C, Y, X, J.ty])) == [2, 3, 4, 5, 4]
    totals = {'V': [0, 0], 'chain': [0, 0]}
    both = basis = ok = bad = 0
    for i, model in enumerate(cases()):
        term = printed(model)
        check_long(term)
        assert term.ty == X
        good = list(structural(term))
        assert len(good) == 19
        for t in good:
            assert normal(t) == normal(ROW) and iterative(t)
            basis += 1
        answers = {}
        failures = []
        for spec in tests():
            expected = reference(model, spec)
            test = query(term, spec)
            assert expected == (normal(test) == normal(ROW)) == iterative(test), (i, spec, expected)
            totals[spec[0]][int(expected)] += 1
            answers[spec] = expected
            if spec[0] == 'V':
                both += expected != answers[('chain', *spec[1:])]
            (good if expected else failures).append(test)
        if i < 7:
            assert normal(pack(good[:19]+good[19:25])) == normal(J)
            ok += 1
            if failures:
                assert normal(pack(good[:19]+failures[:1])) != normal(J)
                bad += 1
        if i < 5:
            print(i, walk(model), [answers[r, (0,), (BOTH, ZERO, ZERO), (None, '+', '-'), '-']
                                    for r in ('V', 'chain')])
    print('PASS', totals, basis, 'structural,', both, 'disagreements,',
          ok, 'positive and', bad, 'negative products')


if __name__ == '__main__':
    main()
