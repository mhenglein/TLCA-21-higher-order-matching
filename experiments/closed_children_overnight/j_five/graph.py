"""Small tests of the graph reduction in graph.md (two ports, two letters)."""
from itertools import permutations

from crossing import iterative
from permutations import P, left, right, check_long
from replay import G, I, J, K, ROW, S, arrow, lam, normal, o, order, pack

R = arrow(S, S, S, o)
OPS = [P, P, S, S, S]
C = arrow(*OPS, o)
A = arrow(P, P, C, o)
X = arrow(A, A, R, o)

# A model is (letters, two incoming lists per node, V permutation).
# Positions and ports start at 0. The reader order is V,T,H.


def printed(model, unused=False, internal=False):
    labels, edges, vis = model
    ids = tuple(range(len(labels)))
    assert sorted(vis) == list(ids) and len(edges) == len(ids)
    assert all(0 <= j < i for i, es in enumerate(edges) for e in es for j in e)

    def build(a, b, r):
        def go(i, data, dormant=None):
            def fold(q, x, z):
                for j in reversed(edges[i][q]):
                    x = data[j][q](x, z)
                if q == 0 and i == 1 and (unused or internal):
                    def wrapper(f, *ops):
                        return f(x, z)
                    if dormant is not None:
                        return dormant(x, z)
                    return a(left, left, lam(OPS, wrapper))
                return x
            if i < len(ids):
                return (a, b)[labels[i]](
                    *(lam([o, o], lambda x, z: fold(q, x, z)) for q in (0, 1)),
                    lam(OPS, lambda *args: go(i+1, data+[args], dormant)))

            def word(j, path, x):
                for pos in reversed(path):
                    x = data[pos][2+j](x)
                return x
            return r(*(lam([o], lambda x: word(j, path, x))
                       for j, path in enumerate((vis, ids, ids))))

        def extra(f, *slots):
            return go(0, [], f)
        return a(left, left, lam(OPS, extra)) if unused else go(0, [])
    return lam([A, A, R], build)


def wire_row(t, make):
    def build(b, g):
        def call(alloc, reader):
            return t(*(lam([P, P, C], lambda i, j, c: alloc(l, (i, j), c))
                       for l in [0, 1]), lam([S]*3, reader))
        return make(b, g, call)
    return lam([o, G], build)


def structural(t):
    def make(b, g, call):
        z, d = K(b), K(K(b))

        def send(c, updates):
            args = [d, d, z, z, z]
            for i, v in updates.items():
                args[i] = v
            return c(*args)

        if key == 'prefix':
            return call(lambda l, p, c: send(c, {}), lambda *ws: g(I))
        tag, i, j = key
        if tag == 'word':
            return call(lambda l, p, c: send(c, {2+i: I}), lambda *ws: g(ws[i]))
        if tag == 'ring':
            def hop(l, p, c):
                return send(c, {2+i: lam([o], lambda x: send(c, {2+j: K(x)})), 2+j: I})
            return g(lam([o], lambda x: call(hop, lambda *ws: ws[j](ws[i](x)))))
        if tag == 'guard':
            def guard(l, p, c):
                return send(c, {i: left, 2+j: lam([o], lambda x: p[i](x, b))})
            return call(guard, lambda *ws: g(ws[j]))
        if tag == 'nonempty':
            def needed(l, p, c):
                return send(c, {i: right, 2: lam([o], lambda x: p[i](b, x)) if l == j else I})
            return call(needed, lambda v, *rest: g(v))
        assert tag == 'list'

        def enter(l, p, c):
            jump = lam([o, o], lambda x, y: send(c, {3: K(x)}))
            return send(c, {i: jump, 2: lam([o], lambda x: p[i](x, b)), 3: I})
        return g(lam([o], lambda x: call(enter, lambda v, t, h: t(v(x)))))

    for key in (['prefix'] + [('word', i, 0) for i in range(3)] +
                [('ring', i, j) for i, j in permutations(range(3), 2)] +
                [('guard', i, j) for i in range(2) for j in range(2)] +
                [('list', i, 0) for i in range(2)] +
                [('nonempty', i, j) for i in range(2) for j in range(2)]):
        yield key, wire_row(t, make)


def predicate(model, spec):
    """Independent graph test. Words expand into the list of signs."""
    labels, edges, vis = model
    selected, body, progress, mark, default = spec

    def probe(d):
        def work(i, q):
            cmd = (body if q == 2 else progress[q])[labels[i]]
            action = mark[q] if i == d else None
            if action is not None:
                return list(action)
            return [sign for port in cmd for j in edges[i][port] for sign in work(j, port)]
        return next((sign for i in vis for sign in work(i, 2)), default) == '+'
    return all(probe(d) for d, label in enumerate(labels) if label in selected)


def query(t, spec):
    selected, body, progress, mark, default = spec

    def build(b, g, call):
        def alloc(l, p, c):
            def enter(saved):
                def wire(q, x):
                    action = mark[q] if saved is not None else None
                    if action == '+':
                        return saved
                    if action == '-':
                        return b
                    if action == '':
                        return x
                    for port in reversed((body if q == 2 else progress[q])[l]):
                        x = p[port](x, b)
                    return x

                if saved is not None:
                    stop, h = K(saved if default == '+' else b), K(b)
                else:
                    stop = I
                    h = lam([o], enter) if l in selected else I
                return c(*(lam([o, o], lambda x, y: wire(q, x)) for q in (0, 1)),
                         lam([o], lambda x: wire(2, x)), stop, h)
            return enter(None)
        return g(lam([o], lambda x: call(alloc, lambda v, t, h: v(t(h(x))))))
    return wire_row(t, build)


def probes():
    both = (0, 1)
    empty = ((), ())
    zero = ((0,), (0,))
    one = ((1,), (1,))
    none = (empty, empty)
    for port, seq in enumerate((zero, one)):
        for signs in [('-', '+'), ('+', '-')]:
            marker = [None, None, signs[1]]
            marker[port] = signs[0]
            yield both, seq, none, tuple(marker), '-'
        for label in (0, 1):
            yield (label,), seq, none, ('+', '+', ''), '-'
    # Different priorities at the same receiver, then a two-step and a
    # transitive lookup. Marked endpoints may occur many times.
    for seq in [(0, 1), (1, 0)]:
        yield both, (seq, seq), none, ('+', '-', None), '+'
    yield (0,), one, (empty, zero), ('+', None, None), '-'
    yield (0,), zero, (zero, empty), ('+', None, None), '-'
    yield (1,), ((), (1,)), (one, zero), ('-', '+', ''), '+'


def order_examples():
    # f_a reports the test sign only on visiting the marked sender.
    # A first recipient tie is broken by the written order of ports.
    source = (0,)
    empty = ((), ())
    nil = (empty, empty)
    source_first = (source, ((), (0,)), nil, ('-', None, '+'), '-')
    first_a = (source, ((), (0, 1)), nil, ('+', '-', ''), '-')
    strict_a = (source, ((), (1, 0)), nil, ('+', '-', ''), '-')
    two_steps = (source, ((), (1,)), (empty, ((0,), (0,))), ('+', None, ''), '-')
    e = (empty, ((0,), ()), ((), (0, 1)))
    tie = (empty, ((0,), (0,)), ((), (1,)))
    for lists, v, truth in [
            (e, (0, 1, 2), (True, True, True, True)),
            (e, (1, 0, 2), (False, True, True, True)),
            (e, (0, 2, 1), (True, False, False, True)),
            (tie, (0, 1, 2), (True, True, False, True))]:
        model = ((0, 1, 1), lists, v)
        t = printed(model)
        check_long(t)
        for test, value in zip([source_first, first_a, strict_a, two_steps], truth):
            row = query(t, test)
            assert predicate(model, test) == (normal(row) == normal(ROW)) == iterative(row) == value
            yield value


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert list(map(order, [P, C, A, X, J.ty])) == [2, 3, 4, 5, 4]
    count = prods = hits = misses = 0
    empty = ((), ())
    edges = (empty, ((0,), ()), ((1,), (0,)), ((0, 2, 0), (1, 2)))
    models = [((), (), ()), ((1,), (empty,), (0,))]
    for vis in [(0, 1, 2, 3), (3, 2, 1, 0), (1, 3, 0, 2), (2, 0, 3, 1)]:
        models.append(((0, 1, 1, 0), edges, vis))
    models.append(((0, 0, 1), (empty, ((0,), ()), ((1, 0), (1,))), (2, 1, 0)))
    for model in models:
        t = printed(model)
        check_long(t)
        assert t.ty == X
        good = []
        labels, incoming, _ = model
        for key, row in structural(t):
            expected = True
            if key != 'prefix' and key[0] == 'nonempty':
                _, q, l = key
                expected = all(e[q] for i, e in enumerate(incoming) if labels[i] == l)
            assert (normal(row) == normal(ROW)) == iterative(row) == expected, (model, key)
            if expected:
                good.append(row)
            count += 1
        for spec in probes():
            row = query(t, spec)
            expected = predicate(model, spec)
            assert (normal(row) == normal(ROW)) == iterative(row) == expected, (model, spec)
            if expected:
                good.append(row)
                hits += 1
            else:
                misses += 1
            count += 1
        assert normal(pack(good)) == normal(J)
        prods += 1
    for t in [printed(models[2], unused=True), printed(models[2], internal=True)]:
        check_long(t)
        for key, row in structural(t):
            if key[0] == 'nonempty':
                continue
            assert (normal(row) == normal(ROW)) == iterative(row) == (key != ('list', 0, 0)), key
            count += 1
    comparisons = list(order_examples())
    assert len(comparisons) == 16 and sum(comparisons) == 12
    print('PASS:', len(comparisons), 'worked comparisons,', len(models), 'models,', hits, 'true and', misses,
          'false graph queries,', count, 'rows in two evaluators,', prods, 'products')


if __name__ == '__main__':
    main()
