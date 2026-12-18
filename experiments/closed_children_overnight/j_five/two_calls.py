"""Small finite checks of the two-request argument in order-five-j.tex.

Python 3.9+, no additional packages. The checks cover specific types
and written prefixes. They do not decide the general input.
"""
from functools import lru_cache
from itertools import product

from branch_sites import D, H, L, R, C_AR, at, trees
from catalogue import catalogue
from replay import I, K, ROW, S, arrow, lam, normal, o, order
from rows import ALL, C, N, PAIRS, P, Y, callback, configs, left, read, right, shift, tables
from support import check_row


def related(a, b):
    """At a first-order slot one side misses or both project alike."""
    return a == D or b == D or (a == b and a >= L)


def agree(t, u):
    if t == D or u == D:
        return True
    return (t != H and u != H and t[0] == u[0]
            and all(agree(v, w) for v, w in zip(t[1:], u[1:])))


def joint(arities):
    """Results of one literal tree at (p,b) and (b,p) for two holes."""
    out = [(D, D), (H, D), (D, H)]
    for i in arities:
        sub = joint({j: v for j, v in arities.items() if i != j})
        for arms in product(sub, repeat=arities[i]):
            out.append(tuple((i,) + tuple(ab[k] for ab in arms) for k in (0, 1)))
    return out


def mask(t):
    return sum(1 << i for i, a in enumerate(PAIRS) if at(t, a) == H)


def relation_checks():
    literal = joint(dict(enumerate(C_AR)))
    assert len(set(literal)) == len(literal)
    values = {mask(t): t for t in trees(C_AR)}
    assert set(values) == set(tables()[0])
    reps = {(mask(t), mask(u)) for t, u in literal}
    tests = [(i, j) for i, a in enumerate(PAIRS) for j, c in enumerate(PAIRS)
             if all(related(x, y) for x, y in zip(a, c))]
    rel = set()
    for a, b in product(values, repeat=2):
        ok = not any(a >> i & b >> j & 1 for i, j in tests)
        assert ok == agree(values[a], values[b])
        assert ok == any(a & x == a and b & y == b for x, y in reps)
        if ok:
            rel.add((a, b))
    print('C pairs, related, joint trees:', len(values)**2, len(rel), len(reps))

    # All productive dark tables in catalogue.py, identified inside only.
    shifts = {tuple(v[t] for t in values): v for _, v, _ in catalogue()}
    compatible = 0
    for f, g in product(shifts.values(), repeat=2):
        ok = not any(f[a] and g[b] for a, b in rel)
        assert ok == (not any(f[x] and g[y] for x, y in reps))
        compatible += ok
    print('Y shifts, ordered pairs, related:', len(shifts), len(shifts)**2, compatible)
    return rel


def supplies():
    for i, j in PAIRS:
        def supply(c, b, g, i=i, j=j):
            return c([K(K(b)), K(K(g(I))), left, right][i], [K(b), K(g(I)), I][j])
        yield supply
    for _, f, _ in configs():
        yield f
    # Both a new occurrence of c under the target binder and a repeated
    # call at a different pair of slots.
    yield lambda c, b, g: g(lam([o], lambda x: c(left, K(c(right, K(x))))))
    yield lambda c, b, g: c(lam([o, o], lambda a, d: c(right, K(a))), K(g(I)))
    yield lambda c, b, g: c(left, lam([o], lambda a: c(K(K(g(I))), K(a))))


def typed_tables():
    inside, before = tables()
    n = 0
    out = {}
    for expr in supplies():
        trials = []
        for level, arguments in enumerate((before, inside)):
            result = {}
            for m, body in arguments.items():
                term = read(lambda b, g, p: expr(callback(body, b, g, p), b, g), level)
                ok = normal(term) == normal(ROW)
                check_row(term, ok)
                result[m] = ok
                n += 1
            trials.append(result)
        out[tuple(tuple(d.values()) for d in trials)] = tuple(trials)
    print('typed applications, distinct joint Y tables:', n, len(out))
    return list(out.values())


def profiles(tabs, rel):
    # One call with just the two slots, b and z. Set z=b for a before
    # answer and z=p for the attempt to transmit z on a dark supply.
    literals = [(mask(t), mask(darken(t))) for t in trees(C_AR)]
    hits, gates, split = set(), set(), set()
    for i, (f0, f1) in enumerate(tabs):
        for j, (g0, g1) in enumerate(tabs):
            if any(f1[a] and g1[b] for a, b in rel):
                split.add((i, j))
            for a, d in literals:
                k = d | d << N
                if f0[k] and g0[k]:
                    hits.add((i, j))
                if f0[k] and g1[a]:
                    gates.add((i, j))
    assert not any(a == b for a, b in gates | split)
    solved = set(hits)
    for i, j in product(range(len(tabs)), repeat=2):
        if (i, i) in hits and (j, j) in hits and (
                (i, j) in gates | split or (j, i) in gates):
            solved.add((i, j))
    print('one-call common, gate, split, solvable:', len(hits), len(gates),
          len(split), len(solved))
    return hits, gates, split, solved


def darken(t):
    return D if t in (D, H) else (t[0],) + tuple(darken(u) for u in t[1:])


def written_prefix(tabs, rel):
    """All reduced tails of y (lambda f v. y (lambda r s. tail)).

    Keep the old pair (f,v) in the scope of the second call. Compute
    the arguments of the inner callback on all 12 x 12 assignments.
    """
    hits, gates, split, solved = profiles(tabs, rel)
    assignments = [a + b for a, b in product(PAIRS, repeat=2)]
    selected = [[sum(1 << i for i, a in enumerate(assignments) if a[k] == v)
                 for v in (H, L, R)] for k in range(4)]

    @lru_cache(None)
    def truth(t):
        if t in (D, H):
            return t * ((1 << (N*N)) - 1)
        h, l, r = selected[t[0]]
        return h | l & truth(t[1]) | (r & truth(t[2]) if len(t) == 3 else 0)

    @lru_cache(None)
    def evaluate(v, level):
        cells = [(v >> (N*i)) & ALL for i in range(N)]
        if level:
            return tuple(i for i, (_, f1) in enumerate(tabs)
                         if f1[sum(f1[k] << j for j, k in enumerate(cells))])
        shifted = [cells[PAIRS.index((shift(a), shift(b)))] for a, b in PAIRS]
        both = [k | s << N for k, s in zip(cells, shifted)]
        out = []
        for i, (f0, f1) in enumerate(tabs):
            outer0 = sum(f0[k] << j for j, k in enumerate(both))
            outer1 = sum(f1[k] << j for j, k in enumerate(cells))
            if f0[outer0 | outer1 << N]:
                out.append(i)
        return tuple(out)

    common, direct, tails = set(), set(), trees(C_AR + C_AR)
    for term in tails:
        ok = evaluate(truth(darken(term)), 0)
        transfer = evaluate(truth(term), 1)
        common.update(product(ok, repeat=2))
        direct.update(product(ok, transfer))
    assert common <= solved
    assert direct - split <= gates
    # Indices in supplies(): D,H and the final nested supplier, then
    # the penultimate supplier tested against L,D and L,H.
    assert len(tabs) == 19 and common - hits == {(1, 18), (18, 1)}
    assert direct - gates == {(17, 6), (17, 7)}
    assert not any(i == j for i, j in direct)
    print('two calls, tails, common, new common, gates, gates needing split:',
          len(tails), len(common), len(common-hits), len(direct), len(direct-gates))


def examples():
    assert [order(t) for t in (o, S, C, Y, arrow(Y, Y, o, o))] == [1, 2, 3, 4, 5]
    literal = lambda c: lam([P, S], c)
    single = lam([Y, Y, o], lambda y, w, b:
                 y(literal(lambda f, v: f(w(literal(lambda h, u: u(b))), b))))
    fork = lam([Y, Y, Y, o], lambda x, y, w, b:
               x(literal(lambda f, v: f(y(literal(lambda h, u: b)),
                                         w(literal(lambda h, u: b))))))
    assert order(single.ty) == order(fork.ty) == 5
    n = 0
    for t, level in product((0, 1), repeat=2):
        def args(b, g, p):
            hit = p if level else g(I)
            y = lam([C], lambda c: c(left if t else K(K(hit)), K(b)))
            w = lam([C], lambda c: c(K(K(b)), K(hit if t else b)))
            return y, w

        def select(b, g, p):
            hit = p if level else g(I)
            x = lam([C], lambda c: c(right if t else left, K(b)))
            y = lam([C], lambda c: b if t else hit)
            w = lam([C], lambda c: hit if t else b)
            return x, y, w

        check_row(read(lambda b, g, p: single(*args(b, g, p), b), level), True)
        check_row(read(lambda b, g, p: fork(*select(b, g, p), b), level), True)
        n += 2
        for j, tree in product((0, 1), trees(C_AR, inside=False)):
            def body(b, g, p):
                def callback_body(f, v):
                    def build(u):
                        if u == D:
                            return b
                        return (f, v)[u[0]](*(build(k) for k in u[1:]))
                    return build(tree)
                return args(b, g, p)[j](literal(callback_body))
            expected = (t == j and at(tree, [(H, D), (D, H)][t]) == H)
            check_row(read(body, level), expected)
            n += 1
    print('typed depth-two answers and one-call controls:', n)

    # The two strict differences found in the mask test. Check simple
    # concrete witnesses by actual reduction, with no mask lookup.
    examples = list(supplies())
    twice = lam([Y, o], lambda y, a: y(literal(lambda f, v:
                v(y(literal(lambda r, s: r(s(a), a)))))))
    transfer = lam([Y, o, o], lambda y, z, a: y(literal(lambda f, v:
                   y(literal(lambda r, s: f(z, r(s(a), s(a))))))))
    assert order(twice.ty) == order(transfer.ty) == 5
    for i in (1, 18, 17, 6, 7):
        def trial(b, g, p):
            y = lam([C], lambda c: examples[i](c, b, g))
            return twice(y, b) if i in (1, 18) else transfer(y, p, b)
        check_row(read(trial, int(i in (6, 7))), True)
    print('typed strict differences:', 5)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    relation = relation_checks()
    written_prefix(typed_tables(), relation)
    examples()
    print('PASS')
