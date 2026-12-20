"""Boundary checks for Corollaries 23.2 and 23.3. Python 3.9+."""
from itertools import product

from bounded_returns import (G, I, K, P, S, Search, Term, arrow, b, fst, g, lam, normal,
                             o, p, require, run, snd, validate)
from lists_prepare import check, replace
from replay import J


def simultaneous():
    # An inner copy of X supplies an argument to Y inside another X.
    x, y, unused = (Term(t, 'var') for t in (P, P, o))

    def body(h):
        good, bad = h(I), h(K(h(I)))
        return x(y(bad, x(good, bad)), bad)

    t = lam([G], body)
    erased = lam([o], lambda _: t)(unused)
    validate(erased, {x, y, unused})
    blank = lam([o, o], lambda _a, _b: b)
    for left, right in product((fst, snd, blank), repeat=2):
        env = {x: left, y: right, unused: b}
        closed = replace(erased, env)
        assert closed.ty == J.ty
        check(closed(g), 0, left is fst and right is snd)
        if left is fst and right is snd:
            assert normal(replace(t, env)) == normal(J)
    # The declaration of the erased unknown still requires a term.
    assert run([], [], 0, pure=True).status == 'EMPTY_AT_CAP'
    assert run([], [], 0).status == 'FOUND'
    for w in (0, 1):
        assert run([], [(w, ())], 0).status == 'EMPTY_AT_CAP'


def repeats_and_cuts(pure):
    # g and its long expansion denote the same request. 37 > 9 * 2^2.
    eta = lam([S], lambda t: g(lam([o], lambda x: t(x))))
    twice = lam([S], lambda s: g(lam([o], lambda v: s(s(v)))))
    duplicates = [(0, ((g, eta, twice)[i % 3],)) for i in range(37)]
    require([G], duplicates, 1, pure=pure)
    # The two occurrences of h I have different addresses and depths.
    t = lam([P, S, G], lambda f, u, h: f(h(I), u(h(I))))
    rows = [(0, (a, I, g)) for a in (fst, snd)]
    for w, xs in rows:
        check(t(*xs), w, True)
    require([P, S, G], rows, 2, pure=pure)
    require([P, S, G], rows, 1, pure=pure, node_only=True)


def transport():
    """Equal tagged classes, including different beta-eta normal forms."""
    from basis_five import HIT, LABELS, LONG, Q, REPS, Y, hits, request, signature, support, term

    def alternate(key):
        w, name, a = key
        hit = HIT[w]
        y = {'O': lam([G], lambda _: g(K(b))),
             'C': REPS[w][Y]['C'],
             'D': lam([G], lambda h: h(K(h(K(b))))),
             'W': lam([G], lambda h: h(K(h(K(hit))))),
             'T': REPS[0][Y]['U'] if w else REPS[0][Y]['T'],
             'U': lam([G], lambda h: h(K(h(K(h(I)))))),
             'V': lam([G], lambda h: g(lam([o], lambda v: h(K(h(K(v)))))))}[name]
        return w, (y, hit if a else g(K(p if w else b)))

    def quote(t):
        return normal(lam([o, G, o], lambda z, h, q: replace(t, {b: z, g: h, p: q})))

    s = Search(30_000)
    s.types = (Y, o)
    changed = set()
    both = []
    for k in LABELS:
        w, (y, z) = request(k)
        v, (u, q) = alternate(k)
        assert w == v and signature(y, w) == signature(u, w) and hits(z, w) == hits(q, w)
        assert s.input(w, (y, z)) == s.input(v, (u, q))  # active, erased, shifted
        if (quote(y), quote(z)) != (quote(u), quote(q)):
            changed.add(k)
        for word in (Q, LONG):
            assert hits(term(word)(u, q), w) == (k in support(word))
        if k in support(Q):
            both.extend([alternate(k), request(k)])
    assert set(LABELS)-changed == {(0, 'C', 1), (1, 'C', 1), (0, 'T', 1)}
    assert len(both) == 26
    for pure in (True, False):
        for rows in (both, list(reversed(both))):
            require([Y, o], rows, 5, pure=pure)


def visits():
    # M=1. A cut counts rows at incomparable written nodes only.
    # Four identical children still have different addresses.
    ty = arrow(o, o, o, o, o)
    t = lam([ty, ty, o], lambda f, u, z: f(*(u(z, z, z, z) for _ in range(4))))
    validate(t, set())
    counts = [0, 0, 0]
    n = 0
    for w, hit in enumerate((g(I), p)):
        vals = [lam([o]*4, lambda *xs: b), lam([o]*4, lambda *xs: hit)]
        vals += [lam([o]*4, lambda *xs: xs[j]) for j in range(4)]
        for i, j, a in product(range(6), range(6), (0, 1)):
            yes = (0, 1, *([a]*4))[j]
            yes = bool((0, 1, *([yes]*4))[i])
            check(t(vals[i], vals[j], (b, hit)[a]), w, yes)
            n += 1
            if yes:
                counts[0] += 1
                counts[1] += int(i >= 2)
                counts[2] += int(i >= 2 and j >= 2)
    assert counts == [72, 48, 32] and sum(counts) > n == 144


def add(xs, ys):
    return {(a+c, b+d) for a, b in xs for c, d in ys}


def cuts():
    # All pairs (global, local) for a cut of one abstract row tree.
    # The empty cut permits unused child positions at each step.
    for m in range(1, 5):
        g0 = {(0, 0), (1, 0)}
        l0 = {(0, 0), (0, 1)}
        global_cuts, local_cuts = g0, l0
        for h in range(1, 5):
            assert max(a+b for a, b in global_cuts) == m**(h-1)
            assert max(b for a, b in global_cuts) == m**(h-1)-1
            assert max(b for a, b in local_cuts) == m**(h-1)
            if h < 4:
                extra = {(0, 0)}
                for _ in range(m-1):
                    extra = add(extra, local_cuts)
                global_cuts = g0 | add(global_cuts, extra)
                local_cuts = l0 | add(local_cuts, extra)


if __name__ == '__main__':
    simultaneous()
    transport()
    for mode in (True, False):
        repeats_and_cuts(mode)
    visits()
    cuts()
    print('simultaneous substitution, 21 changed representatives, repeats, mixed depths, visits and cuts OK')
