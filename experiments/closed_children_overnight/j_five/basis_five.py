"""Finite basis at A = ((G -> o) -> o -> o), G = (o -> o) -> o.

Independent chain closure for the argument classes, then typed checks of
the basis in section 23.1. Python 3.9+. The candidate sweep is bounded.
"""
from collections import Counter
from itertools import product

from bounded_returns import G, I, K, S, Search, arrow, b, g, lam, normal, o, order, p, validate
from lists_prepare import check, replace, row
from replay import ROW

Y = arrow(G, o)
A = arrow(Y, o, o)
HIT = (g(I), p)
Z, P, Q, LONG = ('z',), ('y', 'z'), ('y', 0, 'z'), ('y', 0, 'y', 1, 'z')


def inputs(w):
    a = HIT[w]
    s = {'0': K(b), '1': K(a), 'i': I}
    h = {'d': lam([S], lambda _: b), 'e': lam([S], lambda _: a),
         'r': lam([S], lambda u: u(b)), 't': lam([S], lambda u: u(a))}
    y = {'O': lam([G], lambda _: b), 'C': lam([G], lambda _: a),
         'D': lam([G], lambda f: f(K(b))), 'W': lam([G], lambda f: f(K(a))),
         'T': lam([G], lambda f: f(I))}
    if w == 0:
        h['g'] = g
        y['U'] = lam([G], lambda f: f(K(f(I))))
        y['V'] = lam([G], lambda f: g(lam([o], lambda x: f(K(x)))))
    return {S: s, G: h, Y: y}


REPS = inputs(0), inputs(1)
LABELS = tuple((w, y, z) for w in (0, 1) for y in REPS[w][Y] for z in (0, 1))
ERASE = dict(zip("OCDWTUV", "OODDTUO"))
SHIFT = {**ERASE, 'U': 'T'}


def request(key):
    w, y, z = key
    return w, (REPS[w][Y][y], HIT[w] if z else b)


def hits(t, w):
    result = normal(row(t, w)) == normal(ROW)
    check(t, w, result)
    return result


def signature(t, w):
    dom = t.ty[0]
    return tuple(int(hits(t(u), v)) for v in range(w, 2) for u in REPS[v][dom].values())


def closure(ty, w):
    """Close the chain grammar at G or Y. No bound on the chain length.

    A body ends at b, p or one name x. X in a column means it returns
    that still-free x. A binding letter may bind x, or leave x free.
    Record syntactic availability even if x is never returned.
    """
    columns = [(v, u) for v in range(w, 2) for u in REPS[v][ty[0]]]
    X = 2
    seen = {(c == X, (c,) * len(columns)) for c in ([0, 1, X] if w else [0, X])}
    todo = list(seen)

    def act(u, a, bind):
        if u in ('0', 'd'):
            return 0
        if u in ('1', 'e'):
            return 1
        if u == 'g':
            return int(bind and a == X)
        if u == 'i':
            return a
        assert u in ('r', 't')
        return int(u == 't') if bind and a == X else a

    while todo:
        free, vec = todo.pop()
        # The parameter s at G is unary and binds nothing. At Y, h
        # introduces a ground binder. The literal g always binds one.
        for literal, bind in product((False,) if w else (False, True), (False, True)):
            if bind and (not free or (ty == G and not literal)):
                continue
            out = tuple(act(('g' if v == 0 else 'd') if literal else u, a, bind)
                        for (v, u), a in zip(columns, vec))
            key = free and not bind, out
            if key not in seen:
                todo.append(key)
                seen.add(key)
    return {v for free, v in seen if not free}


def tables():
    assert list(map(order, [o, S, G, Y, A])) == [1, 2, 3, 4, 5]
    search = Search(50_000)
    for w in (1, 0):
        actual = {}
        for ty in (G, Y):
            table = {name: signature(t, w) for name, t in REPS[w][ty].items()}
            assert len(set(table.values())) == len(table)
            assert set(table.values()) == closure(ty, w)
            actual[ty] = table
        pool = search.callback(G, w)
        masks = {tuple(int((s,) in key[v-w]) for v in range(w, 2) for s in range(3))
                 for key in pool}
        assert masks == closure(G, w)
        for name, t in REPS[w][Y].items():
            erased = replace(t, {g: lam([S], lambda _: b), p: b})
            assert signature(erased, w) == actual[Y][ERASE[name]]
            assert signature(erased, 1) == signature(REPS[1][Y][SHIFT[name]], 1)
            if not w:
                assert signature(t, 1) == signature(erased, 1)
    assert len(LABELS) == 24


def words(depth, spare, n=0):
    if depth == 1:
        yield ('z',)
        if spare:
            yield ('b',)
        return
    for rest in words(depth-1, spare, n+1):
        yield ('y',) + rest
    for i in range(n):
        for rest in words(depth-1, spare, n):
            yield (i,) + rest


def term(word):
    def body(y, z):
        def at(i, slots):
            a = word[i]
            if i == len(word)-1:
                return {'z': z, 'b': b}[a]
            if a == 'y':
                return y(lam([S], lambda u: at(i+1, slots+(u,))))
            return slots[a](at(i+1, slots))
        return at(0, ())
    t = lam([Y, o], body)
    validate(t, {b} if word[-1] == 'b' else set())
    assert t.ty == A
    return t


def prediction(word, key):
    _, y, z = key
    a = bool(z and word[-1] == 'z')
    if len(word) == 1:
        return a
    used = any(isinstance(c, int) for c in word)
    return {'O': False, 'C': True, 'D': a and not used, 'W': a or used,
            'T': a, 'U': a, 'V': word[1] == 0}[y]


def support(word):
    return frozenset(key for key in LABELS if prediction(word, key))


def downset(maxima):
    masks = set()
    for s in maxima:
        m = sum(1 << LABELS.index(k) for k in s)
        i = m
        while True:
            masks.add(i)
            if not i:
                break
            i = (i-1) & m
    return masks


def sweep(spare, limit=6):
    counts, first, forms = Counter(), {}, set()
    for d in range(1, limit+1):
        for word in words(d, spare):
            t = term(word)
            closed = lam([o], lambda v: replace(t, {b: v}))
            _, code = normal(closed)
            depth = 1
            while code[1]:
                child, = code[1]
                depth += 1
                code = child
            assert depth == d
            forms.add(normal(closed))
            s = frozenset(k for k in LABELS if hits(t(*request(k)[1]), k[0]))
            assert s == support(word), word
            counts[d] += 1
            first.setdefault(s, word)
    assert len(forms) == sum(counts.values())
    assert len(first) == (8 if spare else 4)
    maxima = {s for s in first if not any(s < r for r in first)}
    assert {first[s] for s in maxima} == {Z, P, Q}
    assert [len(support(word)) for word in (Z, P, Q)] == [12, 11, 13]
    assert [len(first[support(word)]) for word in (Z, P, Q)] == [1, 2, 3]
    assert max(len(s)*(2**(len(first[s])-1)-1) for s in maxima) == 39
    assert support(LONG) == support(Q)
    assert len(downset(maxima)) == 13_184
    return counts, len(first)


if __name__ == '__main__':
    tables()
    for spare in (False, True):
        counts, num = sweep(spare)
        print('spare', spare, 'terms per depth', list(counts.values()), 'supports', num)
    print('24 requests, maximal supports 12/11/13, 13184 accepted subsets')
