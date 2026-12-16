"""Small checks for joint.md, Python 3.9+ and the local scripts."""
from itertools import permutations, product

from one import B, H, T, run
from probes import apply, unary_code, words
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read

C = arrow(S, S, o)
Y = arrow(C, o)
W = arrow(S, C, o)
CS = words(2)
US = list(product((B, H, T), repeat=2))


def val(c, a, b):
    return run(c[0], (a, b), c[1])


def restart(c):
    return val(c, unary_code(lambda x: val(c, B, x)), T)


def relation():
    # Lift "not all hit" to the unary values and callback values.
    base = [v for v in product((B, H), repeat=3) if not all(v)]
    unary = [v for v in product((B, H, T), repeat=3) if all(
        not all(map(apply, v, x)) for x in base)]
    assert all((B in v or v == (T, T, T)) == (v in unary)
               for v in product((B, H, T), repeat=3))
    assert not any(u[0] == T and u[1] == H and apply(u[2], H) for u in unary)
    for t, s in product(range(3), repeat=2):
        # query results 0 or 1 are projections, 2 denotes a constant hit
        good = all((x[0], (x[1], y[1], H)[t], (x[2], y[2], H)[s]) in base
                   for x, y in product(base, repeat=2))
        assert good == (t == s == 0)
    # Bit tables on the allowed pairs of related arguments.
    inputs = list(product(unary, repeat=2))
    hits = [{c: sum(val(c, a[i], b[i]) << k for k, (a,b) in enumerate(inputs))
             for c in CS} for i in range(3)]
    total = 0
    for x, y, z in product(CS, repeat=3):
        if hits[0][x] & hits[1][y] & hits[2][z]:
            continue
        total += 1
        assert not (val(x, T, T) and val(y, H, B) and restart(z))
        for f, g, h in unary:
            a = val(x, T, f)
            b = val(y, val(y, T, apply(g, B)), B)
            assert not (a and b and val(z, T, B))
            assert not (a and b and val(z, B, T))
    print(len(unary), 'unary triples and', total, 'callback triples related')


def prefixes():
    # Every monotone predicate on the ten callbacks, including all actual E.
    vals = {c: tuple(val(c, *v) for v in US) for c in CS}
    le = [(x, y) for x, y in permutations(CS, 2)
          if all(a <= b for a, b in zip(vals[x], vals[y]))]
    assert len(set(vals.values())) == len(CS) == 10
    n = 0
    for bits in product((B, H), repeat=10):
        f = dict(zip(CS, bits))
        if any(f[x] > f[y] for x,y in le):
            continue
        probe = {w: unary_code(lambda z: f[w,z]) for w,_ in CS}
        for w, end in CS:
            row = [T, T]
            for j, i in enumerate(w):
                row[i] = probe[w[:j+1]]
                assert apply(probe[w[:j]], f[w,end]) == f[w,end]
            assert apply(probe[()], run(w, row, end)) == f[w,end]
        n += 1
    print(n, 'monotone predicates,', n*len(CS), 'word reconstructions')


def observer(label, b, g, p):
    def at(u, v):
        if label == 'q':
            return g(lam([o], lambda z: u(v(z))))
        if label == 't':
            return u(v(b))
        if label == 's':
            return v(u(p))
        if label == 'left':
            return u(p)
        assert label == 'right'
        return v(p)
    return lam([S, S], at)


def higher(mode, b, p):
    def at(c):
        if mode == 'D':
            return c(I, I)
        if mode == 'A':
            return c(K(p), K(b))
        assert mode == 'L'
        return c(lam([o], lambda x: c(K(b), K(x))), I)
    return lam([C], at)


def typed():
    def parameters(label, b, g, p, dark):
        e = observer(label, b, g, p)
        if not dark:
            return higher(dict(q='D', t='A', s='L')[label], b, p), e

        def at(f, c):
            if label == 'q':
                return c(I, f)
            if label == 't':
                return c(lam([o], lambda x: c(I, K(f(b)))), K(b))
            if label == 'left':
                return c(I, K(b))
            return c(K(b), I)
        return lam([S, C], at), e, dict(q=I, t=K(p)).get(label, K(b))

    count = 0
    for dark in (False, True):
        if not dark:
            labels = ('q','t','s')
            report = [
                (lam([Y,C], lambda y,e: y(e)), []),
                (lam([Y,C], lambda y,e: e(I,I)), ['t']),
                (lam([Y,C], lambda y,e: y(lam([S,S], lambda u,v: e(v,u)))), ['t','s'])]
        else:
            labels = ('q','t','left','right')
            report = [
                (lam([W,C,S], lambda y,e,w: y(w,e)), []),
                (lam([W,C,S], lambda y,e,w: e(w,I)), ['left']),
                (lam([W,C,S], lambda y,e,w: e(I,w)), ['right']),
                (lam([W,C,S], lambda y,e,w: e(I,I)), ['t']),
                (lam([W,C,S], lambda y,e,w: y(I,e)), ['t'])]
        for t, fails in report:
            assert order(t.ty) == 5 and order(J.ty) == 4
            tests = []
            for label in labels:
                row = read(lambda b,g,p: t(*parameters(label,b,g,p,dark)), label != 'q')
                check_row(row, label not in fails)
                count += 1
                tests.append(row)
            assert (normal(pack(tests)) == normal(J)) == (not fails)
    print(count, 'typed rows and 8 packed equations')


if __name__ == '__main__':
    prefixes()
    relation()
    typed()
