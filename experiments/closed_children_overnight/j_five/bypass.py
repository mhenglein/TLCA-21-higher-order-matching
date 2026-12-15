"""A hidden reader evades a proposed one-marker test for J. No search.

Run python3 -B experiments/closed_children_overnight/j_five/bypass.py.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import G, I, K, P, S, Term, arrow, choose, fst, lam, normal, o, order, snd

C = arrow(P, S, S, S, o)
A = arrow(C, o)
X = arrow(A, A, C, o)
GOAL = lam([o, G], lambda b, g: g(I))


def term(hide):
    def outer(a, b, r):
        def first(p, *f):
            def second(q, *h):
                words = [lam([o], lambda x: u(v(x))) for u, v in zip(f, h)]
                flag = lam([o, o], lambda x, y: p(q(x, y), r(snd, *f) if hide else y))
                return r(flag, *words)
            return b(lam([P] + [S]*3, second))
        return a(lam([P] + [S]*3, first))
    return lam([A, A, C], outer)


def tests(t):
    def rows(b, g):
        z = K(b)
        dead = K(z)
        slots = [P] + [S]*3

        def with_all(f, rd):
            alloc = lam([C], f)
            return t(alloc, alloc, lam(slots, rd))

        yield 'shape', g(lam([o], lambda x: with_all(
            lambda k: k(dead, z, z, z), lambda p, *w: x)))
        yield 'scrub', with_all(lambda k: k(dead, I, I, I),
                                lambda p, a, v, u: g(lam([o], lambda x: a(v(u(x))))))
        yield 'default', with_all(lambda k: k(fst, z, z, z),
                                  lambda p, *w: g(lam([o], lambda x: p(x, b))))
        for i in range(3):
            yield f'word{i}', g(lam([o], lambda x: with_all(
                lambda k: k(dead, *choose(i, I, z)), lambda p, *w: w[i](x))))
            for j in range(3):
                if j == i:
                    continue

                def alloc(k, off=dead, on=dead):
                    fields = list(choose(j, I, z))
                    fields[i] = lam([o], lambda x: k(on, *choose(j, K(x), z)))
                    return k(off, *fields)

                yield f'ring{i}{j}', g(lam([o], lambda x: with_all(
                    alloc, lambda p, *w: w[j](w[i](x)))))
                yield f'cover{i}{j}', with_all(
                    lambda k: alloc(k, fst, snd), lambda p, *w: p(g(w[i]), w[j](b)))

        # Alpha starts a scan of V on a successful seed. Beta rejects there.
        def data(x):
            alpha = lam([C], lambda k: k(fst, lam([o], lambda u: k(snd, z, I, z)), I, z))
            beta = lam([C], lambda k: k(fst, I, z, z))
            return t(alpha, beta, lam(slots, lambda p, a, v, u: p(a(x), v(x))))
        yield 'data', g(lam([o], data))

    b, g = Term(o, 'var'), Term(G, 'var')
    for name, body in rows(b, g):
        yield name, Term(arrow(o, G, o), 'lam', b, Term(arrow(G, o), 'lam', g, body))


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert order(X) == 5
    for hide in (False, True):
        t = term(hide)
        assert t.ty == X
        checks = {k: normal(v) == normal(GOAL) for k, v in tests(t)}
        assert len(checks) == 19 and checks.pop('data') == hide and all(checks.values())
        print('hidden' if hide else 'honest', '18 guards pass, data', 'passes' if hide else 'fails')


if __name__ == '__main__':
    main()
