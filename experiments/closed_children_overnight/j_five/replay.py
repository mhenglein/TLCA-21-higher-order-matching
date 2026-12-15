"""Ground state counterexample and controls for the J target.

The guards specialize the state, channel and structural queries in
Takeshi Tsukada v1, Sections 2 and 3. Here the HM roots are constant
markers, the guards use J, and the two constraints are C1 and C2.
Run with python3 -B. No imports beyond the standard library and check.py.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import G, I, K, S, Term, arrow, choose, lam, normal, o, order

D = arrow(o, o, o, o)
C = arrow(D, S, S, S, S, o)
A = arrow(D, C, o)
X = arrow(D, A, A, C, o)
P = [lam([o]*3, lambda *v: v[i]) for i in range(3)]
FOUR = [D] + [S]*4
J = lam([G], lambda g: g(I))
ROW = lam([o, G], lambda b, g: g(I))


def chain(n, p, replay, visit=None, all_a=False):
    """Physical labels a^p b^(n-p). Sites start at 1. Branch on the first 1."""
    assert 2 <= p < n and not (all_a and replay)
    if visit is None:
        visit = tuple(range(1, n + 1))
    assert sorted(visit) == list(range(1, n + 1))

    def body(d, a, b, r):
        def step(states, fields, alt=None, copied=False):
            j = len(fields) + 1
            if j == p + 1 and replay and not copied:
                # The new suffix is ordinary syntax. It reuses the prefix variables.
                alt = step(states, fields, copied=True)
            if j <= n:
                alloc = a if all_a or j <= p or (copied and j == p + 1) else b
                cb = lam(FOUR, lambda u, *f: step(states + [u], fields + [f], alt, copied))
                return alloc(states[-1], cb)

            def combine(i, x):
                path = visit if i in (1, 2) else range(1, n + 1)
                for pos in reversed(path):
                    x = fields[pos-1][i](x)
                return x

            def select(*v):
                ordinary = states[-1](*v)
                yes = states[p](ordinary, alt, ordinary)
                for u in reversed(states[1:p]):
                    yes = u(yes, ordinary, ordinary)
                return yes

            k = states[-1] if alt is None else lam([o]*3, select)
            return r(k, *(lam([o], lambda x: combine(i, x)) for i in range(4)))
        return step([d], [])
    return lam([D, A, A, C], body)


def switch(k, i):
    return lam([o]*3, lambda *v: k(*([v[i]]*3)))


def rows(t):
    b, g = Term(o, 'var'), Term(G, 'var')
    z, dead = K(b), K(K(K(b)))

    def all_rows():
        def call(d, f, read):
            a = lam([D, C], f)
            return t(d, a, a, lam(FOUR, read))

        def leaf(d, f, read):
            return g(lam([o], lambda y: call(d, f, lambda k, *w: read(y, k, w))))

        def direct(k, cb):
            return cb(k, z, z, z, z)

        yield 'shape', leaf(dead, lambda k, cb: cb(dead, z, z, z, z), lambda y, k, w: y)
        yield 'scrub', call(dead, lambda k, cb: cb(dead, I, I, I, I),
                            lambda k, a, v, u, r: g(lam([o], lambda y: a(v(u(r(y)))))))

        for i in range(4):
            j = (i+1) % 4
            yield f'word{i}', leaf(dead, lambda k, cb: cb(dead, *choose(i, I, z, 4)),
                                   lambda y, k, w: w[i](y))

            def ring(k, cb):
                fields = list(choose(j, I, z, 4))
                fields[i] = lam([o], lambda u: cb(dead, *choose(j, K(u), z, 4)))
                return cb(dead, *fields)

            yield f'ring{i}', leaf(dead, ring, lambda y, k, w: w[j](w[i](y)))

        yield 'mark', call(K(K(K(g(I)))), direct, lambda k, *w: k(b, b, b))
        for i in range(3):
            yield f'return{i}', call(P[i], direct, lambda k, *w:
                                     g(lam([o], lambda u: k(*choose(i, u, b)))))
            yield f'wrap{i}', call(P[i], lambda k, cb: cb(
                k, lam([o], lambda u: k(*choose(i, u, b))), z, z, z),
                lambda k, a, *w: g(a))
            yield f'all{i}', call(P[i], direct,
                                  lambda k, *w: g(lam([o], lambda u: k(u, u, u))))
            for j in range(3):
                if j == i:
                    continue

                def cover(k, cb):
                    activate = lam([o], lambda u: cb(switch(k, j), z, K(u), z, z))
                    return cb(k, activate, I, z, z)

                def read(k, a, v, u, r):
                    flags = list(choose(i, g(a), b))
                    flags[j] = v(b)
                    return k(*flags)

                yield f'cover{i}{j}', call(P[i], cover, read)

        yield 'nonempty', g(lam([o], lambda y: call(
            P[0], lambda k, cb: cb(k, K(y), I, I, I), lambda k, a, *w: a(b))))
        for j in (0, 3):
            def sort(k, cb):
                f = list(choose(j, lam([o], lambda u: k(u, b, u)), I, 4))
                f[1] = lam([o], lambda u: cb(switch(k, 1), *choose(j, K(u), I, 4)))
                return cb(k, *f)

            yield f'sort{j}', leaf(P[0], sort, lambda y, k, w: k(w[1](y), w[j](b), b))

        for i, j in ((1, 2), (2, 1)):
            def sync(k, cb):
                def enter(u):
                    fs = list(choose(i, K(u), I, 4))
                    fs[j] = z
                    return cb(switch(k, 1), *fs)
                fs = [lam([o], enter), I, I, I]
                fs[i] = lam([o], lambda u: k(
                    u, cb(switch(k, 2), *choose(j, K(u), I, 4)), u))
                return cb(k, *fs)

            yield f'sync{i}', leaf(P[0], sync, lambda y, k, w: k(w[0](y), w[i](b), w[j](b)))

        def first(y):
            def label(u):
                return lam([D, C], lambda k, cb: cb(k, I, K(u), I, I))
            return t(P[0], label(y), label(b), lam(FOUR, lambda k, a, v, u, r: v(b)))

        yield 'first', g(lam([o], first))

        for end in (0, 1):
            def label(accept):
                def action(k, cb):
                    hit = cb(switch(k, 2), I, I, I, I) if accept else b
                    scan = lam([o], lambda u: k(u, hit, u))
                    go = lam([o], lambda u: cb(switch(k, 1), I, I, I, K(u)))
                    return cb(k, scan, go if accept else I, I, I)
                return lam([D, C], action)

            def successor(y):
                def reader(k, a, v, u, r):
                    return k(v(y), a(r(b) if end else b), r(b))
                return t(P[0], label(True), label(False), lam(FOUR, reader))

            yield f'next{end}', g(lam([o], successor))

        # A legal test that protects only the second position.
        def place(k, cb):
            def send(i):
                return cb(P[i], z, z, z, z)
            return k(send(1), send(1), send(0))

        yield 'protect', call(P[2], place, lambda k, *w: g(lam([o], lambda u: k(u, u, u))))

        # A mixed dead/projection assignment outside the projection hypothesis.
        def mixture(y):
            def alloc(k, cb):
                reset = lam([o], lambda u: cb(dead, K(y), z, z, z))
                return cb(P[0], reset, z, z, z)
            return call(P[0], alloc, lambda k, a, *w: k(a(b), b, b))

        yield 'mixture', g(lam([o], mixture))

    return {name: Term(arrow(o, G, o), 'lam', b, Term(G, 'lam', g, u))
            for name, u in all_rows()}


def pack(tests):
    """The J product and temporary ground-variable elimination of C211."""
    def go(g, i):
        if i == len(tests):
            return g(I)
        bad = g(K(g(I)))
        return tests[i](bad, lam([S], lambda f: go(
            lam([S], lambda h: g(lam([o], lambda x: f(h(x))))), i+1)))
    return lam([G], lambda g: go(g, 0))


def accepts(t):
    """Independent direct semantics on three ground values. Only for a single row."""
    fuel = 200_000

    def value(node, env):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise RuntimeError('model evaluation budget exceeded')
        if node.head == 'var':
            return env[node]()
        if node.head == 'lam':
            v, body = node.args
            return lambda a: value(body, {**env, v: a})
        if node.head == 'app':
            f, x = node.args
            return value(f, env)(lambda: value(x, env))
        raise ValueError(node.head)
    return value(t, {})(lambda: 0)(lambda: lambda f: int(f()(lambda: 2) == 2)) == 1


def failed(ts):
    assert len(ts) == 36
    bad = {name for name, t in ts.items() if normal(t) != normal(ROW)}
    assert bad == {name for name, t in ts.items() if not accepts(t)}
    return bad


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert [order(t) for t in (D, C, A, X, J.ty)] == [2, 3, 4, 5, 4]
    cases = [(3, 2, None), (4, 2, None), (4, 3, None), (4, 3, (2, 4, 1, 3))]
    for n, p, visit in cases:
        for change in (False, True):
            candidate = chain(n, p, change, visit)
            assert candidate.ty == X
            ts = rows(candidate)
            failures = failed(ts)
            expected = {'mixture'} if change else {'next0', 'next1'}
            if change and p == 2:
                expected.add('protect')
            print(n, p, visit, 'changed' if change else 'honest', sorted(failures))
            assert failures == expected
            core = [u for k, u in ts.items() if k not in ('next1', 'mixture', 'protect')]
            assert len(core) == 33
            assert (normal(pack(core)) == normal(J)) == change
    # All a's really satisfy First(a) and Next(a,a,1). The last a excludes e=0.
    positive = rows(chain(3, 2, False, all_a=True))
    assert failed(positive) == {'next0'}
    assert normal(pack([u for k, u in positive.items() if k != 'next0'])) == normal(J)
    print('PASS: 9 candidates, 324 rows in two evaluators, 9 packs at J in long forms')


if __name__ == '__main__':
    main()
