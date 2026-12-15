"""The common receiver at J. Small deterministic term checks, no proof search."""
from itertools import permutations

from replay import G, I, J, K, ROW, S, accepts, arrow, lam, normal, o, order, pack
from permutations import check_long, host, left, P, types, width

C = arrow(S, S, S, o)
B = arrow(P, C, o)


def goal(k):
    return arrow(types(k)[1], B, C, o)


def witness(k, words, skip=None, cut=None, bypass=None, hidden=False, capture=None):
    """Try omitting a selector, moving a slot too late, or nesting an extra receiver."""
    def outer(y, a, r):
        def prefix(i, fs, hs):
            if i < len(words):
                def site(f, *jumps):
                    return prefix(i+1, fs+[f], hs+[jumps[j] for j in words[i]])
                return y(lam([P] + [S]*k, site))

            def combine(x, z):
                if bypass is not None:
                    # With only check j, call an inner receiver with a constant
                    # chosen state. Its j slot returns x on the guard and
                    # passes z on every dynamic row.
                    j = bypass
                    return a(lam([o, o], lambda u, v: x),
                             lam([S]*3, lambda *t: t[j+1](z)))
                for l, f in reversed(list(enumerate(fs))):
                    if l != skip:
                        x = f(x, z)
                return x

            def body(h, v1, v2):
                def scan(x):
                    if hidden:
                        return a(left, lam([S]*3, lambda u, v, w: u(x)))
                    ops = list(hs)
                    ops.insert(len(ops) if cut is None else cut, h)
                    for j in reversed(ops):
                        x = j(x)
                    return x
                def probe(t, j):
                    def run(x):
                        if j != capture:
                            return t(x)
                        const = lam([o, o], lambda u, w: x)
                        return a(const, lam([S]*3, lambda *slots: slots[j+1](t(x))))
                    return lam([o], run)
                return r(lam([o], scan), probe(v1, 0), probe(v2, 1))
            return a(lam([o, o], combine), lam([S]*3, body))
        return prefix(0, [], [])
    return lam([types(k)[1], B, C], outer)


def rows(k, m, words):
    assert m.ty == goal(k)
    cb = types(k)[0]

    def build(b, g, key):
        z = K(b)
        dead = K(z)

        def start(f, t):
            return lam([cb], lambda phi: phi(f, *([t]*k)))

        def give(*ops):
            return lam([P, C], lambda p, phi: phi(*ops))

        def run(y, a, read):
            return m(y, a, lam([S]*3, read))

        if key == 'prefix':
            return run(start(dead, z), give(z, z, z), lambda *ts: g(I))
        if key == 'path':
            return run(start(dead, I), give(I, z, z), lambda h, v, w: g(h))
        if key == 'exists':
            return g(lam([o], lambda u: run(start(dead, I), give(K(u), z, z),
                                              lambda h, v, w: h(b))))

        name, par = key
        if name == 'seek':
            a = lam([P, C], lambda p, phi: phi(lam([o], lambda x: p(b, x)), I, I))
            return g(lam([o], lambda u: run(host(k, par), a, lambda h, v, w: h(u))))

        def slots(t):
            return [t, z] if par == 0 else [z, t]

        if name == 'word':
            return run(start(dead, z), give(z, *slots(I)), lambda h, *vs: g(vs[par]))
        if name == 'guard':
            a = lam([P, C], lambda p, phi: phi(z, *slots(lam([o], lambda x: p(x, b)))))
            return run(start(left, z), a, lambda h, *vs: g(vs[par]))
        if name == 'back':
            a = lam([P, C], lambda p, phi: phi(I, *slots(
                lam([o], lambda x: phi(K(x), z, z)))))
            return g(lam([o], lambda u: run(start(dead, I), a,
                                              lambda h, *vs: h(vs[par](u)))))
        if name == 'ring':
            a = lam([P, C], lambda p, phi: phi(
                lam([o], lambda x: phi(z, *slots(K(x)))), *slots(I)))
            return g(lam([o], lambda u: run(start(dead, I), a,
                                              lambda h, *vs: vs[par](h(u)))))
        raise ValueError(key)

    for key in ['prefix', 'path', 'exists'] + [
            (tag, j) for tag in ['word', 'ring', 'guard', 'back'] for j in range(2)] + [
            ('seek', w) for w in words]:
        yield key, lam([o, G], lambda b, g: build(b, g, key))


def iterative(t, limit=200_000):
    """Lazy three-value semantics in continuation passing style, without recursion."""
    stop = object()

    def eval_step(node, env, ret):
        if node.head == 'var':
            return env[node], (ret,)
        if node.head == 'lam':
            v, body = node.args

            def fn(arg, cont):
                return eval_step, (body, {**env, v: arg}, cont)
            return ret, (fn,)
        assert node.head == 'app'
        f, x = node.args

        def use(fn):
            return fn, (lambda done: (eval_step, (x, env, done)), ret)
        return eval_step, (f, env, use)

    def val(a):
        return lambda done: (done, (a,))

    def inspect(f, done):
        return f, (lambda fn: (fn, (val(2), lambda u: (done, (int(u == 2),)))),)

    def with_b(fn):
        return fn, (val(0), lambda t: (t, (val(inspect), stop)))

    step, args = eval_step, (t, {}, with_b)
    for _ in range(limit):
        if step is stop:
            return args == (1,)
        step, args = step(*args)
    raise RuntimeError("continuation model budget exceeded")


def check(k, words, candidate, bad, prod=False):
    check_long(candidate)
    tests = list(rows(k, candidate, words))
    assert len(tests) == len(words)+11
    failed = set()
    for key, t in tests:
        outcome = normal(t) == normal(ROW)
        assert outcome == iterative(t)
        if k <= 2:
            assert outcome == accepts(t)
        if not outcome:
            failed.add(key)
    assert failed == bad, (k, failed, bad)
    if prod:
        combined = pack([t for _, t in tests])
        if k < 4:
            assert (normal(combined) == normal(J)) == (not bad)
        packed_row = lam([o, G], lambda b, g: combined(g))
        assert iterative(packed_row, 3_000_000) == (not bad)
    return len(tests)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    count = cases = prods = 0
    for k in range(1, 5):
        assert [order(t) for t in (types(k)[1], B, C, goal(k))] == [4, 4, 3, 5]
        words = list(permutations(range(k)))
        n = len(words)
        m = witness(k, words)
        assert width(m) == (set(), max((k+1)*n + 2, k*n + 4))
        count += check(k, words, m, set(), True)
        print(k, n, 'sites, width', width(m)[1], 'packed J passed')
        cases += 1
        prods += 1
        if k <= 3:
            for i, w in enumerate(words):
                for kw in [dict(skip=i), dict(cut=(i+1)*k-1)]:
                    fail = [w] if 'skip' in kw else words[i:]
                    count += check(k, words, witness(k, words, **kw),
                                   {('seek', u) for u in fail}, i == 0)
                    cases += 1
                    prods += i == 0
        if k <= 2:
            for j in [0, 1]:
                count += check(k, words, witness(k, [], bypass=j), {('guard', 1-j)}, True)
                alt = witness(k, [], bypass=j, capture=1-j)
                count += check(k, words, alt, {('back', 1-j)}, True)
                cases += 2
                prods += 2
            count += check(k, words, witness(k, [], hidden=True),
                           {('ring', 0), ('ring', 1), ('back', 0), ('back', 1)} | {('seek', u) for u in words}, True)
            cases += 1
            prods += 1
    print('PASS:', cases, 'terms,', count, 'rows in two evaluators,', prods, 'products')


if __name__ == '__main__':
    main()
