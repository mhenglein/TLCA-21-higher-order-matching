"""Small tests for spine.md. Python 3.9+, standard library."""
from collections import Counter
from random import Random
from rows import C, Y, P, at, callback, check_row, left, right, read, tables
from replay import I, J, K, S, arrow, lam, normal, o, order, pack


def yb(c, b, p, variant):
    if variant == 0:
        return c(left, lam([o], lambda z: c(right, K(z))))
    return c(left, lam([o], lambda z: c(K(K(p if variant == 1 else b)), K(z))))


def free(c, b, h, arm):
    if arm == 'L':
        return lam([P, S], lambda f, v: f(c(left, v), v(h)))
    return lam([P, S], lambda f, v: f(v(h), c(right, K(b))))


def menu():
    # Full denotable tables at order three for both tests.
    inside, before = tables()
    count, kinds = 0, Counter()
    for table, syntax in before.items():
        def trial(name):
            def body(b, g, p):
                c = callback(syntax, b, g, p)
                k = c if name is None else free(c, b, b, name)
                return yb(k, b, p, 0)
            r = read(body, 0)
            yes = normal(r) == normal(read(lambda b, g, p: g(I), 0))
            check_row(r, yes)
            return yes
        ok = trial(None)
        l, r = trial('L'), trial('R')
        count += 3
        assert l == bool(table & at(2, 2))
        assert r == bool(table & at(3, 0))
        if ok:
            assert l or r
            kinds[l, r] += 1
    print('before callbacks', len(before), 'covered', dict(kinds))
    for table, syntax in inside.items():
        def trial(name, erase):
            def body(b, g, p):
                c = callback(syntax, b, g, p)
                k = c if name is None else free(c, b, b if erase else p, name)
                return yb(k, b, p, 1+int(erase))
            w = read(body, 1)
            yes = normal(w) == normal(read(lambda b, g, p: p, 1))
            check_row(w, yes)
            return yes
        a, l, r = [trial(v, False) for v in (None, 'L', 'R')]
        assert not a or l and r
        assert l == bool(table & at(2, 1)) and r
        for arm, deleted in [('L', at(2, 2)), ('R', at(3, 0))]:
            assert not trial(arm, True) or table & deleted
        count += 5
    print('inside callbacks', len(inside), 'total typed table checks', count)
    # Neither the raw L,I test nor the R,Z test suffices at yb on q.
    for k, target in [(0, True), (1, False)]:
        def example(b, g, p):
            c = lam([P, S], lambda f, v: f(g(v), v(b) if not k else g(I)))
            return yb(c, b, p, 0)
        check_row(read(example, 0), target)


def supply(tag, c, b, p):
    # q, simple, relay both directions, cuts, discharges, and restart twice.
    if tag == 0:
        return c(left, I)
    if tag == 1:
        return c(right, I)
    if tag in (2, 3):
        f, k = (left, right) if tag == 2 else (right, left)
        return c(f, lam([o], lambda z: c(k, K(z))))
    if tag == 4:
        return c(left, K(c(right, I)))
    if tag == 5:
        return c(left, K(p))
    if tag == 6:
        return p
    if tag == 7:
        return c(K(K(b)), K(c(left, I)))
    if tag == 8:
        return c(left, lam([o], lambda z:
                 c(right, lam([o], lambda x: c(left, K(z))))))
    raise ValueError(tag)


def stage(call, mid, n, plan, mode, b, g, t, mark):
    # t is a supply index word or None for the before evaluation.
    # The abstract wrapper at i uses h only on the right of f_i.
    def body(frames):
        i = len(frames)
        if i == n:
            def arg(f, v):
                def path(ops):
                    z = v(b)
                    for slot, kind in reversed(ops):
                        a, u = frames[slot]
                        if kind == 0:
                            z = a(z, b)
                        elif kind == 1:
                            z = u(z)
                        else:
                            z = a(z, v(b))
                    return z
                return f(path(plan[0]), path(plan[1]))
            c = lam([P, S], arg)
            if t is None:
                return g(lam([o], lambda x: c(left, K(c(right, K(x))))))
            return supply(mid, c, b, mark[-1])

        def cont(f, v):
            return body(frames+[(f, v)])

        if mode != 'raw' and i not in mode:
            return cont(left, I)
        c = lam([P, S], cont) if mode == 'raw' else lam(
            [P, S], lambda f, v: cont(lam([o, o], lambda l, r: f(l, mark[i])), v))
        return call(i, c)
    return body([])


def term(t, plan, mode, marks, b, g):
    n = len(marks)-1
    def inst(i, c):
        return supply(0 if t is None else t[i], c, b, marks[i])
    return stage(inst, None if t is None else t[-1],
                 n, plan, mode, b, g, t, marks)


def typed(t, plan, n, mode):
    def body(b, g, p):
        return term(t, plan, mode, [p]*(n+1), b, g)
    return read(body, int(t is not None))


def source(t, plan, n, mode):
    # Tag the actual and auxiliary pins of one frame by the same name.
    types = [o]*(n+2)
    w = normal(lam(types, lambda b, *ps: term(t, plan, mode, ps, b, None)))
    x = w[1][0]-1
    assert -1 <= x <= n
    assert w == normal(lam(types, lambda *args: args[1+x]))
    return x


def cases():
    assert order(Y) == 4 and order(arrow(Y, Y, o)) == 5 and order(J.ty) == 4
    rng = Random(2017)
    stats = Counter()
    for n in (2, 3, 4, 5):
        for _ in range(35):
            def port():
                return [(rng.randrange(n), rng.randrange(3)) for _ in range(n+1)]
            plan = port(), port()
            source_data = {}
            for _trial in range(5):
                t = tuple(rng.randrange(9) for _ in range(n+1))
                old = source(t, plan, n, 'raw')
                new = source(t, plan, n, set(range(n)))
                stats['open'] += 2
                if old >= 0:
                    assert new >= 0
                    stats['moved'] += new != old
                    source_data[t] = new
                    if len(source_data) == 3:
                        break
            kept = set(source_data.values())-{n}
            assert len(kept) <= len(source_data)
            stats['chains'] += 1
            stats['frames'] += n
            stats['kept'] += len(kept)
            stats['proper cuts'] += len(kept) < n
            for t in [None, *source_data]:
                for mode in ('raw', set(range(n)), kept):
                    trial = typed(t, plan, n, mode)
                    check_row(trial, True)
                    stats['checks'] += 1
            if n < 4 and source_data and stats['products'] < 10:
                pair = [typed(t, plan, n, kept) for t in (None, next(iter(source_data)))]
                assert normal(pack(pair)) == normal(J)
                stats['products'] += 1
    assert min(stats[k] for k in ('moved', 'kept', 'proper cuts', 'products')) > 0
    print('source deletion', dict(stats))


def sharp():
    # The supplies make a chosen frame the only pin, before a common stop.
    ntests = products = 0
    for n in (1, 2, 3, 5, 7):
        def trial(t, drop):
            def body(b, g, p):
                z = g(I) if t is None else b
                for i in reversed(range(n)):
                    if i != drop:
                        z = supply(6 if i == t else 0, lam([P, S],
                                   lambda f, v, z=z: z), b, p)
                return z
            return read(body, int(t is not None))
        rows = []
        for t in [None, *range(n)]:
            yes = trial(t, None)
            check_row(yes, True)
            rows.append(yes)
            ntests += 1
            if t is not None:
                check_row(trial(t, t), False)
                ntests += 1
        assert normal(pack(rows)) == normal(J)
        products += 1
    print('required frame controls', ntests, 'products', products)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    menu()
    cases()
    sharp()
