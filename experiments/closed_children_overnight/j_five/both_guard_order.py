"""An ordered chain of shifts with no serial answer (OC). Python 3.9+."""
from itertools import product

from both_chains import cases, request
from both_input_probes import expected, hit, two
from both_projection import HIT, PROJ
from both_serial import all_probes, observe
from bounded_returns import P, arrow, b, g, lam, o, order, p, validate
from lists_prepare import lower
from uniform import const


def pack(a, z):
    def body(c):
        return c(const(a(lam([P, P], lambda x, y: c(PROJ[0], x, y)))),
                 const(z(lam([P, P], lambda x, y: c(x, PROJ[0], y)))), const(b))
    result = lam([arrow(P, P, P, o)], body)
    validate(result, {b, g})
    assert order(result.ty) == 4
    return result


def joint(a, v):
    return a(lam([P, P], lambda x, y: v(lam([P, P], lambda z, w:
        z(x(w(b, b), b), y(b, w(b, b)))))))


def decoded(u):
    def name(i):
        def read(c):
            def expose(x, y, z):
                return x(c(y, z), b) if not i else y(c(x, z), b)
            return u(lam([P, P, P], expose))
        return lam([arrow(P, P, o)], read)
    return joint(name(0), name(1))


def supplied():
    left = PROJ[0]
    dead = const(b)
    ty = arrow(P, P, o)
    first = lam([ty], lambda c: c(left, dead))
    second = lam([ty], lambda c: c(const(c(left, dead)), PROJ[1]))
    third = lam([ty], lambda c: c(const(c(left, const(HIT))), PROJ[1]))
    return [(first, request('!l', '-')), (second, request('!r', '-')),
            (third, request('lr-', '-'))]


def partial(t, leaves):
    def callback(*f):
        def at(v):
            if v in t:
                return f[t[v]](at(v+'0'), at(v+'1'))
            return leaves(f)
        return at('')
    return lam([P, P], callback)


def guarded(t, xi):
    def leaves(f):
        def body(v):
            for slot, i in zip(f, xi):
                if i is not None:
                    v = slot(b, v) if i else slot(v, b)
            return v
        return g(lam([o], body))
    return partial(t, leaves)


def projections(t, xi):
    return partial(t, lambda _: HIT)(*quiet(xi))


def quiet(xi):
    return [const(b) if i is None else PROJ[i] for i in xi]


def table(value, tests, level):
    return sum(hit(value(c), level) << i for i, c in enumerate(tests))


def ordered():
    inside = two(1)
    before = two(0)
    # The full set of possible erasures. Removing an ! suffix puts
    # a miss in place of that guard, leaving flags and saves intact.
    def erase(w):
        return w.split('!')[0]+'-' if '!' in w else w

    pairs = list(cases())
    dark = sorted({tuple(map(erase, row)) for row in pairs})
    assert set(dark) <= set(pairs)
    tests = [request(*a) for a in dark]
    for e in tests:
        validate(e, {b})
    # Recheck the shortcut at all before classes with normalized
    # open arguments rather than assuming it for nested flags.
    lookup = {name: u for name, u in zip(dark, tests)}
    for row in pairs:
        u = lookup[tuple(map(erase, row))]
        assert expected(lower(request(*row)), 0) == expected(u, 0)
    print('erasures of', len(pairs), 'before rows, distinct syntax keys', len(tests))
    shapes = list(all_probes([0, 1]))
    xis = list(product((None, 0, 1), repeat=2))
    args = list(product((const(b), const(p), *PROJ), repeat=2))

    def fingerprint(c):
        return tuple(hit(c(*a), 1) for a in args)
    shifts = [fingerprint(partial(t, lambda _: b)) for t in shapes]
    assert len(set(shifts)) == 9
    shape = [shifts.index(fingerprint(z)) for z in before]
    same = [sum(1 << j for j, k in enumerate(shape) if k == i)
            for i in range(len(shapes))]
    bigger = [sum(1 << j for j, k in enumerate(shape) if t.items() <= shapes[k].items())
              for t in shapes]
    good = {a: sum(hit(z(*quiet(a)), 0) << j for j, z in enumerate(before))
            for a in xis}
    guards = {(i, a): guarded(t, a) for i, t in enumerate(shapes) for a in xis}
    pin = [partial(t, lambda _: p) for t in shapes]
    current = {}
    evidence = 0
    for e in tests:
        before_set = table(e, before, 0)
        inside_set = table(e, inside, 1)
        key = before_set, inside_set
        assert key not in current
        tuples = {}
        for i, t in enumerate(shapes):
            passed = hit(e(pin[i]), 1)
            assert passed == hit(e(guards[i, (None, None)]), 0)
            if not passed:
                assert not before_set & same[i]
                continue
            def entry(j):
                found = [d for d in (0, 1) if hit(e(guards[i, (None, d) if j else (d, None)]), 0)]
                assert len(found) <= 1
                return found[0] if found else None
            a = (entry(0), entry(1))
            assert hit(projections(t, a), 0) and hit(e(guards[i, a]), 0)
            assert before_set & same[i] == good[a] & same[i]
            assert not (good[a] & bigger[i] & ~before_set)
            tuples[i] = a
            evidence += 1
        current[key] = tuples
    assert (len(current), evidence) == (2469, 20733)
    print('dark tables, passing combinations', len(current), evidence)
    comparable = count = 0
    reaches = {(i, a) for i, t in enumerate(shapes) for a in xis if hit(projections(t, a), 0)}
    for ((x, u), here), ((y, v), there) in product(current.items(), repeat=2):
        if (x & ~y) or (u & ~v):
            continue
        comparable += 1
        for i, a in here.items():
            for j, z in enumerate(shapes):
                if shapes[i].items() <= z.items() and (j, a) in reaches:
                    assert j in there
                    assert all(r is None or r == s for r, s in zip(a, there[j]))
                    count += 1
    assert (comparable, count) == (55109, 479797)
    print('comparable dark pairs, forced extensions', comparable, count)


def chain():
    pairs = supplied()
    packed = [pack(*pair) for pair in pairs]
    for (a, v), u in zip(pairs, packed):
        validate(a, {b, g})
        validate(v, {b, g})
        assert hit(joint(a, v), 0)
        assert hit(decoded(u), 0)
    y = lam([packed[0].ty], decoded)
    validate(y, {b})
    assert order(y.ty) == 5
    print('three positive pairs and their three packed answers')
    for j in range(2):
        tables = [{k for k, arg in enumerate(two(1)) if hit(p[j](arg), 1)} for p in pairs]
        assert tables[0] <= tables[1] <= tables[2]
        assert [x != z for x, z in zip(tables, tables[1:])] == [j == 0, j == 1]
    direct = lam([P, P], lambda x, y: g(lam([o], lambda v: x(v, b))))
    assert [hit(lower(a)(direct), 0) for a, _ in pairs] == [True, False, False]
    print('ordered inside at both names (74 tests each), before comparison fails')
    arms = two(1)
    n = strict0 = strict1 = 0

    def inspect(arg):
        ans = [hit(u(arg), 1) for u in packed]
        assert ans == sorted(ans)
        return ans[0] != ans[1], ans[1] != ans[2]

    for j, a, z in product(range(3), arms, arms):
        def probe(*f):
            other = f[:j]+f[j+1:]
            return f[j](a(*other), z(*other))
        d0, d1 = inspect(lam([P, P, P], probe))
        strict0 += d0
        strict1 += d1
        n += 1
    for t in (b, p):
        assert inspect(lam([P, P, P], lambda *_: t)) == (False, False)
        n += 1
    assert (n, strict0, strict1) == (16430, 444, 740)
    print('packed tests and strict witnesses', n, strict0, strict1)
    n = passed = 0
    for tree in all_probes([0, 1, 2]):
        replies = [observe(3, u, tree, flat=False) for u in packed]
        if 'b' not in replies:
            assert len(set(replies)) == 1 and 'a' not in replies, (tree, replies)
            passed += 1
        n += 1
    assert (n, passed) == (244, 37)
    print('all probes, unanimous passing, losing', n, passed, n-passed)


if __name__ == '__main__':
    chain()
    ordered()
