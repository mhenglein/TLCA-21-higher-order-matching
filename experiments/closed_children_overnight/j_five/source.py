"""Typed checks of source.md on small arguments, Python 3.9+."""
from itertools import permutations, product

from joint import C, Y, higher, observer
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, check_row, left, read, right


def codes(n):
    return [w for i in range(n+1) for w in permutations(range(n), i)]


def reduced(w):
    return tuple(dict.fromkeys(w))


def word(w, vals, z):
    for j in reversed(w):
        z = vals[j](z)
    return z


def value(w, vals, end):
    for i in w:
        if vals[i] != 'I':
            return vals[i]
    return end


def extract(n, make):
    # Keep b,p and the gap names free under the lambdas, levels 0,1,2+i.
    head, args = normal(lam([o, o]+[S]*n, make))[1]
    w = []
    while head >= 2:
        assert head < n+2 and len(args) == 1
        w.append(head-2)
        head, args = args[0]
    assert not args
    return tuple(w), 'ZH'[head]


def consistent(readings):
    seen = {}
    for w, _ in readings:
        for j, i in enumerate(w):
            if seen.setdefault(i, w[:j+1]) != w[:j+1]:
                return False
    return True


def unary(make):
    body = normal(lam([o, o, o], make))[1]
    assert not body[1]
    return 'ZHI'[body[0]]


def parameters(cross, label, b, g, p):
    if cross:
        return higher(dict(q='D', t='A', s='L')[label], b, p), observer(label, b, g, p)
    y = lam([C], lambda c: c(*dict(q=(I,I), t=(K(p),K(b)), s=(K(b),K(p)))[label]))
    e = lam([arrow(P, o, o)], lambda a:
            g(lam([o], lambda x: a(left, x))) if label == 'q'
            else a(left if label == 't' else right, b))
    return y, e


def source(cross, e, u, v):
    if cross:
        return e(u, v)
    return e(lam([P, o], lambda f, z: f(u(z), v(z))))


def test(cross):
    # Two independent normalizers for the complete equations. Inspect
    # the open normal forms of the marked applications and probes as well.
    es = C if cross else arrow(arrow(P, o, o), o)
    original = lam([Y, es], lambda y, e: y(lam([S,S], lambda u,v: source(cross,e,u,v))))

    def probe(y, w, z):
        return y(lam([S,S], lambda u,v: word(w, (u,v), z)))

    def make(y,e):
        def pr(w):
            return lam([o], lambda z: probe(y,w,z))
        return pr(())(source(cross,e,pr((0,)),pr((1,))))

    edit = lam([Y, es], make)
    count = 0
    for term in (original, edit):
        assert order(term.ty) == 5 and order(J.ty) == 4
        rows = []
        for label in 'qts':
            row = read(lambda b,g,p: term(*parameters(cross,label,b,g,p)), label != 'q')
            check_row(row, not (cross and term is edit and label == 's'))
            rows.append(row)
            count += 1
        assert (normal(pack(rows)) == normal(J)) == (not cross or term is original)
    readings = []
    for label in 'ts':
        w, end = extract(2, lambda b,p,*a:
                         source(cross,parameters(cross,label,b,None,p)[1],*a))
        readings.append((reduced(w),end))
    assert consistent(readings) != cross
    assert readings == ([((0,1),'Z'), ((1,0),'H')] if cross
                        else [((0,),'Z'), ((1,),'Z')])
    table = {}
    for rho in codes(2):
        def check(label):
            # q uses y only, which is already dark.
            return unary(lambda b,p,z: probe(
                parameters(cross,label,b,K_for_g(b),b if label=='q' else p)[0],rho,z))
        d,t,s = map(check,'qts')
        assert d == 'I'
        table[rho] = t+s
        for (w,end), res in zip(readings, (t,s)):
            if w[:len(rho)] == rho:
                assert res in 'IH'
            if rho[:len(w)] == w and end == 'Z':
                assert res == 'H'
    if cross:
        assert table[0,1] == 'HZ' and table[1,0] == 'ZI'
        # Overapproximate all I-at-d operations by the two proven
        # restrictions of joint.md. Test even an arbitrary outer operation.
        allowed = [a+b for a,b in product('ZIH', repeat=2)
                   if b != 'H' and not (a == 'H' and b == 'I')]
        assert set(table.values()) <= set(allowed)
        assert not any(all(value((0,)+tuple(i+1 for i in w),
                                 [a[j] for a in vs],end) == 'H'
                           for j,(w,end) in enumerate(readings))
                       for vs in product(allowed, repeat=3))
    else:
        assert table[0,] == 'HZ' and table[1,] == 'ZH'
    print('crossed' if cross else 'consistent', readings, table)
    return count


def K_for_g(b):
    return lam([S], lambda _: b)


def repeated():
    # One callback of type S -> S -> o -> o. Its parameter z
    # leads to two nested invocations and can be discarded at either.
    # The input takes left/right by a query fixed before normalization.
    checks = copied = 0
    all_readings = []
    for selector, bits in product((left, right), product('IZH', repeat=4)):
        def body(b,p,*gaps):
            a, u, v, j, k = gaps
            cb = lam([S,S,o], lambda f,h,z: a(selector(f(u(h(v(z)))), h(j(f(k(z)))))))
            vals = [dict(I=I, Z=K(b), H=K(p))[x] for x in bits]
            return cb(vals[0],vals[1],cb(vals[2],vals[3],p))

        w,end = extract(5,body)
        rw = reduced(w)
        all_readings.append((rw,end))
        copied += (w != rw)
        for attempt in product('ZIH', repeat=5):
            assert value(w, attempt, end) == value(rw, attempt, end)
            checks += 1
        for a in 'ZIH':
            def supplied(b,p):
                return body(b,p,*([dict(I=I, Z=K(b), H=K(p))[a]]*5))
            ans = extract(0, supplied)
            assert ans == ((),value(rw,[a]*5,end))
    assert consistent(all_readings) and copied > 0
    print(len(all_readings), 'readings,', copied, 'with copies,',
          checks, 'word evaluations')


def promises():
    # Treat each positive unary choice independently. Check the
    # construction on every consistent pair of reduced three-gap words,
    # including agreement only up to the shorter, and both endpoints.
    pairs = cases = 0
    for u, v in product(codes(3), repeat=2):
        if not consistent([(u,None),(v,None)]):
            continue
        pairs += 1
        for w, end in product((u,v), 'ZH'):
            prefixes = {i: x[:j+1] for x in (u,v) for j,i in enumerate(x)}
            row = ((),)+tuple(prefixes[i] for i in w)
            assert row == tuple(w[:j] for j in range(len(w)+1))
            for ls in product('IH', repeat=len(row)):
                if end == 'Z' and ls[-1] != 'H':
                    continue
                assert value(tuple(range(len(row))),ls,end) == 'H'
                cases += 1
    print(pairs, 'consistent word pairs,', cases, 'promise cases')


if __name__ == '__main__':
    print(test(False)+test(True), 'typed rows, 4 J products')
    repeated()
    promises()
