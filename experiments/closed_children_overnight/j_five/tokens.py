"""One-source menu checks and the independent returns example in tokens.md."""
from rows import (ALL, N, PAIRS, I, S, G, K, left, right, lam, o, at, arrow, order,
                  tables, subset, configs, read, callback, check_row, normal, ROW)

QUIET = [at(f, v) for f, v in PAIRS if 1 not in (f, v)]
ONE = sum(at(f, v) for f, v in PAIRS if (f, v).count(1) == 1)


def erased(u):
    # Re-evaluate an inside representative with its original pin erased.
    hits = 0
    for f, v in PAIRS:
        def body(b, g, p):
            ff = [K(K(b)), K(K(p)), left, right][f]
            vv = [K(b), K(p), I][v]
            return u(b, g, b, ff, vv)
        row = read(body, 1)
        hit = normal(row) == normal(ROW)
        check_row(row, hit)
        if hit:
            hits |= at(f, v)
    return hits


def inside_calls():
    # The first two have no source themselves. The last two may supply p.
    yield 'relay', (lambda c, b, p: c(left, lam([o], lambda z: c(right, K(z))))), True
    yield 'constant', (lambda c, b, p: c(left, K(c(right, I)))), True
    yield 'single', (lambda c, b, p: c(right, K(p))), False
    yield 'nested', (lambda c, b, p: c(K(K(c(left, K(p)))), I)), False


def menu(data, hits, dark, masks, level):
    fails = [t for t in data if t not in hits]
    for t in hits:
        # Supply a fresh local pin in exactly one slot, on the erased callback.
        fresh = (masks[t] & ONE) << ((1-level)*N)
        old = [a for a in QUIET if a & t]
        if not dark:
            old.append(0)
        assert any(all(not subset(fresh | a, m) for m in fails) for a in old)


def small():
    inside, before = tables()
    erase = {t: erased(u) for t, u in inside.items()}
    assert all(subset(erase[t], t) for t in inside)
    # Include every actual (ordinary/erased) pair at C. After erasing g
    # an inside body is built from b, p, f and v. Erasure sends p to b.
    pairs = {(0, 0), (ALL, 0)}
    f_hit, f_l, f_r = [sum(at(i, j) for j in range(3)) for i in (1, 2, 3)]
    v_hit, v_i = [sum(at(i, j) for i in range(4)) for j in (1, 2)]
    while True:
        old = list(pairs)
        for x in old:
            pairs.add(tuple(v_hit | (a & v_i) for a in x))
            for y in old:
                pairs.add(tuple(f_hit | (a & f_l) | (b & f_r) for a, b in zip(x, y)))
        if len(pairs) == len(old):
            break
    assert {t for t, d in pairs} == set(inside)
    assert all((t, d) in pairs for t, d in erase.items())
    assert len(pairs) == len(inside)
    for t, d in pairs:
        for f, v in PAIRS:
            if (f, v).count(1) == 1:
                arg = at(f, v)
                off = at(0 if f == 1 else f, 0 if v == 1 else v)
                assert bool(d & arg) == (bool(t & arg) and not t & off)
    for name, y, dark in inside_calls():
        hits = set()
        for t, u in inside.items():
            row = read(lambda b, g, p: y(callback(u, b, g, p), b, p), 1)
            hit = normal(row) == normal(ROW)
            check_row(row, hit)
            if hit:
                hits.add(t)
        for t, d in pairs:
            if t in hits:
                menu([t] + [s for s in inside if s not in hits], {t}, dark, {t: d}, 1)
        print('inside', name, len(hits), 'hits')
    for name, _, value in configs():
        hits = {t for t in before if value(t)}
        menu(before, hits, name in ('relay', 'constant'), {t: t >> N for t in before}, 0)
    return len(pairs)


def returns(k):
    c = arrow(*([S]*k), o)
    y = arrow(c, o)
    assert [order(t) for t in (c, y, arrow(y, o, o))] == [3, 4, 5]

    def body(b, g, omit):
        def checks(d):
            def ask(p):
                acc = p
                for i in reversed(range(k)):
                    args = [I] * k
                    args[i] = K(acc)
                    acc = d(*args)
                return acc
            return g(lam([o], ask))

        def chain_with_base(functions, z):
            acc = z
            for j in reversed(range(k)):
                if j != omit:
                    acc = functions[j](acc)
            return acc
        w = lam([y, o], lambda a, z: a(lam([S]*k, lambda *fs: chain_with_base(fs, z))))
        return w(lam([c], checks), b)

    for omit in [None, *range(k)]:
        check_row(lam([o, G], lambda b, g: body(b, g, omit)), omit is None)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    pairs = small()
    for k in (1, 2, 3, 5, 8):
        returns(k)
    print('PASS:', pairs, 'inside/erased pairs, 8 globals, 24 return examples')


if __name__ == '__main__':
    main()
