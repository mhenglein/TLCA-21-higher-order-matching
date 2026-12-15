"""One-hop menu and sharp occurrence checks from occurrences.md."""
from rows import subset, read, check_row, G, K, I, S, ROW, lam, arrow, o, normal, order

B = arrow(S, o)
A = arrow(B, B, o)


def iterate(v, n, base):
    for _ in range(n):
        base = v(base)
    return base


def candidates(level):
    # B = S -> o has one unary parameter. Up to the table, a nonempty
    # prefix of this parameter is equivalent to a single use.
    for n in (0, 1):
        for root in ('b', 'pin') if level else ('b', 'green', 'check', 'failed'):
            def make(b, g, p, n=n, root=root):
                def body(v):
                    if root == 'b':
                        base = b
                    elif root == 'pin':
                        base = p
                    elif root == 'green':
                        base = g(I)
                    elif root == 'check':
                        base = g(v)
                    else:
                        base = g(K(b))
                    return iterate(v, n, base)
                return lam([S], body)
            yield make


def verdict(body, level):
    row = read(body, level)
    result = normal(row) == normal(ROW)
    check_row(row, result)
    return result


def table(m, start, erase=False):
    t = 0
    for level in range(start, 2):
        for k in range(3):
            def probe(b, g, p):
                z = [K(b), I, K(g(I) if not level else p)][k]
                return m(b, lam([S], lambda _: b) if erase else g, b if erase else p)(z)
            if verdict(probe, level):
                t |= 1 << (k + 3*(level-start))
    return t


def calls(level):
    reps = {}
    erased = {}
    for m in candidates(level):
        t = table(m, level)
        d = table(m, 1, erase=True)
        assert erased.setdefault(t, d) == d
        reps[t] = m
    # A dark application on a callback whose only source is at the old
    # position. The continuation gets Z (bit 0) or I (bit 1).
    for name, y, expected in [
            ('two-Z', lambda c, b: c(K(c(K(b)))), True),
            ('two-K', lambda c, b: c(lam([o], lambda z: c(K(z)))), bool(level))]:
        wins = [t for t, m in reps.items()
                if verdict(lambda b, g, p: y(m(b, g, p), b), level)]
        fails = [t for t in reps if t not in wins]
        sizes = []
        for t in wins:
            def enough(required):
                return all(not subset(required, f) for f in fails)
            continuations = [col for col in (1, 2) if col & t]
            fresh = (erased[t] & 4) << (3*(1-level))
            if any(enough(c) for c in continuations):
                sizes.append(1)
            else:
                assert any(enough(c | fresh) for c in continuations)
                sizes.append(2)
        print(name, 'level', level, 'tables', len(reps), 'max needed', max(sizes))
        assert (max(sizes) == 1) == expected


def copied():
    # One written call of d can run twice. Selected demand on c is I,
    # and d must transmit the current pin back via its slot.
    y = lam([B, B], lambda c, d: c(lam([o], lambda z: d(K(z)))))
    assert y.ty == A
    for n in (1, 2, 4):
        for transmit in (True, False):
            def body(b, g, p):
                c = lam([S], lambda v: iterate(v, n, g(I)))
                d = lam([S], lambda v: v(b) if transmit else b)
                return y(c, d)
            check_row(read(body, 0), transmit)


def sharp(k):
    c = arrow(*([S]*(k+1)), o)
    y = arrow(c, o)
    x = arrow(y, G, o)
    assert [order(t) for t in [c, y, x]] == [3, 4, 5]

    def make(b, g, p):
        def repeat(d):
            acc = d(*([I]*(k+1)))
            for j in reversed(range(k)):
                fields = [I]*k
                fields[j] = K(acc)
                acc = d(*fields, K(b))
            return acc

        def solve(a, h):
            def callback(*fs):
                base = b if omit == 'base' else h(I)
                v = fs[-1](base)
                for j in reversed(range(k)):
                    if j != omit:
                        v = fs[j](v)
                return v
            return a(lam([S]*(k+1), callback))
        # In the negative base control b is a spare.
        w = lam([y, G], solve)
        assert w.ty == x
        return w(lam([c], repeat), g)
    for omit in [None, 'base', *range(k)]:
        check_row(read(make, 0), omit is None)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    calls(0)
    calls(1)
    copied()
    for k in (1, 2, 3, 5, 8):
        sharp(k)
    print('PASS: 4 move checks, 6 copies and 29 sharpness cases')


if __name__ == '__main__':
    main()
