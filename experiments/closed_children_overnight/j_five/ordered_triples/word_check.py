"""Independent bounded checks on the local word calculations. No enumerator of solutions."""

from itertools import permutations, product, groupby


def allred(a):
    for i in range(len(a) + 1):
        yield from permutations(a, i)


def first(xs):
    return tuple(dict.fromkeys(xs))


def runs(w, cols):
    cs = [cols[z] for z in first(w) if cols[z] != 3]
    assert 0 not in cs
    return sum(1 for _ in groupby(cs))


def rank(w, cols):
    n = runs(w, cols)
    head = next((cols[z] for z in first(w) if cols[z] != 3), 1)
    return n + int(head == 2)


def I(x):
    return x


def K(x):
    return lambda _: x


def act(w, ops, v):
    for i in reversed(w):
        v = ops[i](v)
    return v


def direct(c, fs, miss):
    a, d, e, f = fs
    missfun = K(miss)
    tau = lambda z: d(f(z))
    left = c(a, missfun, e)
    right = c(missfun, tau, missfun)
    x = c(a, K(right), e)
    y = c(K(left), tau, K(left))
    tail = c(I, I, K(e(f(miss))))
    front = a(c(I, K(d(tail)), e))
    return x, y, c(K(front), K(right), K(left))


def check_v_order():
    n = strict = 0
    for w in allred((0, 1, 2)):
        for end, fs in product((0, 1), product((K(0), I, K(1)), repeat=4)):

            def c(*ops):
                return act(w, ops, end)

            x, y, z = direct(c, fs, 0)
            assert x == y <= z
            strict += x < z
            n += 1
    print("V inside tables", n, "strict", strict)


def check_a():
    count = repeat = 0
    for n in range(3, 8):

        def check(w):
            z = 1
            for i in reversed(range(n)):
                z = act(w, [I] * i + [K(z)] + [K(0)] * (n - i - 1), 0)
            assert z == (first(w) == tuple(range(n)))

        odd = [(I, K(0))[i % 2] for i in range(n)]
        even = [(K(0), I)[i % 2] for i in range(n)]
        for w in allred(tuple(range(n))):
            check(w)
            count += 1
            for end in (0, 1):
                x, y = act(w, odd, end), act(w, even, end)
                z = act(w, [(K(x), I)[i % 2] for i in range(n)], end)
                z0 = act(w, [(I, K(y))[i % 2] for i in range(n)], end)
                assert x <= z and z0 == z
        if n <= 4:
            for w in product(range(n), repeat=n + 2):
                check(w)
                repeat += 1
    print("A pin and order on reduced words", count, "additional literal words", repeat)


def check_crossed():
    # A before word cuts at a guard or b. At a guard record the required
    # local projections. None represents failure, including a nonlocal miss.
    # Projection on the three local letters preserves prefix comparison.
    # -1 is I, 0 is D and 1 is the constant before hit.
    def c(w, mask, fs):
        val = mask is not None and all(fs[i] == -1 for i in mask)
        for i in reversed(w):
            if fs[i] != -1:
                val = bool(fs[i])
        return val

    words = list(allred((0, 1, 2)))
    masks = [None] + [tuple(i for i in range(3) if (x >> i) & 1) for x in range(8)]
    xs, ys = set(), set()
    trials = 0
    for w, m, fs in product(words, masks, product((-1, 0), repeat=4)):
        t = -1 if fs[1] == fs[3] == -1 else 0
        left = c(w, m, (fs[0], 0, fs[2]))
        right = c(w, m, (0, t, 0))
        vx = c(w, m, (fs[0], int(right), fs[2]))
        vy = c(w, m, (int(left), t, int(left)))
        assert (not vx and not vy) or left or right
        if vx and not left:
            xs.add(w)
        if vy and not right:
            ys.add(w)
        trials += 1
    assert xs and ys
    for x, y in product(xs, ys):
        assert x[: len(y)] != y and y[: len(x)] != x
    print("V before trials", trials, "crossed prefix exclusions", len(xs) * len(ys))


def check_run():
    # Each side is given distinct marker(s) with its availability mask and
    # a shared neutral. Old-letter duplicates follow from first-use pruning.
    total = added = 0
    roles = [(3, 0), (0, 3), (1, 2), (2, 1)]
    for supports in product(range(4), repeat=4):
        base = {
            3: 1,
            4: 2,
            5: 3,
            6: supports[0],
            7: supports[1],
            8: supports[2],
            9: supports[3],
        }

        def prefix(k):
            return lambda w: (k, 5) + w

        old = {j: prefix(j) for j in (3, 4, 5)}
        fs = [prefix(j) for j in range(6, 10)]
        for r, s in roles:
            cols = base | {
                0: supports[0] & r,
                1: supports[1] & supports[3] & s,
                2: supports[2] & r,
            }
            live = tuple(j for j in range(6) if cols[j])
            for w in allred(live):

                def c(a, d, e):
                    return act(w, old | {0: a, 1: d, 2: e}, ())

                _, _, out = direct(c, fs, ())
                k = runs(out, cols) - runs(w, cols)
                if k > 0:
                    assert tuple(j for j in w if j < 3) == (0, 1, 2)
                    assert r and s
                    added += 1
                assert k <= 1 and rank(out, cols) <= rank(w, cols) + 1
                total += 1
    print("V substitutions", total, "one extra run", added)
    assert added > 0


def check_a_subsequence():
    # Omitted old and slot repeats may be pruned for all unary tests.
    count = 0
    for w in allred(tuple(range(7))):
        old = {i: (lambda z, i=i: (i,) + z) for i in (4, 5, 6)}
        back = act(w, old | {0: I, 1: K(()), 2: I, 3: K(())}, ())
        out = act(w, old | {0: K(back), 1: I, 2: K(back), 3: I}, ())
        before = tuple(i for i in w if i >= 4)
        after = first(out)
        assert before[: len(after)] == after
        count += 1
    print("A old-prefix substitutions", count)


if __name__ == "__main__":
    check_v_order()
    check_a()
    check_crossed()
    check_run()
    check_a_subsequence()
