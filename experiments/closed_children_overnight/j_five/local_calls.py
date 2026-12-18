"""Bounded controls for local_calls.md. Python 3.9+, standard library."""
from itertools import product

from first_child import LATE, Y, actual
from integer_joins import A
from locate_site import call
from replay import G, I, S, lam, normal, o, order

F = 0
R = 1


def operation(y, b, child, w, weak):
    return call(y, b, child, lambda f, r, u: w(f(b, u(b))), weak)


def read(q, letters):
    w = []
    while q[0] in letters:
        w.append(q[0])
        q, = q[1]
    return tuple(w), q


def table():
    n = 0
    for weak in (False, True):
        for word, inside in product(
                ((), (F,), (R,), (F, R), (R, F)), (None, (), (F,), (R,), (R, F), (F, R))):
            def sample(b, z, g, w):
                def child(f, r, u):
                    def run(indices, x):
                        for index in reversed(indices):
                            x = (f, r)[index](x, b if weak else x)
                        return x
                    end = z if inside is None else g(lam([o], lambda v: run(inside, v)))
                    return run(word, end)
                return operation(actual(LATE, b), b, child, w, weak)
            q = normal(lam([o, o, G, S], sample))[1]
            outer, end = read(q, {3})
            assert outer == (3,)*(6 if word == (F, R) else 0)
            if word[:1] == (R,):
                if weak:
                    assert end == (0, ())
                else:
                    # Off-profile arms are restored. This improves the stop.
                    assert end == ((1, ()) if inside is None else (2, ((4, ()),)))
            elif inside is None:
                assert end == (1, ())
            else:
                assert end[0] == 2
                inner, last = read(end[1][0], {3})
                if not word and R in inside:
                    assert last != (4, ())
                else:
                    assert last == (4, ())
                    assert inner == (3,)*(6 if R in inside else 0)
            n += 1
    print(n, "outer and inner probes")


def layers(y, b, w1, w2, main, weak):
    def wrap2(f2, r2, u2):
        def wrap1(f1, r1, u1):
            def core(f0, r0, u0):
                def apply(slot, x):
                    return slot(x, b if weak else x)
                def put(i, x):
                    if i == 0:
                        return apply(f0, apply(f1, apply(f2, x)))
                    return apply(r0, apply((r1, r2)[i-1], x))
                # One real core choice at a mark, paying through r.
                def pay(x):
                    return r0(x, b)
                return main(put, pay)
            return operation(y, b, core, I, weak)
        return operation(y, b, wrap1, w1, weak)
    return operation(y, b, wrap2, w2, weak)


def split():
    def instance(y, a, b, w1, w2, weak=False):
        def child(put, pay):
            return put(0, a(lam([o], lambda x: put(1, x)), lam([o], lambda x: put(2, x))))
        return layers(y, b, w1, w2, child, weak)
    assert order(lam([Y, A, o, S, S], instance).ty) == 5
    for weak, before, i in product((False, True), (False, True), (0, 1)):
        def test(b, p, g, w1, w2):
            def head(k, l):
                return g((k, l)[i]) if before else (k, l)[i](p)
            return instance(actual(LATE, b), lam([S, S], head), b, w1, w2, weak)
        q = normal(lam([o, o, G, S, S], test))[1]
        if before:
            assert q[0] == 2
            q, = q[1]
        assert read(q, {3, 4}) == ((3+i,)*6, (5 if before else 1, ()))
    print("eight open results of three calls")


def first(w):
    return tuple(dict.fromkeys(w))


def mixed():
    n = 0
    for weak in (True, False):
        for outer in [(), (0,), (0, 1), (0, 2), (0, 1, 2), (0, 2, 1)]:
            for under in [None, (), (0,), (1,), (2,), (1, 2), (2, 1)]:
                if not outer and under and max(under):
                    continue
                for debt in (False, True):
                    if debt and (len(outer) < 2 or (under is not None and not (under and max(under)))):
                        continue

                    def sample(b, z, g, w1, w2, *old):
                        def child(put, pay):
                            def inside(v):
                                x = old[4](pay(v) if debt else v)
                                for j in reversed(under):
                                    x = put(j, x)
                                return x

                            x = z if under is None else g(lam([o], inside))
                            if debt:
                                x = pay(x)
                            x = old[len(outer)](x)
                            for i in reversed(range(len(outer))):
                                x = old[i](put(outer[i], x))
                            return x
                        return layers(actual(LATE, b), b, w1, w2, child, weak)

                    q = normal(lam([o, o, G]+[S]*7, sample))[1]
                    w, end = read(q, range(3, 10))
                    expected = [5]
                    for i, j in enumerate(outer):
                        if j:
                            expected.append(2+j)
                        expected.append(i+6)
                    assert first(w) == tuple(expected), (outer, under, debt, weak, first(w), expected)
                    if under is None:
                        assert end == (1, ())
                    else:
                        assert end[0] == 2
                        u, last = read(end[1][0], range(3, 10))
                        assert last == (10, ())
                        assert set(u)-set(w) == ({9} | {2+j for j in under if j})-set(w), (outer,under, w,u)
                    n += 1
    print(n, "open placements, including shorter prefixes and paid marks")


def bits():
    # One implication on three selected placements, the first two
    # carrying an index in common. Passing means all factors pass.
    choices = (0, 1, 2, 3)  # no bit, left, right, both

    def allowed(labels, places):
        union = 0
        for j in places:
            union |= labels[j]
        return union != 1

    def ok(labels, values):
        return all(not (bits & 1) or v for bits, v in zip(labels, values)) or any(
            (bits & 2) and not v for bits, v in zip(labels, values))

    n = bad = 0
    for labels in product(choices, repeat=3):
        if not allowed(labels, (0, 1)) or not allowed(labels, (2,)):
            continue
        for subset in range(1, 8):
            places = [j for j in range(3) if subset & (1 << j)]
            safe = allowed(labels, places)
            failed = 0
            for residuals in product((0, 1), repeat=3):
                if not ok(labels, residuals):
                    continue
                for f, r, port in product((0, 1), repeat=3):
                    values = [old and slot and (j not in places or port)
                              for j, (old, slot) in enumerate(zip(residuals, (f, f, r)))]
                    if safe:
                        assert ok(labels, values)
                        n += 1
                    else:
                        failed += int(not ok(labels, values))
            if not safe:
                assert failed > 0
                bad += 1
    print(n, "valid bit tests and", bad, "rejected subsets with witnesses")


if __name__ == "__main__":
    table()
    split()
    mixed()
    bits()
