"""Small controls for three_inputs.md. Run with Python 3.9+."""
from collections import Counter
from itertools import permutations, product

from forks import D, H, L, R, covers
from outsider import ordinary
from replay import G, I, K, S, arrow, lam, normal, o, order
from rows import C, P, left, read, right
from support import check_row

Y = arrow(C, P, S, o)
BODY = arrow(Y, P, S, o)


def supply(kind, b, g):
    def make(c, f, h):
        aux = c(f, h)
        if kind == 'a':
            return f(aux, g(I))
        if kind == 'a2':
            return f(aux, g(lam([o], lambda z: f(b, z))))
        if kind == 'c':
            return h(g(lam([o], lambda z: f(aux, z))))
        assert kind == 'w'
        return g(lam([o], lambda z: f(z, aux)))
    return lam([C, P, S], make)


def term(y, x, v, b, mode):
    c = lam([P, S], lambda f, h: h(f(b, b)))

    def original(f):
        return y(c, f, v)

    def other(z):
        # The old x in the smaller answer is never rebound by this operation.
        return y(c, K(K(original(x))), K(v(z)))

    if mode == 'old':
        return original(x)
    if mode == 'changed':
        return original(lam([o, o], lambda l, r: x(l, other(r))))
    if mode == 'unguarded':
        return original(lam([o, o], lambda l, r: x(l, original(x))))
    if mode == 'transmit':
        return other(b)
    raise ValueError(mode)


def family():
    assert order(Y) == 4 and order(BODY) == 5
    labels = ('a', 'a2', 'c', 'w')
    dark = [normal(lam([o], lambda b: supply(k, b, lam([S], lambda v: b))))
            for k in labels]
    assert dark[0] == dark[1] and len(set(dark)) == 3
    live = [normal(lam([o, G], lambda b, g: supply(k, b, g))) for k in labels]
    assert len(set(live)) == 4
    total = 0
    for kind in labels:
        for mode in ('old', 'changed', 'unguarded', 'transmit'):
            def trial(b, g, p):
                v = I if kind == 'c' else K(b)
                x = left if kind == 'w' else right
                return term(supply(kind, b, g), x, v, b, mode)
            wanted = {'old': True, 'changed': True, 'unguarded': kind != 'c',
                      'transmit': kind in ('a', 'a2')}[mode]
            check_row(read(trial, 0), wanted)
            total += 1

        for xi, vi in product(range(4), range(3)):
            def inside(b, g, p, mode):
                y = supply(kind, b, lam([S], lambda v: b))
                x = (K(K(b)), K(K(p)), left, right)[xi]
                v = (K(b), K(p), I)[vi]
                return term(y, x, v, b, mode)
            wanted = xi == H if kind[0] == 'a' else vi == H if kind == 'c' else False
            # For a with f=L the left arm can also reach p via v.
            wanted |= kind[0] == 'a' and xi == L and vi == H
            for mode in ('old', 'changed', 'transmit'):
                check_row(read(lambda *args: inside(*args, mode), 1), wanted)
                total += 1

    def pin(b, g, p):
        y = supply('c', b, lam([S], lambda _: b))
        return y(lam([P, S], lambda f, h: b), K(K(b)), K(I(p)))
    check_row(read(pin, 1), True)
    print("four supplies on three erasures", total+1)
    return total+1


def late():
    for i, safe in enumerate((True, False)):
        def trial(b, g, p):
            x = right if not i else K(K(g(I)))
            return g(lam([o], lambda v: x(b, v)))
        check_row(read(trial, 0), safe)
    for other, party, arm in product((D, R), ('a', 'c', 'w'), (L, R)):
        def private(b, g, p):
            x = (left if party != 'c' else right if other == R else K(K(b)))
            tail = I if party != 'c' else K(b)
            gate = I if party == 'c' else K(b)

            def put(z):
                return x(tail(z if arm == L else b), gate(z if arm == R else b))
            return g(lam([o], put))
        check_row(read(private, 0), arm == (other if party == 'c' else L))
    print("late use and private directions", 14)


def check_prefix(w, mapping, more):
    # Full prefixes use L, the other two names are private to this path.
    # In the implementation, each R goes to the simultaneous inside answer.
    tail = ('x', 'y') if more else ()
    names = tuple(mapping) + tail[:1]
    shortened = tuple(k for k in w if k in mapping) + tail[:1]
    tests = []
    current = dict.fromkeys(names, D)
    for k in shortened:
        current[k] = H
        tests.append(tuple(current[j] for j in names))
        current[k] = L

    n = 0
    old = w + tail
    for i, v in product(range(len(old)), (H, R)):
        row = {k: (L if j < i else v if j == i else D) for j, k in enumerate(old)}

        def run(seq):
            for j in seq:
                value = row.get(j, D)
                if value != L:
                    return H if value == R else value
            return L

        actual = tuple(run(seq) for seq in mapping.values())
        if tail:
            actual += (run(tail),)
        assert any(covers(actual, t) for t in tests)
        n += 1
    return n


def pairs():
    words = [v for k in range(5) for v in permutations(range(4), k)]
    sizes = Counter()
    n = 0
    for a, c in product(words, repeat=2):
        m = ordinary(a, c, set())
        sizes[len(m)] += 1
        assert len(m) <= 4
        for w in a, c:
            assert tuple(dict.fromkeys(
                y for x in w if x in m for y in m[x])) == w
            for more in False, True:
                n += check_prefix(w, m, more)
    print("pairs by names", sorted(sizes.items()), "departure tests", n)
    return sum(sizes.values()), n


if __name__ == '__main__':
    assert family() == 161
    late()
    assert pairs() == (4225, 135720)
