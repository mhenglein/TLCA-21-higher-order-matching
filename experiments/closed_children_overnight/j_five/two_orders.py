"""Small checks for two_orders.md. Python 3.9+, standard library."""
from itertools import product, permutations

from replay import G, I, K, S, arrow, lam, normal, o, order
from rows import read, check_row

C = arrow(S, S, o)
Y = arrow(S, C, o)
B, T, H1 = range(3)
TARGET = (1, ())


def supplies(test, b, g, p):
    d = K(b)
    if test == B:
        return lam([S, C], lambda w, c: c(w, I)), lam([S, S], lambda f, r: g(
            lam([o], lambda x: f(r(x))))), I
    if test == T:
        def action(w, c):
            return c(lam([o], lambda x: c(d, K(w(x)))), I)
        return lam([S, C], action), lam([S, S], lambda f, r: r(f(p))), d

    def action(w, c):
        return c(I, lam([o], lambda x: c(K(w(x)), d)))
    return lam([S, C], action), lam([S, S], lambda f, r: f(r(b))), K(p)


def typed():
    assert (order(S), order(C), order(Y), order(arrow(Y, C, S, o, o))) == (2, 3, 4, 5)
    for omit, t in enumerate([
            lam([Y, C, S], lambda y, a, w: a(w, lam([o], lambda x: a(I, I)))),
            lam([Y, C, S], lambda y, a, w: w(a(I, I))),
            lam([Y, C, S], lambda y, a, w: a(I, I))]):
        for test in (B, T, H1):
            def row(b, g, p):
                return t(*supplies(test, b, g, p))
            check_row(read(row, int(test != B)), test != omit)

    # Open calculations in the activation. Keep z and w as variables.
    for test in (B, T, H1):
        def run(b, g, z, w):
            y, child, _ = supplies(test, b, g, z)
            if test == H1:
                child = lam([S, S], lambda f, r: f(r(z)))
            return y(w, child)
        q = normal(lam([o, G, o, S], run))[1]
        assert q == ((1, ((3, ((4, ()),)),)) if test == B else (3, ((2, ()),)))

    n = 0
    for length in range(5):
        for word in product((0, 1), repeat=length):
            for endpoint, index in product(range(2), range(3)):
                def run(b, p):
                    def callback(f, r):
                        x = (b, p)[endpoint]
                        for j in reversed(word):
                            x = (f, r)[j](x)
                        return x
                    c = lam([S, S], callback)
                    d = (I, K(b), K(p))[index]
                    y, _, _ = supplies(T, b, None, p)
                    return y(d, c)

                q = normal(lam([o, o], run))[1]
                flat = endpoint if 0 not in word or not index else index-1
                assert q == (0 if word[:1] == (0,) else flat, ())
                assert q != TARGET or flat
                n += 1
    print("nine deletion cases, three activations and", n, "inside comparisons")


def words(alphabet):
    return [''.join(v) for n in range(len(alphabet)+1) for v in permutations(alphabet, n)]


def prefixes():
    # Two independent ground variables x,z as well as bottom.
    def positives(word, end):
        result = 0
        for i, assignment in enumerate(product(range(3), repeat=4)):
            first = next((assignment["abcd".index(letter)] for letter in word
                          if assignment["abcd".index(letter)]), 0)
            seen = 15 if first == 2 else 0 if first == 1 else (0, 10, 12)[end]
            result |= seen << (4*i)
        return result
    forms = {(s, j): positives(s, j) for s in words('abcd') for j in range(3)}
    yes = 0
    for ((s, j), x), ((t, k), y) in product(forms.items(), repeat=2):
        actual = x & ~y == 0
        assert actual == ((j == 0 and t.startswith(s)) or (s == t and j == k))
        yes += actual
    print(len(forms)**2, "pairs of open words,", yes, "comparisons")


def apply(word, out, d, di):
    # di lists the two slots in the order that can actually continue.
    # The recursive call repeats the prefix up to the earlier slot.
    cheap, costly = di
    if costly not in word:
        return word.replace(cheap, ''), out
    prefix, tail = word.split(costly)
    old = prefix.split(cheap)[0]
    if cheap not in prefix:
        return old, False
    guard, transmits = d
    return prefix.replace(cheap, '')+old+guard+(tail if transmits else ''), out and transmits


def first(s):
    return ''.join(dict.fromkeys(s))


def application():
    small = words("ab")
    guards = [(s, v) for s in small for v in (False, True)]
    callbacks = words("abfr")
    n = m = 0
    for left, right in product(callbacks, repeat=2):
        if not set(left).issubset(right):
            continue
        if "f" in right and ("r" not in right or right.index("r") > right.index("f")):
            continue
        for d1, d2, out in product(guards, small, (False, True)):
            if "f" in right and not (d1 == (d2, True) or (not d1[1] and d2.startswith(d1[0]))):
                continue
            p, _ = apply(left, out, d1, 'fr')
            q, ok = apply(right, True, (d2, True), 'rf')
            assert ok and set(p).issubset(q)
            n += 1

    # If one result is already bottom at a common prefix, it can
    # remain on that side or switch to the other side.
    def failed(u, v):
        return not u[1] and first(v[0]).startswith(first(u[0]))

    for s, t, ending in product(callbacks, callbacks, (True, False)):
        if not t.startswith(s):
            continue
        for d1, d2 in product(guards, repeat=2):
            for (a, b), (x, y) in [((s, False), (t, ending)), ((t, ending), (s, False))]:
                p, q = apply(a, b, d1, "fr"), apply(x, y, d2, "rf")
                assert failed(p, q) or failed(q, p)
                m += 1
    print(n, "nested support checks and", m, "common-prefix failures")


if __name__ == "__main__":
    typed()
    prefixes()
    application()
