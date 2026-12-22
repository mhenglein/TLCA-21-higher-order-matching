"""Two counterexamples. Python 3.9+ with assertions, no imports from the project."""

from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")

b, hit, p = object(), object(), object()


def guard(body):
    pin = object()
    return hit if body(pin) is pin else b


def L(x, y):
    return x


def R(x, y):
    return y


def K(z):
    return lambda x, y: z


D, H = K(b), K(hit)


# A finite set of two-slot test contexts. A guard observes only the surviving
# projections. The generator is a check, never the proof of the implications.
def rooted(n, children):
    for i, a, d in product(range(n), children, children):

        def f(pin, xs, i=i, a=a, d=d):
            rest = xs[:i] + xs[i + 1 :]
            return xs[i](a(pin, rest), d(pin, rest))

        yield f


def inside(n):
    yield lambda pin, xs: b
    yield lambda pin, xs: pin
    if n:
        yield from rooted(n, tuple(inside(n - 1)))


def before(n):
    quiet = tuple(product((D, L, R), repeat=n))
    patterns = {}
    for test in inside(n):
        patterns[tuple(test(p, xs) is p for xs in quiet)] = test
    for test in patterns.values():
        yield lambda _, xs, test=test: guard(lambda v: test(v, xs))
    if n:
        yield from rooted(n, tuple(before(n - 1)))


def a1(c):
    return c(L, K(guard(lambda z: c(R, K(z)))))


def a2(c):
    return c(L, H)


def e(c):
    return c(L, D)


def F(u):
    return lambda x, y: u(lambda r, s: r(s(b, b), x(s(b, b), b)))


tests0, tests1 = tuple(before(2)), tuple(inside(2))
assert (len(tests0), len(tests1)) == (197, 74)
for u, delta in ((a1, (L, D)), (a2, (D, D))):
    f = F(u)
    assert u(f) is hit and f(*delta) is hit and e(f) is hit
    for x, y in product((D, H, L, R), repeat=2):
        expected = guard(lambda v: x(v, b)) if u is a1 else hit
        assert f(x, y) is expected
    for test in tests0:
        Z = lambda x, y: test(None, (x, y))
        assert Z(*delta) is not hit or e(Z) is hit
    for test in tests1:
        Z = lambda x, y: test(p, (x, y))
        assert (u(Z) is p) == (e(Z) is p)
    print(
        u.__name__, "at (L,D), (D,D), (R,D):", [int(f(x, D) is hit) for x in (L, D, R)]
    )
assert F(a1)(D, D) is b and F(a2)(D, D) is hit
assert e(lambda x, y: guard(lambda v: x(v, b))) is hit
print(
    "Both witnesses hit. Enclosing implications checked on 197 callbacks, shifts on 74."
)

# The failed scan. B is only of order three. Test each column's inside chain.
A = (e, lambda c: c(K(c(L, D)), R), lambda c: c(K(c(L, H)), R))
B = (
    lambda x, y: guard(lambda v: x(v, b)),
    lambda x, y: guard(lambda v: y(b, v)),
    lambda x, y: x(y(b, b), b),
)
assert all(a(c) is hit for a, c in zip(A, B))
for test in tests1:
    row = [a(lambda x, y: test(p, (x, y))) is p for a in A]
    assert row == sorted(row)
for xs in product((D, K(p), L, R), repeat=2):
    row = [c(*xs) is p for c in B]
    assert row == sorted(row)
# A[0] is dark. A useful B step must first hit, then never miss.
leaf1, leaf2 = object(), object()
responses = [
    tuple(c(x, y) for c in B) for x, y in product((L, R, K(leaf1)), (L, R, K(leaf2)))
]
assert not any(r[0] is hit and b not in r for r in responses)
assert (hit, hit, b) in responses
print("A(B) hits all three rows. Zero useful B steps among nine. (L,R) loses row 3.")
