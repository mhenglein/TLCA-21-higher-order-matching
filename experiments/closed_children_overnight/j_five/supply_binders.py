"""Small controls for the receiving binder of a packet. Python >=3.9, -B.

These are typed tests of diagonal uses and separate tests of the slot
implications. No claim about a whole instance of matching.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import S, arrow, lam, normal, o


def read(n, i, tag):
    return lam([o]*n, lambda *args: tag(args[i]))


def diagonal(x, n, r):
    return x(*([r]*n))


def trial(n, i, m, j, swap=False):
    # Two slots numbered zero at *different* scans bind u and v.
    # One filling under two different local binders. Tag each receiver
    # separately so a scope error cannot hide behind the same arity.
    a = arrow(*([o]*(n+1)))
    b = arrow(*([o]*(m+1)))
    def apply(f, g, pair):
        def body(u, v):
            def branch(z):
                return diagonal(u, n, diagonal(v, m, z))
            other = (lambda z: diagonal(v, m, diagonal(u, n, z))) if swap else branch
            return pair(lam([o], branch), lam([o], other))
        return lam([a], lambda u: lam([b], lambda v: body(u, v))(
            read(m, j, g)))(read(n, i, f))
    return lam([S, S, arrow(S, S, o)], apply)


def typed():
    want = normal(lam([S, S, arrow(S, S, o)], lambda f, g, p:
                      p(lam([o], lambda x: f(g(x))), lam([o], lambda y: f(g(y))))))
    cases = [(n, i) for n in range(1, 5) for i in range(n)]
    for (n, i), (m, j) in product(cases, repeat=2):
        assert normal(trial(n, i, m, j)) == want
        assert normal(trial(n, i, m, j, True)) != want
    # A split at a mark can depend on the direction of the paying binder.
    def split(i):
        return normal(lam([S, o, o], lambda f, x, y: read(2, i, f)(x, y)))
    assert split(0) != split(1)
    return len(cases)**2


def slot_tests():
    # Bit 1 => bit 2. Each of a and b is a packet of two gap parts.
    # Distinguish two uses of one binder from two binders of the same type.
    def ok(x):
        return (x & 3) != 1
    pooled = late = 0
    for x, y, z, t in product(range(4), repeat=4):
        a, b = x | y, z | t
        for parts in [(x, y), (z, t), (x, y, z, t)]:
            left = any(p & 1 for p in parts)
            right = any(p & 2 for p in parts)
            union = 0
            for p in parts:
                union |= p
            assert ok(union) == (not left or right)
        assert ok(a | b) == ok(x | x | y | z | t | t)
        pooled += ok(a | b) and not (ok(a) and ok(b))
        # At an earlier snapshot only x,z are present for one use.
        late += ok(a | b) and not ok(x | z)
    assert pooled and late and ok(1 | 2) and not ok(1)
    return pooled, late


if __name__ == "__main__":
    pooled, late = slot_tests()
    print(typed(), "typed pairs, wrong orders and a split distinguished,",
          "256 cost vectors,", pooled, "false accepts if pooled,",
          late, "if later parts counted early")
