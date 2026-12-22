"""Run from the 58bf793 J directory. Uses its typed normalizer without writing bytecode."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

if not __debug__ or not sys.dont_write_bytecode:
    raise RuntimeError("Run with python3 -I -B and assertions enabled.")
sys.path.insert(0, str(Path.cwd()))

from bounded_returns import P, arrow, b, g, lam, o, p, validate
from both_input_probes import expected, hit, two
from both_projection import HIT, PROJ
from both_serial import all_probes, observe
from lists_prepare import lower
from uniform import const

L, R = PROJ
D, H = const(b), const(HIT)
C = arrow(P, P, o)


def same(t, u):
    return t.ty == u.ty and expected(t, 0) == expected(u, 0)


def F(u):
    return lam(
        [P, P], lambda x, y: u(lam([P, P], lambda r, s: r(s(b, b), x(s(b, b), b))))
    )


e = lam([C], lambda c: c(L, D))
a1 = lam([C], lambda c: c(L, const(g(lam([o], lambda v: c(R, const(v)))))))
a2 = lam([C], lambda c: c(L, H))
f1 = lam([P, P], lambda x, y: g(lam([o], lambda v: x(v, b))))
f2 = lam([P, P], lambda x, y: HIT)
tests = two(0)
for u, f, d in [(a1, f1, (L, D)), (a2, f2, (D, D))]:
    validate(u, {b, g})
    validate(F(u), {b, g})
    assert same(lower(u), e) and same(F(u), f)
    assert hit(u(F(u)), 0) and hit(f(*d), 0)
    assert all(not hit(z(*d), 0) or hit(e(z), 0) for z in tests)
assert not hit(f1(D, D), 0) and hit(f2(D, D), 0)
print(
    "Two rows: typed normal forms, erasures and 2 x", len(tests), "enclosing tests OK"
)

A = [
    e,
    lam([C], lambda c: c(const(c(L, D)), R)),
    lam([C], lambda c: c(const(c(L, H)), R)),
]
B = [
    f1,
    lam([P, P], lambda x, y: g(lam([o], lambda z: y(b, z)))),
    lam([P, P], lambda x, y: x(y(b, b), b)),
]
for a, c in zip(A, B):
    validate(a(c), {b, g})
    assert hit(a(c), 0)
for z in two(1):
    values = [hit(a(z), 1) for a in A]
    assert values == sorted(values)
for x, y in product((L, R, D, const(p)), repeat=2):
    values = [hit(c(x, y), 1) for c in B]
    assert values == sorted(values)
assert all(
    not hit(B[0](x, y), 0) or not hit(B[1](x, y), 0) or not hit(B[2](x, y), 0)
    for x, y in product((L, R, H), repeat=2)
)
print("Three rows: typed A(B), both inside orders and nine auxiliary probes OK")

# Strict extension with three slots. All open leaves have different names.
T = arrow(P, P, P, o)


def last(c):
    guarded = const(g(lam([o], lambda v: c(L, R, const(v)))))
    return c(const(c(L, guarded, D)), const(c(D, L, D)), const(c(D, D, L)))


U = [
    lam([T], lambda c: c(L, H, D)),
    lam([T], lambda c: c(const(c(L, D, D)), const(c(D, L, D)), H)),
    lam([T], last),
]
for t in U:
    validate(t, {b, g})
probe = lam([P, P, P], lambda x, y, z: x(y(b, z(b, b)), b))
top = lam([P, P, P], lambda x, y, z: x(y(b, HIT), b))
assert hit(U[2](probe), 0) and not hit(U[2](top), 0)
sep = lam([P, P, P], lambda x, y, z: g(lam([o], lambda v: x(v, b))))
assert hit(lower(U[0])(sep), 0) and not hit(lower(U[1])(sep), 0)
probes = list(all_probes([0, 1, 2]))
summary = Counter()
for t in probes:
    obs = [observe(3, u, t, flat=False) for u in U]
    dark = [observe(3, lower(u), t, flat=False) for u in U]
    assert dark == ["b" if v == "a" else v for v in obs]
    for i, v in enumerate(dark):
        if v != "b":
            assert all(w == v for w in dark[i:])
    summary["".join(v if v in ("a", "b") else "P" for v in obs)] += 1
assert len(probes) == 244
for i in range(3):
    useful = {key[i:] for key in summary if key[i] == "a" and "b" not in key[i:]}
    assert useful == {"a" + "P" * (2 - i)}
print(
    "Strict three-slot family:",
    len(probes),
    "probes, useful suffix patterns aPP, aP, a",
)
print("Open outcomes:", dict(sorted(summary.items())))
