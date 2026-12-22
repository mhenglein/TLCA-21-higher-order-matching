"""Small independent simply typed normalizer and checks for ordered.md.

A is built with explicit copies of the re-entry and pin test. W contains just
its specified fields. The open upper answer below is built as a literal call
tree, with no free head other than W and no encoded supply available to it.
"""

from itertools import count
from sys import setrecursionlimit

setrecursionlimit(40000)

O = "o"


def arrows(*args):
    t = args[-1]
    for r in reversed(args[:-1]):
        t = r, t
    return t


S, P = arrows(O, O), arrows(O, O, O)
G = arrows(S, O)


class Term:
    def __init__(self, t, k, a, b=None):
        self.t, self.k, self.a, self.b = t, k, a, b

    def __call__(self, *args):
        f = self
        for a in args:
            assert f.t != O and a.t == f.t[0], (a.t, f.t)
            f = Term(f.t[1], "app", f, a)
        return f


def var(t, name):
    return Term(t, "var", name)


stamp = count()


def lam(ts, f):
    xs = [var(t, next(stamp)) for t in ts]
    body = f(*xs)
    for x in reversed(xs):
        body = Term((x.t, body.t), "lam", x, body)
    return body


# Lazy evaluation at neutral names, followed by type-directed eta expansion.
class Susp:
    def __init__(self, m=None, env=None, value=None):
        self.m, self.env, self.v = m, env, value

    def force(self):
        if self.m is not None:
            self.v = evalterm(self.m, self.env)
            self.m = self.env = None
        return self.v


class Closure:
    def __init__(self, m, env):
        self.m, self.env = m, env

    def open(self, arg):
        return self.m.b, self.env | {self.m.a: arg}


def apply(v, t, arg):
    if isinstance(v, Closure):
        return evalterm(*v.open(arg))
    name, spine = v
    return name, spine + ((t, arg),)


def evalterm(m, env):
    pending = []
    while True:
        if m.k == "app":
            pending.append((m.b.t, Susp(m.b, env)))
            m = m.a
            continue
        if m.k == "lam":
            v = Closure(m, env)
        elif m in env:
            th = env[m]
            if th.m is not None:
                pending.append(th)
                m, env = th.m, th.env
                continue
            v = th.v
        else:
            assert isinstance(m.a, str), ("leaked binder", m.a)
            v = m.a, ()
        while pending:
            head = pending.pop()
            if isinstance(head, Susp):
                head.m = head.env = None
                head.v = v
            elif isinstance(v, Closure):
                m, env = v.open(head[1])
                break
            else:
                v = apply(v, *head)
        else:
            return v


def quote(v, t, d=0):
    if t != O:
        z = Susp(value=(d, ()))
        return ("lam", quote(apply(v, t[0], z), t[1], d + 1))
    label, spine = v
    return (label, *(quote(a.force(), r, d) for r, a in spine))


def nf(m, env=None):
    sub = {} if env is None else {v: Susp(r, {}) for v, r in env.items()}
    return quote(evalterm(m, sub), m.t)


def stats(m, w, scope=frozenset()):
    # Check that the generated term is long, with no internal beta redex.
    if m.t != O:
        assert m.k == "lam"
        return stats(m.b, w, scope | {m.a})
    args = []
    while m.k == "app":
        args.append(m.b)
        m = m.a
    assert m.k == "var" and (m in scope or m in {w, b})
    rest = [stats(a, w, scope) for a in args]
    return (
        int(m is w) + max((d for d, _ in rest), default=0),
        int(m is w) + sum(k for _, k in rest),
    )


b, g, p = var(O, "b"), var(G, "g"), var(O, "p")
I = lam([O], lambda x: x)
L = lam([O, O], lambda x, y: x)
R = lam([O, O], lambda x, y: y)


def K(z):
    return lam([O], lambda x: z)


def K2(z):
    return lam([O, O], lambda x, y: z)


D, D2 = K(b), K2(b)


def hat(h):
    return lam([O, O], lambda x, y: h(x))


def read(t):
    return lam([O], lambda x: t(x, b))


erase = lam([S], lambda f: b)
omega = g(I)


def supplies(n, row, check=True, tied=False, reverse=False):
    def alternate(a, d):
        return [(a, d)[(i + reverse) % 2] for i in range(n)]

    def writer(c):
        def query(i, z):
            if i == n:
                return z
            return c(*([I] * i + [K(query(i + 1, z))] + [D] * (n - 1 - i)))

        if row == 1:
            if tied:
                return c(*alternate(I, K(c(*alternate(D, I)))))
            return c(*alternate(I, D))
        unit = (
            b if row == 2 else (g(lam([O], lambda z: query(0, z))) if check else omega)
        )
        inner = c(*alternate(I, K(unit)))
        return c(*alternate(K(inner), I))

    a = lam([arrows(*([S] * n), O)], writer)

    def finish(l, m, r):
        if row == 1:
            return g(lam([O], lambda z: l(r(z))))
        if row == 2:
            return g(lam([O], lambda z: m(z)))
        return l(m(r(b)))

    core = lam([S] * 3, finish)

    def step(tag):
        def code(c, f1, f2, f3, f4):
            tau = lam([O], lambda z: f2(f4(z)))
            left, right = c(f1, D, f3), c(D, tau, D)
            if tag == 1:
                return c(f1, K(right), f3)
            if tag == 2:
                return c(K(left), tau, K(left))
            second = c(I, I, K(f3(f4(b))))
            first = c(I, K(f2(second)), f3)
            return c(K(f1(first)), K(right), K(left))

        return lam([arrows(S, S, S, O)] + [S] * 4, code)

    return a, step(row), step({1: 2, 2: 1, 3: 3}[row]), core


def pack(n, ops):
    a, v, vbar, core = ops

    def body(f):
        def call(j, d, x, y, u):
            slots = [x, y, u] + [D2] * (n - 3)
            slots.insert(j, d)
            return f(*slots)

        def primary(j):
            return lam([S] * 3, lambda x, y, u: call(j, L, hat(x), hat(y), hat(u)))

        def sides(j, size):
            def one(x, y):
                return lam([O], lambda z: call(j, R, x, y, K2(z)))

            return [one(x, y) for x, y in [(L, L), (L, R), (R, L), (R, R)][:size]]

        af = lam([S] * n, lambda *vs: f(L, *map(hat, vs)))
        return f(
            K2(a(af)),
            K2(v(primary(1), *sides(1, 4))),
            K2(vbar(primary(2), *sides(2, 4))),
            K2(core(*sides(3, 3))),
            *([D2] * (n - 3)),
        )

    return lam([arrows(*([P] * (n + 1)), O)], body)


def args(t):
    v = []
    while t != O:
        v.append(t[0])
        t = t[1]
    return v


def recover(n, w, j, entries):
    def tree(*s):
        if j == 0:
            return s[0](entries[0](*map(read, s[1:])), b)
        x, y, u = [s[i] for i in range(4) if i != j]
        first = entries[0](read(x), read(y), read(u)) if j != 3 else b
        tail = entries[1:] if j != 3 else entries
        leaves = [h(u(b, b)) for h in tail] + [b]
        return s[j](first, x(y(leaves[0], leaves[1]), y(leaves[2], leaves[3])))

    return w(lam([P] * (n + 1), tree))


def answer(n, w, reverse):
    # No operation/encoder names occur here. Construct the long tree directly.
    ts = [P] * (n + 1)

    def apply_old(slot, z):
        return z if slot is None else slot(z, b)

    def inner(h):
        r = len(h)
        if r == 3:
            return w(
                lam(
                    ts,
                    lambda s, t1, t2, t3, *rest: t3(
                        b,
                        s(
                            t1(apply_old(h[0], t2(b, b)), apply_old(h[1], t2(b, b))),
                            t1(apply_old(h[2], t2(b, b)), b),
                        ),
                    ),
                )
            )

        def next_tree(s, t1, t2, t3, *rest):
            mode, bit = (t1, t2) if r % 2 == 0 else (t2, t1)
            lower = inner(h[:-4] + (s, bit, t3))
            leaves = [apply_old(a, t3(b, b)) for a in h[-4:]]
            return mode(lower, s(bit(*leaves[:2]), bit(*leaves[2:])))

        return w(lam(ts, next_tree))

    return lam(ts, lambda s, *vs: s(inner(((None,) if reverse else ()) + vs), b))


def reduce_slots(obj, routed=None):
    # Actual third open callback is dark. Prune binary repeats only after NBE.
    if routed is None:
        routed = {}
    if obj == ("b",):
        return obj
    label, left, right = obj
    assert label.startswith("t")
    if label in routed:
        return reduce_slots((left, right)[routed[label]], routed)
    return (
        label,
        reduce_slots(left, routed | {label: 0}),
        reduce_slots(right, routed | {label: 1}),
    )


def least(n, slots, row, reverse):
    s, *vs = slots
    if row == 3:
        body = b
        for v in reversed(vs):
            body = v(body, b)
        return s(body, b)

    def pin(z):
        for v in reversed(vs[(row - 1 + reverse) % 2 :: 2]):
            z = v(z, b)
        return z

    return s(g(lam([O], pin)), b)


def run(n, tied, reverse):
    ts = [P] * (n + 1)
    wt = arrows(arrows(*ts, O), O)
    w = var(wt, "W")
    names = [var(P, "t" + str(i)) for i in range(n + 1)]
    f = answer(n, w, reverse)
    h = n - 2 + reverse
    assert stats(f, w) == (h, h)
    assert stats(w(f), w) == (h + 1, h + 1)
    template = supplies(n, 1)
    ops = [var(op.t, j) for op, j in zip(template, ("A", "V", "Vbar", "C"))]
    abstract = pack(n, ops)
    for j, op in enumerate(ops):
        entries = [var(t, "arg" + str(i)) for i, t in enumerate(args(op.t))]
        assert nf(recover(n, abstract, j, entries)) == nf(op(*entries))
    all_rows = [pack(n, supplies(n, r, tied=tied, reverse=reverse)) for r in (1, 2, 3)]

    def a(e):
        return recover(n, w, 0, [lam([S] * n, e)])

    strict1 = a(lambda *xs: xs[1 - reverse](p))
    strict2 = recover(n, w, 3, [K(p), I, I])
    mismatch = a(lambda *xs: g(xs[int(reverse)]))

    def under(e, rows=all_rows):
        return [nf(e, {w: row}) for row in rows]

    miss, hit, pin = nf(b), nf(omega), nf(p)

    # Replace g only in the supply, not in the supplied test.
    def substitute(m, src, dst):
        if m.k == "var":
            return dst if m is src else m
        if m.k == "lam":
            return Term(m.t, "lam", m.a, substitute(m.b, src, dst))
        return substitute(m.a, src, dst)(substitute(m.b, src, dst))

    shifted = [substitute(row, g, erase) for row in all_rows]
    assert under(strict1, shifted) == [pin if tied else miss, pin, pin]
    assert under(strict2, shifted) == [miss, miss, pin]
    signs = under(mismatch, shifted)
    assert signs[0] == hit and signs[1] != hit
    if tied:
        opposite = under(a(lambda *xs: g(xs[1 - reverse])), shifted)
        assert opposite[0] != hit and opposite[1] == hit
    for row, src in enumerate(all_rows, 1):
        for z in [b, p, omega]:
            assert nf(src(lam(ts, lambda *xs: z))) == nf(z)
        assert nf(w(f), {w: src}) == hit
        out = nf(f(*names), {w: src})
        expected = nf(least(n, names, row, reverse))
        if row == 3:
            assert reduce_slots(out) == expected
        else:
            assert out == expected
        out_shift = nf(f(*names), {w: shifted[row - 1]})
        expected_shift = nf(least(n, names, row, reverse), {g: erase})
        assert (reduce_slots(out_shift) if row == 3 else out_shift) == expected_shift
    for row in [1, 2]:
        choices = [L] + [L if (i + reverse) % 2 == (row - 1) else D2 for i in range(n)]
        assert nf(f(*choices), {w: all_rows[row - 1]}) == hit
    for i in range(n + 1):
        choices = [L] * i + [K2(p)] + [D2] * (n - i)
        assert nf(f(*choices), {w: shifted[2]}) == pin
    short = a(lambda *xs: recover(n, w, 3, [xs[int(reverse)], xs[1 - reverse], I]))
    assert under(short)[:2] == [hit, hit] and under(short)[2] != hit
    assert nf(short, {w: pack(n, supplies(n, 3, check=False, reverse=reverse))}) == hit
    print(
        f"n={n}  Y-first={reverse}  shifts={2 if tied else 3}  fields=4  open before/inside=6  root=3  "
        f"quiet/stop={n + 3}  counts={stats(f, w)}, {stats(w(f), w)}  PASS"
    )


if __name__ == "__main__":
    for n in range(3, 9):
        for rev in (False, True):
            run(n, False, rev)
            run(n, True, rev)
