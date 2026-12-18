"""Marked path tests from issue 9, comment 7720432236. Python 3.9+.

Use the actual typed syntax of ../check.py. The marked test builders take
only the type and long code of the target. Their argument can be any term
of that type. No test inspects the supplied candidate.
"""
from collections import Counter
from dataclasses import dataclass

from crossing import iterative
from replay import G, I, J, K, S, Term, arrow, lam, normal, o, order
from support import exact


def args(ty):
    domains = []
    while isinstance(ty, tuple):
        domain, ty = ty
        domains.append(domain)
    assert ty == o
    return tuple(domains)


def paths(target):
    """Edges (local head index, selected argument), ending in a leaf."""
    ty, code = normal(target)

    def visit(block_type, node, offset):
        block = args(block_type)
        level, children = node
        if not isinstance(level, int) or not offset <= level < offset + len(block):
            raise ValueError("target has a head from outside its local block")
        local = level - offset
        domains = args(block[local])
        assert len(domains) == len(children)
        if not domains:
            yield ((local, None),)
        for arm, (domain, child) in enumerate(zip(domains, children)):
            for suffix in visit(domain, child, offset + len(block)):
                yield ((local, arm),) + suffix

    return tuple(visit(ty, code, 0))


def test_context(ty, path, marked):
    """Pure closed context of type ty -> type(J), independent of the witness."""
    def test(t, g):
        fail = g(K(g(I)))

        def walk(node, level, pin):
            local, arm = path[level]
            inputs = [lam(args(domain), lambda *_: fail) for domain in args(node.ty)]
            if arm is None:
                assert level == len(path) - 1 and pin is not None
                inputs[local] = pin
            else:
                def choose(*xs):
                    if level == marked:
                        assert pin is None
                        return g(lam([o], lambda v: walk(xs[arm], level + 1, v)))
                    return walk(xs[arm], level + 1, pin)
                inputs[local] = lam(args(inputs[local].ty), choose)
            return node(*inputs)

        if len(path) == 1:
            assert marked is None
            return g(lam([o], lambda v: walk(t, 0, v)))
        assert 0 <= marked < len(path) - 1
        return walk(t, 0, None)

    return lam([ty, G], test)


def tests(target):
    return {(path, mark): test_context(target.ty, path, mark)
            for path in paths(target)
            for mark in (range(len(path)-1) if len(path) > 1 else [None])}


def join(f, t):
    assert f.ty == t.ty == J.ty
    return lam([G], lambda g: f(lam([S], lambda u: t(lam(
        [S], lambda w: g(lam([o], lambda v: u(w(v)))))))))


def product(ts):
    """Balanced product, C211. Unknowns in both inputs still share one assignment."""
    assert ts
    if len(ts) == 1:
        return ts[0]
    cut = len(ts)//2
    return join(product(ts[:cut]), product(ts[cut:]))

@dataclass(frozen=True)
class Shape:
    children: tuple = ()
    padding: tuple = ()
    head: int = 0

    def spine(self):
        h = arrow(*(v.ty for v in self.children), o)
        return self.padding[:self.head] + (h,) + self.padding[self.head:]

    @property
    def ty(self):
        return arrow(*self.spine(), o)

    def addresses(self):
        yield ()
        for i, child in enumerate(self.children):
            for a in child.addresses():
                yield (i,) + a

    def term(self, change=None):
        """Replace exactly one body, keeping the old context for scope tests."""
        def make(tree, address, older):
            def body(*vs):
                h = vs[tree.head]
                if change and address == change[0]:
                    kind, j = change[1:]
                    if kind == "rigid":
                        return garbage
                    if kind == "outer":
                        return older[j]
                    assert kind == "other"
                    h = vs[j]
                    assert h.ty == vs[tree.head].ty
                replay = h(*(v.term() for v in tree.children))
                return h(*(make(v, address + (i,), older + (replay,))
                           for i, v in enumerate(tree.children)))
            return lam(tree.spine(), body)

        return make(self, (), ())

    def variants(self):
        right = self.term()
        yield "right", right
        yield "redex", lam([self.ty], lambda z: z)(right)
        for address in self.addresses():
            node = self
            for i in address:
                node = node.children[i]
            for j, ty in enumerate(node.spine()):
                if j != node.head and ty == node.spine()[node.head]:
                    yield "other", self.term((address, "other", j))
            for k in range(len(address)):
                yield "outer", self.term((address, "outer", k))
            yield "rigid", self.term((address, "rigid", None))


def tower(n):
    t = Shape()
    for _ in range(n):
        t = Shape((t,))
    return t


def fork(*children):
    h = arrow(*(c.ty for c in children), o)
    return Shape(tuple(children), (o, S, h), 1)


garbage = Term(arrow("extra", o), "rigid")(Term("extra", "token"))
target_code = normal(J)


def verdict(test, closed, total):
    assert test.ty == J.ty
    answer = normal(test) == target_code
    total["long"] += 1
    if closed:
        row = lam([o, G], lambda _, g: test(g))
        assert exact(row) == answer == iterative(row)
        total["head and model"] += 1
    return answer

def exercise(target, candidates, total):
    contexts = tests(target)
    expected = normal(target)
    total["targets"] += 1
    total["test contexts"] += len(contexts)
    for kind, candidate in candidates:
        assert candidate.ty == target.ty
        answer = normal(candidate) == expected
        assert answer == (kind in {"right", "redex", "ignored"})
        total[kind] += 1
        closed = kind not in {"rigid", "ignored"}
        rows = [ctx(candidate) for ctx in contexts.values()]
        results = [verdict(row, closed, total) for row in rows]
        assert all(results) == answer
        assert verdict(product(rows), closed, total) == answer


def separate(depth, total):
    """Each of the depth markings can be necessary at the very same type."""
    t = tower(depth)
    assert order(t.ty) == 2 * depth + 2
    ctxs = tests(t.term())
    assert len(ctxs) == depth
    for i in range(depth):
        m = t.term(((0,) * (i + 1), "outer", i))
        assert normal(m) != normal(t.term())
        bad = [j for (_, j), ctx in ctxs.items() if not verdict(ctx(m), True, total)]
        assert bad == [i]
        try:
            paths(m)
        except ValueError:
            pass
        else:
            raise AssertionError("an older reference was accepted in a target")
        total["single failed marker"] += 1


def substitutions(total):
    """Apply the reduction to syntax with the same order-five unknown nested twice."""
    p = arrow(o, o, o)
    c = arrow(p, o)
    y = arrow(c, o)
    x = arrow(y, o, o)
    assert [order(t) for t in (p, c, y, x)] == [2, 3, 4, 5]
    target = tower(2).term()

    def lhs(u, k):
        wanted = k(J)
        wrong = k(lam([G], lambda h: h(K(h(I)))))
        return u(lam([c], lambda _: u(lam([c], lambda __: wanted), wrong)), wrong)

    v = lam([x, *args(target.ty)], lhs)
    transformed = lam([x], lambda u: product([ctx(v(u)) for ctx in tests(target).values()]))
    assert transformed.ty == arrow(x, J.ty)
    scope = [("right", lam([y, o], lambda f, b: f(lam([p], lambda _: b)))),
             ("other", lam([y, o], lambda f, b: b)),
             ("ignored", lam([y, o], lambda f, b: f(lam([p], lambda _: garbage)))),
             ("rigid", lam([y, o], lambda f, b: garbage))]
    for kind, witness in scope:
        answer = normal(v(witness)) == normal(target)
        assert answer == (kind in {"right", "ignored"})
        assert verdict(transformed(witness), kind in {"right", "other"}, total) == answer
        total["shared substitutions"] += 1
    return v(scope[0][1])

def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    left, right = Shape((), (o,)), Shape((), (o,), 1)
    pair = Shape((left, right))
    assert (order(pair.ty), order(tower(1).ty), order(tower(2).ty)) == (4, 4, 6)
    assert normal(tower(1).term()) == target_code
    total = Counter()
    for d in range(1, 7):
        t = tower(d)
        exercise(t.term(), t.variants(), total)
        separate(d, total)

    for t in (left, right, pair, fork(left, right), fork(left, left, right),
              fork(tower(1), pair), fork(pair, tower(2), right),
              fork(fork(left, tower(1)), fork(tower(1), left))):
        exercise(t.term(), t.variants(), total)

    # At order five the eta-short child lambda f. f expands to lambda f x. f x.
    expected = lam([arrow(arrow(S, S), o)], lambda k: k(lam([S, o], lambda f, x: x)))
    short = lam([arrow(arrow(S, S), o)], lambda k: k(lam([S], lambda f: f)))
    redex = lam([expected.ty], lambda t: t)(expected)
    assert order(expected.ty) == 5 and expected.ty == short.ty
    exercise(redex, [("right", expected), ("other", short)], total)
    assert normal(substitutions(total)) == normal(tower(2).term())
    print("PASS", dict(sorted(total.items())))


if __name__ == "__main__":
    main()
