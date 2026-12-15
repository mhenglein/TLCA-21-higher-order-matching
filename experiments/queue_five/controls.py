"""Finite checks for the closed-register argument. Standard Python only."""
from itertools import product
from random import Random

# One binary operation, one unary operation, and two endpoints.
ARITY = (2, 1, 0, 0)
QUERIES = tuple(product(*(range(-1, a) for a in ARITY)))
KEYS = (0, 1, 2, 0, 1)
KEEP = tuple(product((False, True), repeat=3))
FULL = KEEP[-1]


def trees(depth):
    old = trees(depth - 1) if depth else ()
    return [(i, args) for i, r in enumerate(ARITY) for args in product(old, repeat=r)]


def apply(tree, ops):
    """Evaluate all arguments as functions or values. No path counts."""
    i, children = tree
    return ops[i](*(apply(c, ops) for c in children))


def operation(i, direction, pay):
    # Read either a fixed endpoint or one of the already evaluated children.
    def run(*args):
        end, n = (i, 0) if direction == -1 else args[direction]
        return end, n + int(pay)
    return run


def table(tree, query, pay=-1):
    ops = [operation(i, d, i == pay) for i, d in enumerate(query)]
    return apply(tree, ops)


def build(answers, path=(-1,) * len(ARITY)):
    i = answers[path]
    assert path[i] == -1
    return i, tuple(build(answers, path[:i] + (a,) + path[i + 1:]) for a in range(ARITY[i]))


def check_tree(tree):
    answers = {q: table(tree, q)[0] for q in QUERIES}
    short = build(answers)
    for q, i in product(QUERIES, range(len(ARITY))):
        end, cost = table(tree, q, i)
        assert table(short, q, i) == (end, int(cost > 0))
    return short


def expression(rng, depth, variables):
    # Nested calls may capture any outer endpoint, including a local
    # argument of an enclosing call. Negative heads mean leaf and step.
    if depth == 0 or rng.randrange(6) == 0:
        return -2, rng.randrange(variables)
    if rng.randrange(4) == 0:
        return -1, expression(rng, depth - 1, variables)
    return rng.randrange(len(KEYS)), tuple(
        expression(rng, depth - 1, variables + a) for a in ARITY)


def evaluate(body, codes, scope=(0,)):
    head, arg = body
    if head == -2:
        return scope[arg]
    if head == -1:
        return 1 + evaluate(arg, codes, scope)

    def closure(term):
        return lambda *xs: evaluate(term, codes, scope + xs)

    return apply(codes[head], tuple(map(closure, arg)))


def check_bodies(pool, short):
    rng = Random(2105)
    cases = 4000
    twos = needed = 0
    for _ in range(cases):
        ids = [rng.randrange(len(pool)) for _ in KEYS]
        body = expression(rng, 4, 1)
        scores = {}
        for keep in KEEP:
            codes = [(pool if keep[k] else short)[j] for j, k in zip(ids, KEYS)]
            scores[keep] = evaluate(body, codes)
        n = scores[FULL]
        if n <= 1:
            assert set(scores.values()) == {n}
        if n == 2:
            twos += 1
            needed += scores[KEEP[0]] != 2
            assert any(all(v == 2 for s, v in scores.items() if s[k]) for k in range(3))
    assert 0 < needed < twos
    print("contexts", cases, "scoring two", twos, "needing a retained site", needed)


def boundaries():
    # A closed Church two has one repeated visit. It cannot always be trimmed.
    def trim(n, keep):
        return n if keep else min(1, n)

    assert trim(2, False) == 1
    # A second binding copies the first. Its argument contains a logged
    # value, so the independence condition fails even though both evaluate to 2.
    assert [trim(trim(2, i), j) for i, j in product((False, True), repeat=2)] == [1, 1, 1, 2]
    # Two order-four pass/reset operations composed at two.
    assert [2 if i and j else 1 for i, j in product((False, True), repeat=2)] == [1, 1, 1, 2]
    # A fresh answer and an older answer agree at 2. The extra square separates them.
    for f, n in ((lambda old, y: y, 2), (lambda old, y: old, 8)):
        assert f(2, 2) == 2 and f(2, 1) ** 2 * f(2, 2) == n
    # Reverse first appearances certify order but miss a doubled read.
    writes, reads = (0, 1), (0, 0, 1)
    assert tuple(dict.fromkeys(reversed(reads))) == tuple(reversed(range(len(writes))))
    assert tuple(writes[i] for i in reads) == (0, 0, 1)
    queue = list(writes)
    for i in reads:
        if not queue or queue[0] != writes[i]:
            break
        queue.pop(0)
    else:
        raise AssertionError("Unexpected FIFO run")
    print("forwarded register, order-four switches, old answer, duplicate read checked")


if __name__ == "__main__":
    boundaries()
    pool = trees(3)
    short = list(map(check_tree, pool))
    print("trees", len(pool), "distinct reductions", len(set(short)),
          "endpoint and cost tests", len(pool) * len(QUERIES) * len(ARITY))
    check_bodies(pool, short)
