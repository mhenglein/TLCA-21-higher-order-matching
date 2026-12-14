"""Finite cross-check of the copy argument. Run with Python 3.10+.

W has two unary arguments, a constant, a blank, unary and binary
constructors. A plan can call W or return an enclosing ground argument.
An output lists its heads in preorder with their call paths. Constructor
arities are fixed, so this list determines the entire first-order tree.
"""

from collections import Counter
from itertools import product


def terms(depth):
    if depth:
        small = list(terms(depth - 1))
        for op, sub in product("01F", small):
            yield op, sub
        for x, y in product(small, repeat=2):
            yield "B", x, y
    yield ("a",)
    yield ("_",)


def plans(calls, scope=0):
    if calls == 0:
        yield None
        yield from range(scope)
    for i in range(calls):
        yield from product(plans(i, scope + 1), plans(calls - i - 1, scope + 1))


def run(w, plan, path=(), env=()):
    if plan is None:
        return None
    if isinstance(plan, int):
        return env[plan]

    def go(term):
        op, *args = term
        if op == "_":
            return None
        if op in "01":
            x = go(args[0])
            if plan == "default":
                return x
            j = int(op)
            return run(w, plan[j], path + (j,), env + (x,))
        heads = [(op, path)]
        for sub in args:
            y = go(sub)
            if y is None:
                return None
            heads.extend(y)
        return heads

    return go(w)


def check():
    cases = Counter()
    tests = [p for n in range(4) for p in plans(n)]
    for w in terms(2):
        z = run(w, "default")
        for plan in tests:
            x = run(w, plan)
            if x is None:
                cases["blank"] += 1
                continue
            assert z is not None and len(z) <= len(x)
            if len(z) == len(x):
                assert [op for op, _ in z] == [op for op, _ in x]
                cases["tie"] += 1
            else:
                # Two distinct paths retain the first head of W I I.
                assert len({p for op, p in x if op == z[0][0]}) >= 2
                cases["strict"] += 1
    assert min(cases[name] for name in ("tie", "strict", "blank")) > 0
    print(len(tests), "plans,", sum(cases.values()), "pairs,", dict(cases))


if __name__ == "__main__":
    check()
