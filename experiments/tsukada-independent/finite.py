"""Independent decoder, type checker and lazy evaluator for the emitted examples."""
import functools
import itertools
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("run without -O")
sys.setrecursionlimit(12000)


def decode(line):
    # A run of n ones followed by zero means node (n=0) or leaf n-1.
    assert line.endswith("0") and set(line) == set("01")
    stack = []
    for run in reversed(line[:-1].split("0")):
        stack.append(len(run) - 1 if run else (stack.pop(), stack.pop()))
    assert len(stack) == 1
    return stack.pop()


def order(t):
    return 1 if t == 0 else max(order(t[0]) + 1, order(t[1]))


def arrow(ts):
    return functools.reduce(lambda b, a: (a, b), reversed(ts), 0)


D = arrow([0] * 3)
U = (0, 0)
R = arrow([D] + [U] * 4)
A = arrow([D, R])
one = (3, (2, 1))


def infer(t, ctx):
    if isinstance(t, int):
        return {1: 0, 2: U, 5: arrow([0, 0])}[t]
    tag, rest = t
    if tag == 0:
        return ctx[rest]
    a, b = rest
    if tag == 4:
        return (a, infer(b, (a,) + ctx))
    assert tag == 3
    source, result = infer(a, ctx)
    assert source == infer(b, ctx)
    return result


def evaluate(t, env):
    if t == 1:
        return 0
    if t == 2:
        return lambda x: 1 + x()
    if t == 5:
        return lambda x: lambda y: (x(), y())
    tag, rest = t
    if tag == 0:
        return env[rest]()
    a, b = rest
    if tag == 4:
        return lambda x: evaluate(b, (x,) + env)
    assert tag == 3
    return evaluate(a, env)(functools.cache(lambda: evaluate(b, env)))


def app(f, *xs):
    return functools.reduce(lambda t, x: (3, (t, x)), xs, f)


def pair(x, y):
    return app(5, x, y)


def lam(params, f, scope=()):
    if not params:
        return f(scope)
    (key, typ), *tail = params
    return (4, (typ, lam(tail, f, (key,) + scope)))


def witness(m, labels, visit, repeat=False):
    # Build with named variables and resolve to indices by lexical lookup.
    def body(i, scope):
        var = lambda name: (0, scope.index(name))
        state = var(("state", i))
        if i < len(labels):
            args = [(("state", i + 1), D)] + [((i, j), U) for j in range(4)]
            return app(var(labels[i]), state, lam(args, lambda ctx: body(i + 1, ctx), scope))
        physical = list(range(i))
        channels = []
        for j, path in enumerate([physical, visit, visit, physical]):
            if repeat:
                path = path + path
            def word(ctx):
                x = (0, 0)
                for h in reversed(path):
                    x = app((0, ctx.index((h, j))), x)
                return x
            channels.append(lam([("z", 0)], word, scope))
        return app(var("reader"), state, *channels)
    args = [(("state", 0), D)] + [(j, A) for j in range(m)] + [("reader", R)]
    return lam(args, lambda ctx: body(0, ctx))


def inspect(table, lines):
    d = 2 * sum(len(u) + len(v) for u, v in table)
    m = 3 + d
    unknown, items = decode(next(lines))
    assert unknown == arrow([D] + [A] * m + [R]) and order(unknown) == 5
    rows = []
    while items != 0:
        (lhs, rhs), items = items
        assert infer(lhs, (unknown,)) == infer(rhs, ()) == 0
        assert rhs == (one if rows else 1)
        head = lhs
        for typ in [R] + [A] * m + [D]:
            tag, (head, arg) = head
            assert tag == 3 and infer(arg, ()) == typ
        assert head == (0, 0)
        rows.append((lhs, rhs))
    assert len(rows) == 42 + d - len(table)
    # Independently repack every row and compare both sides as complete trees.
    ctx, (result, (left, right)) = decode(next(lines))
    assert ctx == (unknown, 0) and result == 0
    l = r = 1
    for x, y in reversed(rows):
        l, r = pair(pair(x, y), l), pair(pair(y, y), r)
    assert (left, right) == (l, r)
    assert infer(left, (unknown,)) == infer(right, ()) == 0
    print(table, "arity", m + 2, "rows", len(rows))

    def failed(term):
        assert infer(term, ()) == unknown
        env = (lambda: evaluate(term, ()),)
        bad = [i for i, (x, y) in enumerate(rows, 1) if evaluate(x, env) != evaluate(y, ())]
        assert (evaluate(left, env) == evaluate(right, ())) == (not bad)
        return bad
    return m, failed


def check(fixture):
    lines = iter(Path(fixture).read_text().splitlines())
    for table in [[], [("0", "0")], [("0", "1")], [("0", "00")],
                  [("0", "01"), ("10", "0")], [("1", "1"), ("1", "1")]]:
        m, failed = inspect(table, lines)
        if not table:
            params = list(enumerate([D] + [A] * m + [R]))
            assert failed(lam(params, lambda _: one)) == [1]
            continue
        if table == [("0", "00")]:
            continue
        if len(table) == 1:
            labels = [2, 0, 3, 4, 5, 6]
            visit = [0, 2, 4, 1, 3, 5]
            if table[0][1] == "1":
                assert failed(witness(m, labels, visit)) == [43]
                continue
            assert not failed(witness(m, labels, visit))
            assert not failed(witness(m, labels, visit, True))
            wrong = failed(witness(m, labels, visit[::-1]))
            print("reverse visit rejected at", wrong)
            assert 33 in wrong
            # All permutations, not just the interleaving chosen by the compiler.
            good = [v for v in itertools.permutations(range(6))
                    if not failed(witness(m, labels, v))]
            expected = {(0, a, b, 1, x, y) for a, b in [(2, 4), (4, 2)]
                        for x, y in [(3, 5), (5, 3)]}
            assert set(good) == expected
            print("visits passing", len(good), "/ 720")
        else:
            # Follow tile indices [0,1] for the paper and [1,0,1] for duplicate tiles.
            ids = [0, 1] if table[0][0] == "0" else [1, 0, 1]
            words = ["".join(table[i][k] for i in ids) for k in (0, 1)]
            assert words[0] == words[1]
            labels = [a for bit in words[0] for a in (2, int(bit))]
            n = len(labels)
            tracks = [[], []]
            for i in ids:
                j = 3 + 2 * sum(len(u) + len(v) for u, v in table[:i])
                for k, w in enumerate(table[i]):
                    for _ in range(2 * len(w)):
                        tracks[k].append(len(labels))
                        labels.append(j)
                        j += 1
            visit = [x for triple in zip(range(n), *tracks) for x in triple]
            assert not failed(witness(m, labels, visit))
    assert next(lines, None) is None
    print("finite checks PASS")


if __name__ == "__main__":
    check(sys.argv[1])
