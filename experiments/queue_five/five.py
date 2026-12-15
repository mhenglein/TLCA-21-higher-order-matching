"""A spurious order-five solution on the empty board, checked as typed terms."""
from dataclasses import dataclass
from functools import lru_cache

from baseline import rows

O = "o"


def arrow(arg, *rest):
    return (arg, arrow(*rest)) if rest else arg


@lru_cache(None)
def order(ty):
    return 1 if ty == O else max(order(ty[0]) + 1, order(ty[1]))


D = arrow(O, O, O)
U = arrow(O, O)
C = arrow(U, U)
TAG = (D,) * 3  # A block of arguments, no product types.
K = arrow(*TAG, *TAG, C)
H = arrow(*TAG, C)
V = arrow(*TAG, *TAG, K, C)
PARAMS = TAG + TAG + (H, V, V, V, C)
Y = arrow(*PARAMS, C)


@dataclass(frozen=True)
class Term:
    ty: object
    maximum: int
    free: frozenset
    run: object

    def __call__(self, *args):
        term = self
        for arg in args:
            term = app(term, arg)
        return term


def variable(ty, name):
    return Term(ty, order(ty), frozenset([name]), lambda env: env[name])


def app(f, v):
    assert f.ty != O and f.ty[0] == v.ty
    return Term(f.ty[1], max(f.maximum, v.maximum, order(f.ty[1])), f.free | v.free,
                lambda env: f.run(env)(v.run(env)))


def bind(ty, body):
    name = object()
    b = body(variable(ty, name))
    result = arrow(ty, b.ty)
    return Term(result, max(order(result), b.maximum), b.free - {name},
                lambda env: lambda value: b.run({**env, name: value}))


def block(types, body, args=()):
    if not types:
        return body(*args)
    return bind(types[0], lambda v: block(types[1:], body, args + (v,)))


# All term construction goes through variables, application and abstraction.
one = bind(U, lambda f: bind(O, lambda x: f(x)))
two = bind(U, lambda f: bind(O, lambda x: f(f(x))))
mul = block((C, C, U), lambda a, b, f: a(b(f)))
bits = (block((O, O), lambda x, y: y), block((O, O), lambda x, y: x))
forward = block(TAG + TAG + (K,), lambda *xs: xs[-1](*xs[:6]))
unknown = variable(Y, "X")


def answer(strategy):
    def body(*args):
        stop = args[6](*args[:3])
        n = args[-1]
        if strategy == "identity":
            return n
        if strategy == "stop":
            return stop
        assert strategy == "branch"
        return block((U, O), lambda f, x: args[1](stop(f, x), n(f, x)))
    return block(PARAMS, body)


def second_masks():
    # The given dead board starts both games at colour 0.
    # For MIX and GROUP enumerate the actual second slot independently.
    colours = range(3)
    yield from ({0, 1, 2}, {0, 1, 2}, set(), {0}, {0})
    for _ in colours:
        for j in colours:
            yield {j}
    for c in colours:
        yield {c}
        for _ in colours:
            for j in colours:
                yield {c} if j == c else set(colours) - {c}


def wire(spare, state, effect):
    tags = tuple(bits[i in mask] for mask in (spare, state) for i in range(3))

    def go(n):
        halt = block(TAG, lambda *_: one if effect == "shut" else n)
        return unknown(*tags, halt, forward, forward, forward, n)
    return bind(C, go)


def round_term(kind, w, tail):
    # In this new variant the outer score uses only Church multiplication.
    def use(h):
        m = h(two if kind == "close" else one)
        return mul(mul(m, m), h(tail) if kind == "hit" else tail)
    term = bind(arrow(C, C), use)(w)
    assert term.ty == C and term.free == {"X"}
    # Evaluation only. Once X is closed, each complete suffix is a
    # pure closed numeral. Read it once to avoid duplicating both arms
    # of every selector in the strict Python evaluator.
    def evaluate(env):
        n = term.run(env)(lambda x: x + 1)(0)

        def repeat(f, x):
            for _ in range(n):
                x = f(x)
            return x

        return lambda f: lambda x: repeat(f, x)

    return Term(term.ty, term.maximum, term.free, evaluate)


def count(term, witness):
    assert witness.ty == Y and not witness.free
    assert term.ty == C and term.free == {"X"}
    return term.run({"X": witness.run({})})(lambda x: x + 1)(0)


if __name__ == "__main__":
    assert list(map(order, (D, K, H, V, Y))) == [2, 3, 3, 4, 5]
    assert forward.ty == V
    states = list(second_masks())
    assert len(states) == len(list(rows())) == 44
    trials = [(kind, wire(spare, state, mode))
              for (kind, spare, mode), state in zip(rows(), states)]
    lhs = two
    for kind, w in reversed(trials):
        lhs = round_term(kind, w, lhs)
    for name, fails, exact in [("identity", [0], 8), ("stop", [3, 4], 1), ("branch", [], 2)]:
        witness = answer(name)
        misses = [i for i, (kind, w) in enumerate(trials)
                  if count(round_term(kind, w, two), witness) != 2]
        result = count(lhs, witness)
        assert (misses, result) == (fails, exact)
        assert (lhs.maximum, two.maximum, witness.maximum) == (5, 3, 5)
        print(name, "missed", misses, "exact", result, "orders", lhs.maximum,
              two.maximum, witness.maximum)
