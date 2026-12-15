"""A typed lambda syntax and a head reducer for checking the new equations."""
from functools import lru_cache

O = "o"


def arrow(*types):
    ty = types[-1]
    for domain in reversed(types[:-1]):
        ty = (domain, ty)
    return ty


@lru_cache(None)
def order(ty):
    return 1 if ty == O else max(1 + order(ty[0]), order(ty[1]))


class Term:
    __slots__ = "ty", "op", "left", "right", "free", "maximum", "size"

    def __init__(self, ty, op, left, right):
        self.ty = ty
        self.op = op
        self.left = left
        self.right = right
        if op == "v":
            self.free = frozenset((self,))
            self.maximum = order(ty)
            self.size = 1
        elif op == "l":
            self.free = right.free - {left}
            self.maximum = max(order(ty), right.maximum)
            self.size = 1 + right.size
        else:
            assert op == "@"
            self.free = left.free | right.free
            self.maximum = max(left.maximum, right.maximum, order(ty))
            self.size = 1 + left.size + right.size

    def __call__(self, *args):
        term = self
        for x in args:
            assert term.ty != O and term.ty[0] == x.ty
            term = Term(term.ty[1], "@", term, x)
        return term


def var(ty):
    return Term(ty, "v", None, None)


def abstract(name, body):
    assert name.op == "v"
    return Term(arrow(name.ty, body.ty), "l", name, body)


def lam(types, body):
    names = [var(ty) for ty in types]
    result = body(*names)
    for name in reversed(names):
        result = abstract(name, result)
    return result


D = arrow(O, O)
B = arrow(O, O, O)
C = arrow(D, D)
I = lam([O], lambda z: z)
L = lam([O, O], lambda l, r: l)
R = lam([O, O], lambda l, r: r)
TWO = lam([D, O], lambda f, x: f(f(x)))
MUL = lam([C, C, D], lambda a, b, f: a(b(f)))


def K(v):
    return lam([O], lambda _: v)


def number(term, unknown, answer, cutoff=None):
    """Head reduction on closures. A rigid end cannot be a numeral.

    With an explicit cutoff, returning the cutoff means at least that
    many ticks, including when a rigid end comes after the prefix.
    """
    assert term.ty == C and answer.ty == unknown.ty
    f, x = var(D), var(O)
    t, env = term, {unknown: (answer, {})}
    stack = [(x, {}), (f, {})]
    count = 0
    while True:
        if t.op == "@":
            stack.append((t.right, env))
            t = t.left
        elif t.op == "l":
            env = env.copy()
            env[t.left] = stack.pop()
            t = t.right
        elif t in env:
            t, env = env[t]
        elif t is f:
            assert len(stack) == 1
            count += 1
            if cutoff is not None and count == cutoff:
                return count
            t, env = stack.pop()
        elif t is x:
            assert not stack
            return count
        else:
            return None
