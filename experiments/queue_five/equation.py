"""Print the order-five queue equation as checked unshared lambda syntax.

No evaluator rules for the operations. Every occurrence expands to a
lambda term, including all four child calls in a selected binding.
"""
from dataclasses import dataclass
from itertools import permutations, product

from stlc import B, C, D, I, K, L, MUL, O, R, TWO, arrow, lam, number, order, var

FIELD = (D,) * 4
A, G, DELIM, SCORE = range(4)
SLOT = range(4)
BITS = (0, 1)
EDGE = tuple(product("+-", BITS))
AGGREGATES = ("all", "state", "data")


@dataclass(frozen=True)
class Machine:
    table: tuple  # put 0, put 1, get 0, get 1
    final: tuple
    start: int = 0

    def step(self, q, op, bit):
        return self.table[q][EDGE.index((op, bit))]


@dataclass(frozen=True)
class Instruction:
    state: tuple
    op: str
    bit: int
    request: tuple
    bind: tuple

    def params(self):
        result = FIELD + (B,) * len(self.request)
        if self.op != "=":
            result += (arrow(*self.child(), O),)
        return result

    def child(self):
        return FIELD + (B,) * len(self.bind)


def instructions(machine):
    states = list(product(range(len(machine.table)), BITS, BITS))
    for source in states:
        q, p, r = source
        request = (("state", source),)
        for op, bit in EDGE:
            target = (machine.step(q, op, bit), p ^ (op == "+"), r ^ (op == "-"))
            bind = (("state", target),)
            if op == "+":
                yield Instruction(source, op, bit, request, bind + (("data", (bit, p)),))
            else:
                yield Instruction(source, op, bit, request + (("data", (bit, r)),), bind)
    for source in states:
        if source[0] in machine.final:
            yield Instruction(source, "=", 0, (("state", source),), ())


def schedule(m):
    yield ("spine",)
    for i in SLOT:
        for mode in ("charge", "count", "first", "copy"):
            yield mode, i
    for j, i in permutations(SLOT, 2):
        yield "pair", j, i
    for c, side in product((A, G), BITS):
        yield "path", c, side
    yield ("scope",)
    for choice in AGGREGATES:
        yield "word", choice
    for target in product(range(m), BITS, BITS):
        yield "word", ("state", target)
    for pair in product(BITS, BITS):
        yield "word", ("data", pair)


def selected(choice, colour):
    return choice in ("all", colour[0], colour)


def tag(p):
    return lam((O, O), lambda l, r: p(l))


def binding(choice, labels, h, g, d, s, tags=()):
    if not labels:
        return h(tags, g, d, s)

    def body(p, a, b, c):
        return binding(choice, labels[1:], h, a, b, c, tags + (tag(p),))

    if not selected(choice, labels[0]):
        return body(I, g, d, s)
    before = lam((O,), lambda y: body(s, K(y), K(y), I))
    both = lam((O,), lambda y: body(before, I, K(y), I))
    rest = body(I, I, I, both)
    return body(I if choice == "all" else g, I, K(d(rest)), I)


class Row:
    def __init__(self, test, f, x):
        self.kind, *self.data = test
        self.f, self.x = f, x
        self.bad = f(f(f(x)))
        self.fail = K(self.bad)
        self.unusable = K(self.fail)

    def fields(self, supplied):
        return [supplied.get(i, self.fail) for i in SLOT]

    def op(self, step, args):
        u = args[:4]
        end = step.op == "="
        v = args[4:] if end else args[4:-1]
        f, x, bad = self.f, self.x, self.bad
        kind, data = self.kind, self.data

        def call(slots, tags=None):
            assert not end
            if tags is None:
                tags = (self.unusable,) * len(step.bind)
            return args[-1](*self.fields(slots), *tags)

        def path(y, side=0):
            for t in reversed(v):
                y = t(bad, y) if side else t(y, bad)
            return y

        if kind == "spine":
            return f(x) if end else call({})
        if kind in ("charge", "count", "first", "copy"):
            i, = data
            if end:
                z = u[i](bad if kind == "first" else x)
                return f(z) if kind == "charge" else z
            value = u[i]
            if kind == "first":
                value = K(value(bad))
            elif kind == "copy":
                value = K(call({i: value}))
            return call({i: value})
        if kind == "pair":
            j, i = data
            if end:
                return u[j](u[i](f(x)))
            return call({j: K(call({j: u[j], i: u[i]}))})
        if kind == "path":
            c, side = data
            if end:
                return f(u[c](path(x, side)))
            p = R if side else L
            z = lam((O,), lambda y: u[c](path(y, side)))
            return call({c: z}, (p,) * len(step.bind))
        if kind == "scope":
            if end:
                return u[A](path(f(x)))
            actual = call({A: I}, (L,) * len(step.bind))
            return call({A: K(u[A](path(actual)))})

        assert kind == "word"
        choice, = data
        if end:
            result = u[DELIM](u[SCORE](x))
        else:
            def h(tags, g, d, s):
                return call({A: I, G: g, DELIM: d, SCORE: s}, tags)
            result = binding(choice, step.bind, h, *u[1:])
        for expected, t in reversed(list(zip(step.request, v))):
            if selected(choice, expected):
                result = t(result, result)
        value = u[A](result)
        return value if end else call({A: K(value)})

    def body(self, machine, ops, unknown):
        values = {}
        arguments = []
        for step in ops:
            key = (len(step.request), len(step.bind))
            if self.kind == "word":
                key += tuple(selected(self.data[0], l) for l in step.request + step.bind)
            if key not in values:
                values[key] = lam(step.params(), lambda *args: self.op(step, args))
            arguments.append(values[key])
        entry = unknown(*arguments)
        fields, token = {}, self.unusable
        if self.kind in ("charge", "count", "copy", "first"):
            fields[self.data[0]] = {"charge": I, "count": self.f, "copy": self.f,
                                    "first": K(self.f(self.x))}[self.kind]
        elif self.kind == "pair":
            fields = {self.data[0]: I, self.data[1]: I}
        elif self.kind == "path":
            fields[self.data[0]] = I
            token = R if self.data[1] else L
        elif self.kind == "scope":
            fields[A], token = I, L
        elif self.kind == "word":
            colour = ("state", (machine.start, 0, 0))
            return binding(self.data[0], (colour,),
                           lambda tags, g, d, s: entry(I, g, d, s, *tags),
                           I, I, self.f)
        else:
            assert self.kind == "spine"
        return entry(*self.fields(fields), token)


class Equation:
    def __init__(self, machine):
        self.machine = machine
        self.ops = list(instructions(machine))
        self.params = tuple(arrow(*s.params(), O) for s in self.ops) + FIELD + (B,)
        self.x = var(arrow(*self.params, O))
        self.table = {(s.state, s.op, s.bit): j for j, s in enumerate(self.ops)}
        self.tests = list(schedule(len(machine.table)))
        self.rows = {test: lam((D, O), lambda f, x: Row(test, f, x).body(
            machine, self.ops, self.x)) for test in self.tests}
        left = TWO
        for test in reversed(self.tests):
            row = self.rows[test]
            assert row.ty == C and row.free == {self.x} and row.maximum == 5
            left = MUL(row, left)
        self.left = left
        assert (order(self.x.ty), left.maximum, TWO.maximum) == (5, 5, 3)
        assert left.ty == TWO.ty == C and left.free == {self.x} and not TWO.free

    def failures(self, w):
        for key, term in self.rows.items():
            n = number(term, self.x, w, 2)
            if n != 1:
                yield key, n

    def matches(self, w):
        return number(self.left, self.x, w, 3) == 2

    def program(self, action):
        return lam(self.params, lambda *xs: action(xs[:-5], xs[-5:-1], xs[-1]))

    def witness(self, moves):
        def code(ops, fields, initial):
            def run(state, env, q, queue, j):
                op, bit = moves[j] if j < len(moves) else ("=", 0)
                idx = self.table[(state, op, bit)]
                if op == "=":
                    assert not queue
                    return ops[idx](*env, q)
                data = []
                if op == "-":
                    assert queue and queue[0][0] == bit
                    data = [queue[0][1]]
                dest = self.ops[idx].bind[0][1]

                def child(*fresh):
                    rest = queue + [(bit, fresh[5])] if op == "+" else queue[1:]
                    return run(dest, fresh[:4], fresh[4], rest, j + 1)

                return ops[idx](*env, q, *data, lam(self.ops[idx].child(), child))
            return run((self.machine.start, 0, 0), fields, initial, [], 0)

        term = self.program(code)
        assert term.ty == self.x.ty and term.maximum == 5 and not term.free
        return term
