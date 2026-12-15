"""Decode the public code emitted by Lean and compare entire open rows.

Use verify.py --examples in research/queue_five to supply the six
binary words. No Lean syntax objects, metadata or proof values cross
this boundary. Only the names of the examples select the Python inputs.
"""
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
from sys import argv

from adversary import EMPTY, ONE, PAIR, UNREACHABLE, WRONG, chain, raw
from equation import Equation, Machine
from stlc import C, MUL, O, TWO, abstract, arrow, number, order, var

NONZERO = Machine(UNREACHABLE.table, UNREACHABLE.final, 1)
MACHINES = {
    "empty": EMPTY, "immediate": ONE, "unreachable": UNREACHABLE,
    "nonzero": NONZERO, "wrong": WRONG, "pair": PAIR,
}


class Decode:
    def __init__(self, word):
        self.word, self.index = word, 0

    def bit(self):
        n = self.word[self.index]
        self.index += 1
        assert n in (48, 49), (self.index, n)
        return n == 49

    def nat(self):
        value = 0
        while self.bit():
            assert not self.bit()
            value += 1
        return value

    def ty(self):
        assert self.bit()
        if self.word[self.index] == 48:
            assert not self.bit()
            assert self.nat() == 0  # every atom, including inside an abstraction
            return O
        return arrow(self.ty(), self.ty())

    def term(self, names):
        assert self.bit()
        kind = self.nat()
        if kind == 0:
            return names[self.nat()]
        assert kind in (2, 3), ("constant or unknown constructor", kind, self.index)
        assert self.bit()
        if kind == 2:
            fn = self.term(names)
            return fn(self.term(names))
        binder = var(self.ty())
        return abstract(binder, self.term(names + [binder]))

    def problem(self):
        assert self.bit() and self.bit()
        x = var(self.ty())
        assert not self.bit()  # exactly one unknown
        assert self.bit() and self.ty() == C
        assert self.bit()
        left, right = self.term([x]), self.term([])
        assert self.index == len(self.word)
        assert (order(x.ty), left.maximum, right.maximum) == (5, 5, 3)
        assert left.free == {x} and not right.free and left.ty == right.ty == C
        return x, left, right


def normal(term, names, depth):
    """Beta-normal form, as a stream with canonical binder levels.

    A pending argument is a closure. The environment maps variables
    to closures or levels. No eta law or finite semantic model is used.
    """
    args = []
    while True:
        if term.op == "@":
            args.append((term.right, names))
            term = term.left
        elif term.op == "l":
            names = names.copy()
            if args:
                names[term.left] = args.pop()
            else:
                yield "lam", term.left.ty
                names[term.left] = depth
                depth += 1
            term = term.right
        else:
            binding = names[term]
            if isinstance(binding, int):
                yield "variable", binding, len(args)
                for arg, env in reversed(args):
                    yield from normal(arg, env, depth)
                return
            term, names = binding


def syntax(t, levels=None):
    """Raw named syntax modulo alpha on closed subterms."""
    if levels is None:
        levels = {}
    if t.op == "v":
        return levels[t]
    if t.op == "l":
        env = levels.copy()
        env[t.left] = len(env)
        return "lam", t.left.ty, syntax(t.right, env)
    return "app", syntax(t.left, levels), syntax(t.right, levels)


def occurrences(t, x):
    if t.op == "v":
        return int(t is x)
    return occurrences(t.right, x) + (0 if t.op == "l" else occurrences(t.left, x))


def compare(name, word):
    machine = MACHINES[name]
    e = Equation(machine)
    x, left, right = Decode(word).problem()
    assert x.ty == e.x.ty and syntax(right) == syntax(TWO)
    rest = left
    tokens = 0
    emitted = []
    for key, reference in e.rows.items():
        assert rest.op == rest.left.op == "@"
        assert syntax(rest.left.left) == syntax(MUL)
        row, rest = rest.left.right, rest.right
        assert row.ty == C and row.free == {x} and occurrences(row, x) == 1
        emitted.append(row)
        got, want = normal(row, {x: 0}, 1), normal(reference, {e.x: 0}, 1)
        for j, (a, b) in enumerate(zip_longest(got, want)):
            assert a == b, (name, key, j, a, b)
            tokens += 1
    assert len(emitted) == 41 + 4 * len(machine.table)
    assert syntax(rest) == syntax(TWO)
    if name == "empty":
        witness = e.program(lambda *_: var(O))
    elif name == "unreachable":
        witness = raw(e, [((1, 0, 0), "=", 0)])
    elif name == "wrong":
        witness = raw(e, chain(after=1, finish=2, take=0))
    else:
        witness = e.witness([("+", 1), ("-", 1)] if name == "pair" else [])
    yes = name in ("immediate", "nonzero", "pair")
    assert (number(left, x, witness, 3) == 2) == yes
    assert (all(number(r, x, witness, 2) == 1 for r in emitted)) == yes
    print(name, len(word), len(emitted), tokens, sha256(word).hexdigest(), "PASS", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    files = [Path(arg) for arg in argv[1:]]
    assert files and len(set(f.stem for f in files)) == len(files)
    for path in files:
        compare(path.stem, path.read_bytes())
