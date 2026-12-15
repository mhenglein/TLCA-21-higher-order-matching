"""Construct the paper's equations from named terms, without the upstream TeX parser."""
from itertools import product
from pathlib import Path
import sys

from finite import A, D, R, U, app, arrow, decode, infer, one


def bind(args, body):
    for x, typ in reversed(args):
        body = ("lambda", x, typ, body)
    return body


def resolve(t, scope=()):
    """Look up the closest binder. Only the unknown X can be external."""
    if isinstance(t, str):
        return (0, scope.index(t))
    if isinstance(t, int):
        assert t in (1, 2)
        return t
    if t[0] == "lambda":
        _, name, typ, body = t
        return (4, (typ, resolve(body, (name,) + scope)))
    tag, (f, x) = t
    assert tag == 3
    return app(resolve(f, scope), resolve(x, scope))


# Pages 8-9. a and c have external codes 1 and 2 respectively.
a, c = 1, 2
channels = "OVUR"
branches = "pqr"


def unary(x, body):
    return bind([(x, 0)], body)


def const(body):
    return unary("_", body)


identity = unary("z", "z")
bottom = const(a)


def selector(body):
    return bind([(x, 0) for x in branches], body)


zero = selector(a)
pi = [selector(x) for x in branches]
switch = [selector(app("k", x, x, x)) for x in branches]


def callback(state="k", slots=None, default=identity):
    slots = slots or {}
    assert set(slots) <= set(channels)
    return app("cb", state, *(slots.get(x, default) for x in channels))


def allocator(*args, **kwargs):
    return bind([("k", D), ("cb", R)], callback(*args, **kwargs))


def reader(body):
    return bind([("k", D)] + [(x, U) for x in channels], body)


def branch(y):
    return unary("z", app("k", "z", y, "z"))


def reenter(target):
    return unary("b", app("k", "b", callback(switch[2], {target: const("b")}), "b"))


def mark(i, value):
    return app("k", *(value if i == j else a for j in range(3)))


# Each yield gives the name, initial state, uniform allocator, reader and goal.
def base():
    # Pages 30-32. shape, scrub, word and ring.
    for bit, v in enumerate((a, one)):
        yield f"shape{bit}", zero, allocator(zero, default=bottom), reader(v), v
    scrub = app(c, app("O", app("V", app("U", app("R", a)))))
    yield "scrub", zero, allocator(zero), reader(scrub), one
    for x in channels:
        yield "word" + x, zero, allocator(zero, {x: identity}, bottom), reader(app(x, one)), one
    for x, y in zip(channels, "VURO"):
        give = unary("z", callback(zero, {y: const("z")}, bottom))
        alloc = allocator(zero, {x: give, y: identity}, bottom)
        yield "ring" + x + y, zero, alloc, reader(app(y, app(x, one))), one

    # Pages 36-37. Terminal state, wrap and coverage.
    st = allocator(default=bottom)
    none = app("k", a, a, a)
    for i, x in enumerate(branches):
        yield f"mark{i}", pi[i], st, reader(mark(i, one)), one
        yield f"rm{i}", pi[i], st, reader(app(c, none)), one
        yield f"hm{i}", selector(app(c, x)), st, reader(none), one
    for i in range(3):
        wrap = allocator("k", {"O": unary("z", mark(i, "z"))}, bottom)
        yield f"wrap{i}1", pi[i], wrap, reader(app("O", one)), one
        yield f"wrap{i}0", pi[i], wrap, reader(app(c, app("O", a))), one
    pay = unary("z", callback(switch[1], {"V": const("z")}, bottom))
    rd = reader(app("k", app(c, app("O", a)), app("V", a), a))
    yield "paid", pi[0], allocator("k", {"O": pay, "V": identity}, bottom), rd, one

    # Pages 39-40. Nonempty, physical order, then both directions of agreement.
    yield "nonempty", pi[0], allocator(slots={"O": const(one)}), reader(app("O", a)), one
    for x in "OR":
        give = unary("x", callback(switch[1], {x: const("x")}))
        alloc = allocator(slots={x: branch(a), "V": give})
        rd = reader(app("k", app("V", one), app(x, a), a))
        yield "sorted" + x, pi[0], alloc, rd, one
    for x, y in ("VU", "UV"):
        give = unary("x", callback(switch[1], {x: const("x"), y: bottom}))
        alloc = allocator(slots={"O": give, x: reenter(y)})
        rd = reader(app("k", app("O", one), app(x, a), app(y, a)))
        yield "sync" + x + y, pi[0], alloc, rd, one


# Pages 23-26. One column of an equation, given membership in the named sets.
def column(kind, *flags):
    if kind == "first":
        inside, = flags
        slots = {"V": const(one if inside else a)}
        rd = app("V", a)
    elif kind == "next":
        inside, allowed, end = flags
        slots = {"O": branch(callback(switch[2]) if allowed else a)}
        if inside:
            slots["V"] = unary("x", callback(switch[1], {"R": const("x")}))
        rd = app("k", app("V", one), app("O", app("R", a) if end else a), app("R", a))
    elif kind == "ord":
        inside, = flags
        give = unary("x", callback(switch[1], {"V": const("x")}))
        slots = {"O": give, "V": branch(a)} if inside else {}
        rd = app("k", app("O", one), app("V", a), a)
    else:
        assert kind in ("ex", "empty")
        wall, inside, sought = flags
        assert not (inside and not wall or wall and sought)
        ex = kind == "ex"
        slots = {}
        if inside:
            saved = {"U": const("x") if ex else bottom, "R": const("x")}
            slots["O"] = unary("x", callback(switch[1], saved))
        if wall:
            slots["V"] = branch(a if ex else callback(switch[0]))
        if sought:
            slots["V"] = reenter("U")
        rd = app("k", app("R", app("O", one)),
                 app("V", a if ex else app("R", a)), app("U", a))
    return pi[0], allocator(slots=slots), reader(rd), one


def patterns():
    for name, width in [("first", 1), ("next", 3), ("ord", 1), ("ex", 3), ("empty", 3)]:
        for bits in product(range(2), repeat=width):
            if name in ("ex", "empty"):
                s, active, test = bits
                if active and not s or s and test:
                    yield None
                    continue
            yield (name, *bits)


def check_columns(filename):
    lines = iter(Path(filename).read_text().splitlines())
    def compare(label, terms):
        actual = tuple(decode(bs) for bs in next(lines).split())
        assert actual == tuple(resolve(t) for t in terms), label
    for name, *terms in base():
        compare(name, terms)
    for profile in patterns():
        if profile is None:
            assert next(lines) == "-"
        else:
            compare(profile, column(*profile))
    assert next(lines, None) is None
    print("32 base rows and 20 local columns identical; 8 invalid cases rejected")


def scheme(table):
    # Pages 42-43. Labels use 0-based numbering, S0 S1 S# then separated offsets.
    source = set(range(3))
    char = dict(enumerate("01#"))
    tracks = (set(), set())
    starts, ends, internal = set(), set(), []
    for upper, lower in table:
        start = len(char)
        starts.add(start)
        for word, track in zip((upper, lower), tracks):
            assert word and set(word) <= set("01")
            for bit in word:
                for letter in ("#", bit):
                    track.add(len(char))
                    char[len(char)] = letter
        ends.add(len(char) - 1)
        internal.extend(("next", {j}, {j + 1}, False) for j in range(start, len(char) - 1))
    conditions = [("first", source), ("next", source, source | starts, False),
                  ("next", ends, starts, True)] + internal
    conditions.extend(("ord", track) for track in tracks)
    conditions.extend(("ex", source, source, track) for track in tracks)
    for s in sorted(source):
        wrong = {i for i in set(char) - source if char[i] != char[s]}
        conditions.append(("empty", source, {s}, wrong))
    return len(char), conditions


def manuscript(table, seen=None):
    m, queries = scheme(table)
    unknown = arrow([D] + [A] * m + [R])
    rows = []
    for name, root, slot, rd, target in base():
        rows.append((name, resolve(app("X", root, *([slot] * m), rd), ("X",)), target))
    assert len(rows) == 32
    for kind, *groups in queries:
        cols = []
        for i in range(m):
            args = (kind, *(g if isinstance(g, bool) else i in g for g in groups))
            if seen is not None:
                seen.add(args)
            cols.append(column(*args))
        root, _, rd, target = cols[0]
        assert all((d, r, v) == (root, rd, target) for d, _, r, v in cols)
        lhs = app("X", root, *(slot for _, slot, _, _ in cols), rd)
        rows.append((kind, resolve(lhs, ("X",)), target))
    for name, left, right in rows:
        assert infer(left, (unknown,)) == infer(right, ()) == 0, name
    return unknown, rows


examples = [[], [("0", "0")], [("0", "1")], [("0", "00")],
            [("0", "01"), ("10", "0")], [("1", "1"), ("1", "1")]]


def check(samples):
    seen = set()
    count = 0
    lines = iter(Path(samples).read_text().splitlines())
    for table in examples:
        expected, rows = manuscript(table, seen)
        actual, tail = decode(next(lines))
        assert actual == expected
        for i, (name, left, right) in enumerate(rows, 1):
            (x, y), tail = tail
            assert (x, y) == (left, right), (table, i, name)
        assert tail == 0
        next(lines)  # Local packing is a separate question, checked by finite.py.
        count += len(rows)
        print(table, len(rows), "rows identical")
    assert next(lines, None) is None
    missing = set(patterns()) - seen - {None}
    assert missing == {("ex", 1, 0, 0), ("next", 1, 1, 1)}
    print(count, "rows;", len(seen), "profiles observed; remaining", sorted(missing))


if __name__ == "__main__":
    check(sys.argv[1])
    check_columns(sys.argv[2])
