"""Numerical path height and bounded tests of sharing at a join.

Without inputs run the checks. With a type, print the height formula.
Optional q and r are assumed upper bounds after packing, not inferred
from any list. Python 3.9+, -B. The full tower is never evaluated.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import comb
from replay import arrow, lam, normal, o, order, S
from type_tower import bounds, parse

P = arrow(o, o, o)
C = arrow(P, P, o, o)


def data(m, q, r):
    # The limits apply to the optional decimal display only.
    if not 1 <= r <= q:
        raise ValueError("require 1 <= r <= q")
    if m > 256 or r > 16 or q.bit_length() > 1024:
        return None
    joins = r+(r-2)*2**(r-1)+1
    factor = 1+3*4**(m+3)
    if q.bit_length()+factor.bit_length()*joins > 4000:
        return None
    columns = q*factor**joins
    height = 288+2048*(joins+1)*(columns+1)
    if height.bit_length() > 4096:
        return None
    return joins, factor, columns, height


def budget(type_text, q=None, r=None):
    order_a, size, m, _, x = bounds(parse(type_text))
    print(f"order {order_a}, size {size}, m = {m}")
    print(f"proposed type budget t_h({x}), h = t_5({15*m+4})")
    print("t_0(x) = x, t_(i+1)(x) = 2^t_i(x)")
    if q is None and r is None:
        return
    if q is None or r is None:
        raise ValueError("supply both --q and --r")
    print("assuming packed counts at most q =", q, "and r =", r)
    row = data(m, q, r)
    if row is None:
        print("B = r + (r-2) 2^(r-1) + 1, c = 1 + 3*4^(m+3)")
        print("path estimate h = 288 + 2048*(B+1)*(1+q*c^B)")
    else:
        print("B, c, columns, path estimate h =", *row)


def reduce_first(word):
    return tuple(dict.fromkeys(word))


def terms(u):
    # One written child at C with a different word after each pair of
    # binary directions. The final parameter is ground.
    def body(f, g, z):
        def left(a, b):
            return g(u[a](z), u[b](z))
        return u[0](f(u[1](left(2, 3)), u[2](left(1, 4))))
    return lam([P, P, o], body)


def decode(t):
    i, args = normal(t)[1]
    letters = []
    while args:
        assert 2 <= i < 8 and len(args) == 1
        letters.append(i-2)
        i, args = args[0]
    assert i in (0, 1)
    return reduce_first(letters), i


def probe(row):
    def actual(b, p, *letters):
        def slot(d):
            return lam([o, o], lambda x, y: {"L": x, "R": y, "D": b, "H": p}[d])
        return terms(letters)(slot(row[0]), slot(row[1]), p if row[2] == "H" else b)
    return decode(lam([o, o]+[S]*6, actual))


def direct(directions):
    def expression(c, tail, letters, length):
        if not length:
            return letters[3](tail)
        i = length-1
        u, v = directions[i]
        first = lam([o, o], lambda x, y:
                    letters[4](expression(c, (x, y)[u], letters, length-1)))
        other = lam([o, o], lambda x, y: letters[2]((x, y)[v]))
        return c(first, other, letters[1](tail))

    t = lam([C, o]+[S]*6, lambda c, z, *u: expression(c, z, u, len(directions)))
    assert order(t.ty) == 4

    def specialize(b, p, *letters):
        return t(terms(letters), b, *letters)
    return decode(lam([o, o]+[S]*6, specialize))


def compile_words(directions, share, stats):
    # Recompute each B or V from a typed probe unless a shared display is
    # available. The actual words at the calls can have different lengths.
    table = {}
    def ask(role, row):
        name = role, tuple(row)
        if not share or name not in table:
            stats["shared" if share else "individual"] += 1
            word, hit = probe(row)
            assert hit == (role == "V")
            if share:
                if role == "B":
                    # One common prefix cut after a strict extension.
                    extension = word+(5,)
                    assert reduce_first(extension) == extension
                    word = extension[:len(word)]
                else:
                    word = word[:-1]  # use a smaller support for a positive test
            table[name] = word
        return table[name]

    out = (3,)
    for u, v in directions:
        arguments = ((4,)+out, (2,), (1,))
        slots = ["D"]*3
        seq = []
        for j, bit in enumerate((u, v, None)):
            old = ask("B", slots)
            seq.extend(old)
            slots[j] = "H"
            mark = ask("V", slots)
            assert set(mark) <= set(old)
            stats["inclusions"] += 1
            seq.extend(arguments[j])
            if bit is not None:
                slots[j] = "LR"[bit]
        out = reduce_first(seq)
    return out, 0


def checks():
    stats = Counter()
    for h in range(1, 5):
        for seq in product(list(product((0, 1), repeat=2)), repeat=h):
            got = direct(seq)
            assert got == compile_words(seq, False, stats)
            assert got == compile_words(seq, True, stats)
            stats["typed nested applications"] += 1
    assert stats["shared"] < stats["individual"]
    print("word tests", dict(stats))

    # A parent direction can matter even if the new tuple is the same.
    # Test specialization of a free older binary by transmitting unaries.
    def at(bit):
        def body(b, p, *u):
            f = lam([o, o], lambda x, y: u[0]((x, y)[bit]))
            return f(u[1](b), u[2](b))
        return decode(lam([o, o]+[S]*6, body))
    assert at(0) == ((0, 1), 0) and at(1) == ((0, 2), 0)
    print("merging two parent directions would lose a word")
    # Ground, unary and binary slots with all of their values.
    tests = 0
    for length in range(1, 6):
        for widths in product((0, 1, 2), repeat=length):
            possible = 1
            for k in widths:
                possible *= k+2
            assert 1+3*possible <= 1+3*4**length
            tests += 1
    assert tests == 363
    print("slot blocks", tests)
    for r in range(1, 13):
        b = r+sum((j-1)*comb(r, j) for j in range(1, r+1))
        assert b == r+(r-2)*2**(r-1)+1
    for m in range(1, 8):
        for q in range(1, 7):
            for r in range(1, q+1):
                b, c, columns, height = data(m, q, r)
                total, here = 1, q  # leaf
                for j in range(b+1):
                    total += 2*here+1  # scans and intervals
                    if j < b:
                        total += 1  # join
                        here *= c
                assert here == columns and total <= 2*(b+1)*(1+columns)
                assert 288+128*8*total <= height
    print("path checks", 7*21)
    budget("(("+"(o -> o -> o) -> "*4+"o) -> o) -> o", 2, 2)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("type", nargs="?")
    parser.add_argument("--q", type=int)
    parser.add_argument("--r", type=int)
    args = parser.parse_args()
    if args.type is not None:
        try:
            budget(args.type, args.q, args.r)
        except ValueError as exc:
            parser.error(str(exc))
    elif args.q is not None or args.r is not None:
        parser.error("pass the type before the packed counts")
    elif __debug__:
        checks()
    else:
        raise RuntimeError("run without -O")
