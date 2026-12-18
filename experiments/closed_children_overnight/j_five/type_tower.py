"""Print the symbolic bound for J, or run bounded checks with no arguments.

A type is a tuple (B1,...,Bk) for B1 -> ... -> Bk -> o. Thus o is ().
Counts only. The tests do not decide matching or verify diagram coverage.
Run with Python 3.9+ and -B.
"""
from functools import lru_cache
from itertools import product
from math import prod
import re
import sys

PRE = (16, 48, 48, 16, 48, 48, 16)
STEP = (16, 32, 4, 40)
INITIAL, PER_VERTEX, FINAL = 256, 128, 32


def parse(text):
    # Frames let a very long right-hand spine or nested parentheses be read
    # without recursion. Only the binder tree is stored.
    terms, frames, need_atom = [], [], True
    for t in re.findall(r"->|[^\s]", text):
        if need_atom and t == "(":
            frames.append(terms)
            terms = []
        elif need_atom and t == "o":
            terms.append(())
            need_atom = False
        elif not need_atom and t in ("->", "→"):
            need_atom = True
        elif not need_atom and t == ")" and frames:
            arg = tuple(terms[:-1]) + terms[-1]
            terms = frames.pop()
            terms.append(arg)
        else:
            raise ValueError("unexpected token " + t)
    if need_atom or frames:
        raise ValueError("unfinished type")
    return tuple(terms[:-1]) + terms[-1]


def shape(a):
    stack, atoms, order = [(a, 1)], 0, 0
    while stack:
        t, depth = stack.pop()
        order = max(order, depth)
        atoms += 1
        stack.extend((s, depth+1) for s in t)
    return order, 2*atoms-1


def bounds(a):
    order, size = shape(a)
    if order > 5:
        raise ValueError("order exceeds five")
    m, branch = len(a), 1
    for head in a:
        tag = (max(1, len(head))-1).bit_length()
        fresh, max_fields = 0, 0
        for callback in head:
            arities = [len(slot) for slot in callback]
            assert all(all(t == () for t in slot) for slot in callback)
            fields = sum(max(1, (s-1).bit_length()) for s in arities)
            max_fields = max(max_fields, fields)
            quiet = prod(s+1 for s in arities)
            fresh += sum(quiet//(s+1) for s in arities)
        m = max(m, tag+max_fields)
        branch = max(branch, 1+fresh)
    return order, size, 1+m, branch, 64+size


def show(a):
    order, size, m, branch, x = bounds(a)
    print(f"order {order}, size {size}, packed slots {m}, M {branch}")
    print(f"proposed budget t_h({x}), h = t_{INITIAL+1}({x})")
    print("t_0(x) = x, t_(i+1)(x) = 2^t_i(x)")


def fresh_tuples(head):
    # Enumerate the choices miss, projections, hit, then require one hit.
    for i, callback in enumerate(head):
        for test in product(*(range(-1, len(slot)+1) for slot in callback)):
            if test.count(-1) == 1:
                yield i, test


@lru_cache(None)
def types(n):
    # Enumerate the grammar by binary arrow count. Keep a separate order
    # calculation and text to check the parser and the tree size.
    if n == 0:
        return (((), 1, "o"),)
    return tuple(((a,)+b, max(oa+1, ob), "("+sa+" → "+sb+")")
                 for i in range(n)
                 for a, oa, sa in types(i)
                 for b, ob, sb in types(n-1-i))


def check_types():
    count = omitted = fresh = 0
    for n in range(9):
        for a, order, s in types(n):
            assert parse(s) == parse(s.replace("→", "->")) == a
            assert shape(a) == (order, 2*n+1)
            if order > 5:
                try:
                    bounds(a)
                except ValueError:
                    omitted += 1
                    continue
                raise AssertionError("order accepted")
            got, size, m, branch, x = bounds(a)
            answers = [list(fresh_tuples(h)) for h in a]
            assert got == order and size == 2*n+1 and x == 65+2*n
            assert branch == 1+max(map(len, answers), default=0)
            assert 1+len(a) <= m <= size+1
            count += 1
            fresh += sum(map(len, answers))
    assert count+omitted == 2056
    for bad in ("", "oo", "o o", "(o", "o)", "()", "o->", "->o", "o(o)", "x"):
        try:
            parse(bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    assert bounds(parse("o -> o -> o")) == (2, 5, 3, 1, 69)
    assert bounds(parse("((o -> o) -> o) -> o")) == (4, 7, 2, 2, 71)
    print("types", count, "above five", omitted, "fresh tests", fresh)


def reset_paths(n, h):
    """Find longest paths of parameter increases in the dependency graphs.

    Keep all lexicographic and dimension drops. Suppress a decrease of the
    signature counter alone. It changes neither the region bound nor which
    smaller dimensions and reader pairs are available. A jump to any smaller
    dimension is counted at its maximum argument.
    """
    @lru_cache(None)
    def central(k, f, ends):
        if k <= 1:
            return 0
        options = [central(k, g, t) for g in range(k, f+1)
                   for t in range(g+1) if (g, t) < (f, ends)]
        options.extend(central(i, n, n) for i in range(1, k))
        return 1+max(options)

    @lru_cache(None)
    def entrance(k, j):
        if k <= 1 or j == 0:
            return 0
        return 1+max([entrance(k, j-1)]+[entrance(i, h) for i in range(1, k)])

    result = entrance(n, h), central(n, n, n)
    entrance.cache_clear()
    central.cache_clear()
    return result


def arithmetic():
    assert sum(PRE) == 240 <= INITIAL
    assert sum(STEP) == 92 <= PER_VERTEX
    trials = 0
    for n in range(1, 11):
        for h in (0, 1, 4, 11):
            inc, resets = reset_paths(n, h)
            assert inc == (n-1)*h <= (n+1)*(h+1)
            # Visit every pair at a dimension, then use its last increase
            # to restart at the next smaller dimension.
            assert resets == sum(f+1 for k in range(2, n+1) for f in range(k, n+1))
            assert resets <= (n+1)**3+n+1
            trials += 1
    print("reset graphs", trials)
    checks = 0
    for b in (64, 65, 93, 255, 256, 512, 4096):
        K = b**64
        # Compare via integer upper bounds on the logarithms. No actual
        # value of a tower with a variable number of levels is allocated.
        assert K*(2*b+2).bit_length() < 2**(2*b.bit_length()*64)
        assert 2*b.bit_length()*64 < 2**b
        assert K*K.bit_length()+K.bit_length().bit_length() <= b**68
        assert 68*b.bit_length() <= 2**b
        assert (b+1)**2+(b+1)**3+b+2 < K
        assert INITIAL+PER_VERTEX*b+FINAL <= 2**b
        for z in (b, b+1, b**2, 2*b**3):
            # Worst starting n, a, d, a0 all b. Use a much smaller
            # exponent than K for the direct comparisons.
            signatures = b*(z+1)**b
            increase = z+(b+5)*signatures
            labels = (1+z**4)**b
            stretch = labels*(labels**2+1)
            assert z+b+2 <= increase <= z**(4*b)
            assert labels <= z**(5*b)
            assert z+stretch*(b**4+2) <= z**(20*b)
            assert 20*b < K
            checks += 1
    print("arithmetic trials", checks, "initial levels", sum(PRE),
          "levels per vertex", sum(STEP))


def main():
    if len(sys.argv) > 1:
        try:
            show(parse(" ".join(sys.argv[1:])))
        except ValueError as exc:
            raise SystemExit(str(exc)) from None
        return
    if not __debug__:
        raise RuntimeError('run without -O')
    check_types()
    arithmetic()
    example = parse("(("+"(o -> o -> o) -> "*4+"o) -> o) -> o")
    assert bounds(example) == (5, 29, 5, 109, 93)
    assert len(list(fresh_tuples(example[0]))) == 108
    show(example)


if __name__ == "__main__":
    main()
