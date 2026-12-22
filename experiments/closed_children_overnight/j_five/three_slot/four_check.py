"""Short encoder with four slots. Use Python 3.12 without -O.
Check all codes, then closed realizations at s = 1, 2 and 3.
No assumption on arbitrary answer forms is tested by this script.
"""
import sys

import three_slot as T
from both_codes import addresses, capacity
from lists_prepare import replace


def open_recovery(m):
    n = capacity(m)
    book = T.book(m)
    assert n == len(book)
    _, paths = addresses(m)
    short = [p for p in paths if len(p) <= m - 2]
    assert len({tuple(c[p] for p in short) for c in book}) == n
    names = [T.Term(T.U, "var") for _ in range(n)]
    z, h = T.Term(T.o, "var"), T.Term(T.U[0], "var")
    enc = replace(T.encoder(m, names), {T.b: z})
    T.validate(enc, set(names) | {z})
    for name, code in zip(names, book, strict=True):
        cb = T.lam([T.P]*m, lambda *fs: T.recover(m, fs, code, lambda xy: h(*xy), z))
        lhs, rhs = [T.close([*names, h, z], t) for t in (enc(cb), name(h))]
        T.validate(lhs, set())
        assert T.normal(lhs) == T.normal(rhs)
    print(m, "slots,", n, "codes,", len(short), "short questions, open recovery OK")


def closed_checks(m, s):
    model = T.Tail(s)
    book = T.book(m)

    def construct(y, spare):
        def read(v, fields):
            if v is None:
                return spare
            (idx, j), left, right = v
            return fields[idx][j](read(left, fields), read(right, fields))

        def ask(idx, fields):
            if idx == len(model.names):
                return read(model.tree, fields)
            code = book[model.names[idx]]
            return y(T.lam([T.P]*m, lambda *vs: T.recover(
                m, vs, code, lambda pair: ask(idx+1, fields+(pair,)), spare)))

        return ask(0, ())

    ans = T.lam([T.ty(m), T.o], construct)
    T.validate(ans, set())
    assert T.order(ans.ty) == 5 and T.cost(ans) == len(model.names)
    goal = T.normal(T.row(T.g(T.I), 0))
    normalize = T.extended_normal()
    rows = {spec for _, spec, _, _ in model.rows()}
    for spec in sorted(rows, key=repr):
        request = T.encoder(m, [T.supply(t) for t in spec])
        T.validate(request, {T.b, T.g})
        assert T.order(request.ty) == 4
        term = T.row(ans(request, T.b), 0)
        assert T.iterative(term, 10_000_000) and normalize(term) == goal, spec
    assert len(rows) == (14, 89, 752)[s-1]
    print(m, "slots,", s, "names,", len(rows), "typed rows,", len(model.names), "positions")


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(5000)
    open_recovery(4)
    for count in range(1, 4):
        T.checks.clear()
        closed_checks(4, count)
