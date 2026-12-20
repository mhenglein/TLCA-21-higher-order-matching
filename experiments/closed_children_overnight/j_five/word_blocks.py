"""Two successive scans with a split in the shared written callback.

Use Section 14.4 for both requests and the terminal join. Test where
block identities matter, including a false promise if only local slot
numbers are checked. All printed witnesses use full, undirected slots.
Standard library, Python 3.9+.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations

from choice_words import paired
from first_child import C, TYPES
from replay import G, J, K, lam, normal, o
from rows import P
from support import check_row
from word_roundtrip import (U2, X, arms, bad, dark, edited, equation, first, join,
                            packed, probes, side, supply)

OUT, IN = 0, 1
OUT_0, IN_0, OUT_U, IN_U = (OUT, 0), (IN, 0), (OUT, 2), (IN, 2)
ROWS = tuple(join(i) for i in range(2))


def field_edit(y, b):
    """Keep left at the first field. Its right restart is b. Mode stays binary."""
    def run(n):
        return y(lam([P]*3, lambda d, x, s: n(d, s, lam([o], lambda z: x(z, b)))))
    return lam([C], run)


def double(y, b, main, field=False):
    if field:
        return paired(field_edit(y, b), main, lam(TYPES, lambda *_: b), b, None)
    return paired(edited(y, b), main, side(b), b, None)


def print_term(gap, front, payer, field):
    """Use a single written terminal, irrespective of request or direction."""
    def term(a, b):
        y = packed(a, b)

        def outer(*old):
            def inner(*new):
                blocks = old, new

                def diagonal(word, rest):
                    for v, j in reversed(word):
                        rest = blocks[v][j](*([rest] * (1 if j == 2 else 2)))
                    return rest

                def leaf(e, r, s):
                    v, j = payer
                    split = blocks[v][j](*arms(r, s, b))
                    return diagonal(gap, e(r(b, b), diagonal(front, split)))
                return y(lam([P]*3, leaf))
            return double(y, b, lam(TYPES, inner))
        return double(y, b, lam(TYPES, outer), field)
    out = lam([U2, o], term)
    assert out.ty == X
    return out


def expose(word):
    """Expose the inner placements. Each residual part is a separate outer gap."""
    local, parts = [], [[]]
    for v, j in word:
        if v == IN:
            local.append(j)
            parts.append([])
        else:
            assert v == OUT
            parts[-1].append(j)
    return tuple(local), tuple(map(tuple, parts))


def refill(local, parts):
    assert len(parts) == 1 + len(local)
    out = []
    for k, part in enumerate(parts):
        if k:
            out.append((IN, local[k-1]))
        out.extend((OUT, j) for j in part)
    return tuple(out)


@lru_cache(None)
def field_probe(i, prefix, test=None):
    # The outer mode slot has the very same chosen direction i as the inner x.
    # These calls only use the first binary slot at this scan.
    assert set(prefix) <= {0} and test in (None, 0)

    def run(b, g, z):
        def main(d, s, v):
            def at(t):
                return d(t, b) if i == 0 else d(b, t)
            t = z if test is None else g(lam([o], at))
            return at(t) if prefix else t
        return paired(field_edit(dark(i, b), b), lam(TYPES, main),
                      lam(TYPES, lambda *_: b), b, (i+2, 2, 2))
    return normal(lam([o, G, o], run))[1]


def verdict(gap, front, payer, field, pool=False):
    assert payer in (OUT_0, IN_0)
    for i, (w, u, costs) in enumerate(ROWS):
        # Both first slots have type P and vector (L,R). For pool=True only
        # the comparison to the proposed payer drops the binding call.
        images = {"a": gap, "before": front, "mark": (), "after": ()}

        def letters(seq):
            return tuple(slot for name in seq for slot in images[name])

        def covered(seq):
            return any(s == payer or (pool and s[1] == payer[1]) for s in letters(seq))

        if not covered(w[:w.index("mark")]):
            return "unpaid"
        for track in (u, *(track for pair in costs for track in pair)):
            if "mark" in track and not covered(track):
                return "unpaid"
        assert all(set(letters(l)) <= set(letters(r)) for l, r in costs)
        word, members = first(letters(w)), set(letters(u))
        for block in (IN, OUT):
            pi = tuple(j for v, j in word if v == block)

            def test(prefix, which=None):
                if block == OUT and field:
                    return field_probe(i, prefix, which)
                return probes(i, (i, 0, 0), prefix, which)

            for k in range(len(pi)+1):
                if test(pi[:k]) != (2, ()):  # z, passing with no emission
                    return "probe"
            for v, j in members:
                if v == block and test(pi, j) != (1, ((3, ()),)):  # g I
                    return "probe"
            word = tuple(s for s in word if s[0] != block)
            members = {s for s in members if s[0] != block}
        assert not word and not members
    return "pass"


def verify(answer, success=True):
    for i in (0, 1):
        row = lam([o, G], lambda b, g: answer(supply(i, g), bad(g)))
        check_row(row, success or i == 0)
        # On the bad second request the pure replacement for b is z=bad(g).
        goal = lam([o, G], lambda b, g: g(K(bad(g))) if i and not success else J(g))
        assert normal(row) == normal(goal)
    assert (normal(equation(answer)) == normal(J)) == success


def conflict():
    assert TYPES[0] == P
    assert verdict((IN_0,), (), OUT_0, True) == "unpaid"
    assert verdict((IN_0,), (), OUT_0, True, pool=True) == "pass"
    verify(print_term((IN_0,), (), OUT_0, True), False)
    assert verdict((IN_0,), (), IN_0, True) == "pass"
    verify(print_term((IN_0,), (), IN_0, True))
    # Adding a real copy of the outer letter now exposes the bad direction.
    assert verdict((IN_0,), (OUT_0,), OUT_0, True) == "probe"
    verify(print_term((IN_0,), (OUT_0,), OUT_0, True), False)
    print("local-number control: false pass, corrected payment, failed outer probe")


def both():
    """With two mode edits, use the first binary and the unary of each block."""
    stats = Counter()
    alphabet = OUT_0, IN_0, OUT_U, IN_U
    words = [w for k in range(5) for w in permutations(alphabet, k)]
    words.extend([(IN_U, OUT_0, IN_0, OUT_0, IN_U), (OUT_0, OUT_U, IN_U, OUT_U, OUT_0), (IN_0, IN_0, OUT_0, OUT_0)])
    for gap in words:
        for payer in (OUT_0, IN_0):
            original = print_term(gap, (), payer, False)
            verify(original)
            front = () if payer in gap else (payer,)
            records = expose(gap), expose(front)
            assert verdict(gap, front, payer, False) == "pass"
            # Reconstruct solely from placements, not a separate choice per row.
            back = tuple(refill(*record) for record in records)
            assert back == (gap, front)
            verify(print_term(*back, payer, False))
            stats["round trips"] += 1
            stats["added guard"] += int(bool(front))
            stats["interior outer part"] += int(any(records[0][1][1:-1]))
    assert stats == {"round trips": 136, "added guard": 33, "interior outer part": 34}
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    conflict()
    both()
