"""Concrete controls for one_line.md. Standard library, Python 3.9+."""
from itertools import combinations_with_replacement, permutations, product
from typing import NamedTuple


class Block(NamedTuple):
    kind: str             # n neutral, x choice, u A-only
    rows: tuple           # old slot lists per position
    route: tuple          # link indices in order per slot
    links: str            # p plain, k kept, s non-free split, f free split

    def support(self, slot):
        return frozenset(j for j, row in enumerate(self.rows) if slot in row)

    def readers(self, e):
        return frozenset(j for j, row in enumerate(self.rows)
                         if any(e in self.route[s] for s in row))

    def opens(self, kept):
        return frozenset(self.readers(e) for e, a in enumerate(self.links)
                         if a == "p" and self.readers(e) & kept)

    def eligible(self, kept, available):
        if any(a in "sf" and self.readers(e) & kept for e, a in enumerate(self.links)):
            return False
        for k in kept:
            for s in self.rows[k]:
                if self.kind[s] == "x":
                    return False
                if self.kind[s] == "u" and not any(
                        k in r and r <= self.support(s) for r in available):
                    return False
        return True


def distinct(xs):
    return tuple(dict.fromkeys(xs))


def writing(form, triple, i, blocks):
    """Check a raw site, without any thinning or proviso about first visits."""
    common, selector, tail = triple
    assert form in "pksf"
    assert not common or form != "p"
    assert not tail or form != "k"
    assert len(selector) == int(form == "s")
    assert all(blocks[r].kind[s] in "nx" for r, s in common)
    assert all(blocks[r].kind[s] == "x" for r, s in selector)
    word = tuple(common)+tuple(selector)+tuple(tail)
    for r, s in word:
        assert i < r < len(blocks) and 0 <= s < len(blocks[r].kind)
    return word


def witness(blocks, plan, terminal, fillings):
    assert len(terminal) == len(plan) and len(fillings) == len(blocks)
    words = [writing(a, w, -1, blocks) for a, w in zip(plan, terminal)]
    marks = 0
    for i, (b, ws) in enumerate(zip(blocks, fillings)):
        assert len(b.links) == len(ws)
        spelled = [writing(a, w, i, blocks) for a, w in zip(b.links, ws)]
        lists = tuple(distinct(s for r, s in line if r == i) for line in words)
        assert lists == b.rows, (i, lists, b.rows)
        # Expand all copies, including any diagonal uses and repeated letters.
        for j, line in enumerate(words):
            new = []
            for r, s in line:
                if r == i:
                    for e in b.route[s]:
                        new.extend(spelled[e])
                else:
                    new.append((r, s))
            marks += len(line)-sum(r != i for r, _ in line)
            words[j] = tuple(new)
    assert not any(words)
    return marks


def crossed(k):
    """Both directions of any permutation on 2..4 kept readers."""
    kept = frozenset(range(1, k+1))
    plain = frozenset()
    count = marks = 0
    for perm in permutations(range(k)):
        orders = [perm[i:]+perm[:i] for i in range(k)]
        z = Block("n", ((),)+((0,),)*k, ((0,),), "p")
        y = Block("u"*k+"x", ((k,),)+tuple(orders), ((),)*(k+1), "")
        assert z.eligible(kept, plain)
        assert not y.eligible(kept, plain)
        assert y.eligible(kept, z.opens(kept))
        # One private copy per first use on a kept line, not per letter globally.
        n = k*k
        blocks = [z]*n+[y]
        terminal = [((), [(n, k)], [(n, k)])]
        for r in range(k):
            order = [((r*k+i) % n, 0) for i in range(n)]
            terminal.append((order, (), ()))
        fillings = [[((), (), [(n, orders[i//k][i % k])])] for i in range(n)]+[[]]
        marks += witness(blocks, "s"+"k"*k, terminal, fillings)
        count += 1
    return count, marks


def two_fronts():
    # Both calculations need the other open arm for a first-order test.
    a = Block("xu", ((0,), (1,)), ((), ()), "")
    b = Block("xu", ((1,), (0,)), ((), ()), "")
    front = [([(0, 0)], [(0, 0)], [(1, 1), (0, 0)]),
             ([(1, 0)], [(1, 0)], [(1, 0), (0, 1)])]
    return witness([a, b], "ss", front, [[], []])


def payment_copies(k):
    # Resource R={1,2}. Each preparatory copy has a second link, a request
    # at position 0 paid by just one original later x.
    z = Block("nn", ((1,), (0,), (0,)), ((0,), (1,)), "ps")
    p = Block("x", ((0,), (), ()), ((),), "")
    y = Block("u"*k+"x", ((k,), tuple(range(k)), tuple(reversed(range(k)))),
              ((),)*(k+1), "")
    assert z.eligible({1, 2}, set())
    assert y.eligible({1, 2}, z.opens({1, 2}))
    n = 2*k
    blocks = [z]*n+[p, y]
    slots = [*range(k), *reversed(range(k))]
    after = [(n+1, k), (n, 0)]+[(i, 1) for i in reversed(range(n))]
    fronts = [([(n+1, k)], [(n+1, k)], after)]
    fronts += [([((base+l) % n, 0) for l in range(n)], (), ()) for base in (0, k)]
    fills = [[((), (), [(n+1, s)]), ((), [(n, 0)], ())] for s in slots]+[[], []]
    return witness(blocks, "skk", fronts, fills)


# Single tracked position. Every active request has the same label.
# There is always an ordinary (post-front) part too.
X = Block("xu", ((1, 0),), ((), ()), "")
GOOD = Block("n", ((0,),), ((0, 1),), "ps")
BAD = Block("n", ((0,),), ((1, 0),), "ps")


def injects(a, b):
    if a.count("Q") != b.count("Q"):
        return False
    it = iter(b)
    return all(c in it for c in a)


def successors(state, b):
    word, debt = state
    marks = [i for i, c in enumerate(word) if c != "Q"]
    row, = b.rows
    for k in range(len(row)+1):
        for places in combinations_with_replacement(marks, k):
            probes = tuple(zip(places, row[:k]))
            if any(word[p] == "N" and b.kind[s] == "u" for p, s in probes):
                continue
            early = any(b.kind[s] == "x" and p < word.find("Q") for p, s in probes)
            old = debt and not any(b.kind[s] == "x" for s in row)
            ins, called = "", set()
            for i, c in enumerate(word):
                if c == "Q" and early:
                    continue
                ins += c
                for p, s in probes:
                    if p != i:
                        continue
                    for e in b.route[s]:
                        if e not in called:
                            mode = b.links[e]
                            ins += {"p": "A", "k": "N", "f": "NA", "s": "NQA"}[mode]
                            called.add(e)
                    ins += c
            new = any(a == "s" and e not in called and b.readers(e)
                      for e, a in enumerate(b.links))
            if "Q" in ins:
                first, rest = ins.split("Q", 1)
                ins = first+"Q"+rest.replace("Q", "")
            yield ins, old or new


def words(limit):
    for k in range(limit+1):
        for w in product("NA", repeat=k):
            w = "".join(w)
            yield w
            for i in range(len(w)+1):
                yield w[:i]+"Q"+w[i:]


def covered(state, basis):
    w, d = state
    return any(z == d and injects(x, w) for x, z in basis)


def backwards(blocks):
    basis = [("", False)]
    size = max(len(b.rows[0]) for b in blocks)
    for i in range(12):  # local regression guard only, never a negative answer
        limit = max(len(w.replace("Q", "")) for w, _ in basis)+size
        assert limit <= 7
        more = []
        for state in product(words(limit), (False, True)):
            if covered(state, basis+more):
                continue
            if any(covered(t, basis) for b in blocks for t in successors(state, b)):
                more.append(state)
        if not more:
            return covered(("NQ", False), basis), i, basis
        basis = [s for s in basis if not covered(s, more)]+more
    raise RuntimeError("regression guard exceeded")


def scalar():
    assert next(iter(t for t in successors(("NQ", False), GOOD)
                     if "A" in t[0])) == ("NANQAN", False)
    assert backwards([GOOD, X])[0]
    cert = [([(0, 0)], [(1, 0)], [(1, 1), (1, 0), (0, 0)])]
    raw = [[((), (), [(1, 1)]), ([(1, 0)], [(1, 0)], ())], []]
    assert witness([GOOD, X], "s", cert, raw) > 0
    try:
        witness([BAD, X], "s", cert, raw)
    except AssertionError as err:
        assert err.args[0] == (1, ((0, 1),), ((1, 0),))
    else:
        raise AssertionError("reversed reading unexpectedly worked")
    assert not backwards([BAD, X])[0]
    suite = [X, GOOD, BAD, Block("n", ((0,),), ((0,),), "p"),
             Block("n", ((0,),), ((0,),), "k"),
             Block("x", ((0,),), ((0,),), "s"),
             Block("u", ((0,),), ((0, 0),), "s"),
             Block("nu", ((0, 1),), ((1, 0), (0, 1)), "ps")]
    # Every old step into a target survives inserting an extra unused gap.
    checks = 0
    for b, w, d in product(suite, words(2), (False, True)):
        src = set(successors((w, d), b))
        for i, a in product(range(len(w)+1), "NA"):
            dst = set(successors((w[:i]+a+w[i:], d), b))
            for t in src:
                assert any(covered(u, [t]) for u in dst)
                checks += 1
    # Compare bounded starts with one more inverse step at the fixed point.
    fixed = 0
    for blocks in product(suite, repeat=2):
        _, _, basis = backwards(blocks)
        for w, d in product(words(2), (False, True)):
            end = "Q" not in w and not d
            ok = end or any(covered(t, basis) for b in blocks for t in successors((w, d), b))
            assert covered((w, d), basis) == ok
            fixed += 1
    assert (checks, fixed) == (6840, 3072)
    return checks, fixed


if __name__ == "__main__":
    print("crossed", [crossed(k) for k in (2, 3, 4)])
    print("two fronts", two_fronts())
    print("shared payment", [payment_copies(k) for k in range(2, 7)])
    print("monotonicity and fixed point", scalar())
