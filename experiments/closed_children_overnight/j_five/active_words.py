"""First labels per group using full words after the first key at J.

Python 3.9+, standard library. With no inputs run checks on the count
and on physical positions. With n k e a d h a0 r p give a capped count.
The tests do not compute an entrance diagram or decide matching.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import chain, combinations, permutations, product
from math import prod
from random import Random

from first_label_bound import assemble, bound, stretch


def word_bound(n, k, e, a, d, h, a0, r, p, cap):
    if not (1 <= k <= n and 0 <= e <= n and h >= 0
            and min(a, d, a0, r, p) >= 1 and cap >= 2):
        raise ValueError("need 1 <= k <= n, 0 <= e <= n, h >= 0, a,d,a0,r,p >= 1")
    z = min(cap, p*(r+(k-1)*h*(a0+2)))
    counts = {}
    for i in range(k, 1, -1):
        # One top key before applying the one-reading property.
        z = min(cap, z+p*(a+2))
        steps, z = stretch(n, i, e, a, d, z, cap)
        counts[i] = min(cap, 1+steps)
    return assemble(k, a, h, a0, r, counts, cap)


def layouts():
    """A fresh key can be present at most once on each entire word.

    Pick the central pieces explicitly. Compare all exterior placements,
    including absence, with the word product. Age and piece matter.
    """
    stats = Counter()
    for n in range(2, 5):
        for lengths in product((1, 2, 3), repeat=n):
            exterior = [tuple((i, j) for i in range(p) for j in range(1+i % 2))
                        for p in lengths]
            for f in range(2, n+1):
                for s in combinations(range(n), f):
                    choices = [[(i, 0) for i in range(p)] if w in s else [None, *exterior[w]]
                               for w, p in enumerate(lengths)]
                    by_centre = Counter()
                    for point in product(*choices):
                        by_centre[tuple(point[w] for w in s)] += 1
                        stats["layouts"] += 1
                    ext = [w for w in range(n) if w not in s]
                    wanted = prod(1+len(exterior[w]) for w in ext)
                    assert set(by_centre.values()) == {wanted}
                    stats["centres"] += len(by_centre)
                    per_piece = prod(2+(lengths[w] > 1) for w in ext)
                    stats["one piece too few"] += wanted > per_piece
    assert stats["one piece too few"]
    print("exterior regions", dict(stats))


def children(s):
    for j in range(len(s)+1):
        yield from combinations(s, j)


def paths():
    """Read the paths on separate pieces. Allow all smaller trace sets.

    At fixed central pieces and fixed ends spend the full product of the
    exterior choices. Track every piece bound separately, including lost
    pieces. Later gaps have no saved reading.
    """
    stats = Counter()
    for n, a, d in product((2, 3, 4), (1, 2), (1, 2)):
        words = tuple(range(n))
        pieces = tuple(1+w % 3 for w in words)
        p = max(pieces)
        # Initial old input visits every piece and also a saved track.
        raw = tuple(tuple(2+a+2 for _ in range(m)) for m in pieces)

        @lru_cache(None)
        def visit(s, end, regs):
            stats["states"] += 1
            active = dict(s)
            length = d*prod(1+sum(regs[w]) for w in words if w not in active)
            raised = tuple(tuple(z+(a+5)*length if active.get(w) == j else z
                                 for j, z in enumerate(sizes))
                           for w, sizes in enumerate(regs))
            # Compare with the componentwise proof before aggregating.
            for w in words:
                assert sum(raised[w])-sum(regs[w]) == (w in active)*(a+5)*length
            longest, largest = 0, max(map(sum, raised))
            for t in children(s):
                if len(t) < 2:
                    continue
                for left in children(tuple(i for i in end if i in t)):
                    if (s, end) == (t, left):
                        continue
                    steps, peak = visit(t, left, raised)
                    stats["changes"] += 1
                    stats["several words lost"] += len(s)-len(t) >= 2
                    longest, largest = max(longest, steps), max(largest, peak)
            return length+longest, largest

        for domain in children(words):
            if len(domain) < 2:
                continue
            for kept in product(*(range(pieces[w]) for w in domain)):
                s = tuple(zip(domain, kept))
                for end in children(s):
                    exact, peak = visit(s, end, raw)
                    steps, z = stretch(n, 2, len(end), a, d, p*(2+a+2), 2**512)
                    assert exact <= steps and peak <= z
                    stats["starts"] += 1
        visit.cache_clear()
    assert stats["several words lost"]
    print("individual pieces", dict(stats))


def side_counts():
    """An internal query may drop rows. A split partitions all rows."""
    @lru_cache(None)
    def parts(r):
        if not r:
            return ((),)
        return tuple((i,)+xs for i in range(1, r+1) for xs in parts(r-i))

    @lru_cache(None)
    def shapes(r):
        # Count a diagonal on every nonempty group. Keep all counts for
        # the pairs (groups, splits), not only the maximum.
        out = {(1, 0)}
        for kept in range(1, r+1):
            for sizes in parts(kept):
                if sizes == (r,):
                    continue
                for sub in product(*(shapes(i) for i in sizes)):
                    groups, splits = map(sum, zip(*sub))
                    out.add((groups+1, splits))
                    if len(sizes) == 2 and kept == r:
                        out.add((groups+1, splits+1))
        return out

    cases = 0
    for r in range(1, 10):
        library = shapes(r)
        assert max(i+2*j for i, j in library) == 4*r-3
        assert max(j for _, j in library) == r-1
        cases += len(library)
    print("side group and split counts", cases)



# Symbols 0 and 1 denote two copies with one identity X, 2 denotes Y.
# Each old slot occurs in up to two pieces. An A placement makes a guard
# u and a mark m. B pays m there, makes guard c and mark n, leaving a
# reservation b on their right. C will pay n at a later exit.
def activate(word, token, emissions, remainder):
    seen, out = False, []
    for part in word:
        segment = []
        for letter in part:
            if letter != token:
                segment.append(letter)
            else:
                if not seen:
                    segment.extend(emissions)
                    seen = True
                segment.append(remainder)
        out.append(tuple(segment))
    return tuple(out)


def clip(word, length):
    out = []
    for part in word:
        out.append(tuple(part[:length]))
        length = max(0, length-len(part))
    return tuple(out)


def flat(word):
    return tuple(chain.from_iterable(word))


def group(i):
    return int(i == 2)


def before(a, b, letters):
    return b not in letters or (a in letters and letters.index(a) < letters.index(b))


def until_exit(old, stats):
    word = old
    for i in range(3):
        word = activate(word, i, [(i, "u"), (i, "m")], (i, "r"))
        assert before((i, "u"), (i, "m"), flat(word))
        word = activate(word, (i, "u"), [(i, "c"), (i, "n")], (i, "b"))
    for i in range(3):
        count = sum(i in part for part in old)
        assert flat(word).count((i, "r")) == count
        stats["old in two pieces"] += count == 2
        for name in "cnbm":
            assert flat(word).count((i, name)) == min(1, count)
    return word


def delayed(word, merge):
    # Replay at the exit without the original payments. Use B_X to
    # pay every X mark and also the Y marks when the firsts allow it.
    # An actual repeated use at a mark must contribute nothing.
    def target(i):
        return 0 if merge else group(i)

    seen = set()
    result = []
    for part in word:
        segment = []
        for i, name in part:
            if name == "m":
                assert target(i) in seen
            elif name == "b" and (not merge or group(i) == 0):
                segment.append((i, "q"))  # reference just before the new use
                fam = group(i)
                if fam not in seen:
                    segment.append((fam, "t"))  # new mark, emitted only once
                    seen.add(fam)
            else:
                segment.append((i, name))
        result.append(tuple(segment))
    return tuple(result)


def last_exit(words, stats):
    # One C per family. Copy whole words, then cut. Directly test
    # paid occurrences and also the stronger saved-reference test.
    for word in words:
        seen = set()
        for part in word:
            local = set()
            for i, name in part:
                if name == "c":
                    seen.add(group(i))
                    local.add(group(i))
                elif name in ("n", "t", "q"):
                    payer = i if name == "t" else group(i)
                    assert payer in seen
                    # Membership in each contributing piece is covered.
                    assert payer in local
                    stats[name] += 1


def copies():
    stats = Counter()
    piece = [t for j in range(4) for t in permutations(range(3), j)]
    trials = []
    for left, right in product(piece, repeat=2):
        word = until_exit((left, right), stats)
        for stop in range(len(flat(word))+1):
            kept = clip(word, stop)
            events = flat(kept)
            for i in range(3):
                assert before((i, "c"), (i, "n"), events)
                assert before((i, "n"), (i, "b"), events)
                assert before((i, "b"), (i, "m"), events)
            trials.append(kept)
            stats["prefixes"] += 1
    rng = Random(210531)
    # A concrete obstruction to choosing one physical copy for X.
    hard = [until_exit((p, p), stats) for p in [(0, 2, 1), (1, 2, 0)]]
    for index in range(3001):
        pair = hard if not index else [rng.choice(trials), rng.choice(trials)]
        witnesses = [
            {i for i in (0, 1) if before((i, "m"), (2, "m"), flat(word))}
            for word in pair]
        merge = all(witnesses)
        if not index:
            assert witnesses == [{0}, {1}]
        stats["one identity, two copies"] += merge and not set.intersection(*witnesses)
        stats["merged"] += merge
        one, two = [delayed(w, merge) for w in pair]
        full = [one+two+one, two+one+two]
        last_exit(full, stats)
        short = [clip(w, rng.randrange(len(flat(w))+1)) for w in full]
        last_exit(short, stats)
        for old, kept in zip(full, short):
            before_cut, after_cut = flat(old), flat(kept)
            j = len(after_cut)
            if 0 < j < len(before_cut) and before_cut[j][1] == "t":
                assert before_cut[j-1][1] == "q"
                stats["cut between reference and mark"] += 1
        stats["schedules"] += 1
    assert stats["one identity, two copies"] > 1 and stats["cut between reference and mark"]
    assert stats["q"] >= stats["t"] > 0
    print("two payments", dict(stats))


def arithmetic():
    stats = Counter()
    for p in (1, 2, 4, 10000):
        for e, a, d, h, a0, r in product(range(3), (1, 2, 4), (1, 3), range(3),
                                        (1, 2), (1, 2)):
            args = 2, 2, e, a, d, h, a0, r, p
            # Independent unsummed calculation for two active words.
            s = 1+(1+e)*d
            b = 0
            for j in range(s):
                b = 2*18+1+a+a*(b+12)+a*a*2*4+12+2*18+1
            v = b
            for j in range(h):
                v = 1+a0*v+(a0+2)**2*2
            expected = (2*r)**2*2*v
            for cap in (2, 37, 4096, 2**400):
                value, log = word_bound(*args, cap)
                assert value == min(expected, cap)
                assert log[2] == tuple(min(x, cap) for x in (s, b, v))
                stats["unsummed"] += 1
    args = 2, 2, 2, 1, 1, 1, 1, 1, 2
    old, _ = bound(4, *args[1:-1], cap=2**512)
    new, log = word_bound(*args, cap=2**512)
    assert old == 25872752 and new == 3576
    print("two words, four pieces", old, "to", new, log, dict(stats))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="*", type=int, metavar="N")
    parser.add_argument("--bits", type=int, default=256)
    opts = parser.parse_args()
    if not opts.data:
        if not __debug__:
            raise RuntimeError("run without -O")
        layouts()
        paths()
        side_counts()
        copies()
        arithmetic()
    else:
        if len(opts.data) != 9 or not 1 <= opts.bits <= 4096:
            parser.error("give n k e a d h a0 r p and --bits from 1 to 4096")
        cap = 2**opts.bits
        try:
            value, trace = word_bound(*opts.data, cap=cap)
        except ValueError as exc:
            parser.error(str(exc))
        def shown(x):
            return str(x) if x < cap else ">=2^"+str(opts.bits)
        for i, row in trace.items():
            print("dimension", i, "steps, central, entrance", *map(shown, row))
        print("proposed label bound for the group", shown(value))
