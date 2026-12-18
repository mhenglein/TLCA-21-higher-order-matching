"""Small controls for end_calls.md. Python 3.9+, standard library."""
from itertools import permutations, product
from functools import reduce
from operator import or_


def first(seq):
    return tuple(dict.fromkeys(seq))


def residual(word, at, stop, remaining):
    """Three new sites in either order where an index is first."""
    out = []
    seen = []
    for i in word:
        if at[i] not in seen:
            seen.append(at[i])
            order = 'vgw' if word[0] % 2 else 'wgv'
            out.extend(f'{at[i]}{letter}' for letter in order)
            if len(seen) == stop:
                break
        out.append(i)    # the unused piece AFTER this placement
    return out, [i for i in out[:remaining] if isinstance(i, int)]


def inputs():
    count = emitted = seen_stop = late_payment = 0
    for n in range(1, 5):
        for at in product(range(3), repeat=n):
            for word in permutations(range(n)):
                old = first(at[i] for i in word)
                for stop in range(1, len(old)+2):
                    out, _ = residual(word, at, stop, 0)
                    for cut in range(len(out)+1):
                        _, reserved = residual(word, at, stop, cut)
                        after = first(at[i] for i in reserved)
                        assert tuple(reserved) == word[:len(reserved)]
                        assert after == old[:len(after)] and len(after) < stop
                        if stop <= len(old):
                            seen_stop += 1
                            if cut == len(out):
                                assert not isinstance(out[-1], int)
                                emitted += 1
                        for m in range(1, len(word)+1):
                            # Move a passive mark into the portion immediately
                            # after the m-th reservation. If retained, every
                            # payment from a placement in this prefix remains.
                            if word[m-1] not in reserved:
                                continue
                            for s in set(at[i] for i in word[:m]):
                                assert s in after
                                assert min(j for j, i in enumerate(reserved)
                                           if at[i] == s) < m
                                late_payment += 1
                        count += 1
    print(count, "residual checks,", seen_stop, "with stops,", emitted,
          "retain full stopping lists,", late_payment, "payment comparisons")


def masks():
    count = invisible = 0
    for at in product(range(2), repeat=3):
        for reverse in permutations(range(3)):
            for bits in product(range(4), repeat=3):
                for i, j in product(range(4), repeat=2):
                    visible = set(range(i)) | set(reverse[:j])
                    for slot in set(at):
                        places = {k for k, x in enumerate(at) if x == slot}

                        def union(used):
                            return reduce(or_, (bits[k] for k in used), 0)

                        # Read all original placements on an extra track
                        # and one incidence track per bit. No use of W.
                        aux = tuple(tuple(k for k in range(3) if bits[k] & f)
                                    for f in (1, 2))
                        v = sum((1 << b) for b, t in enumerate(aux)
                                if slot in first(at[k] for k in t))
                        assert v == union(places)
                        if union(places & visible) != v:
                            invisible += 1
                        count += 1
    print(count, "unions,", invisible, "would lose a bit using W alone")


def example(n):
    # Keep one shared name per input position. Tags r are protected
    # residuals. Nothing is required of unused pieces.
    a = [f'a{i}' for i in range(n)]
    b = [f'b{i}' for i in range(n)]
    words = [b + a, a + b, a + b]
    inner, paid, hist = set(), set(), []
    costs = 0

    def step(slots, n_call, pay=()):
        nonlocal words, costs
        i = str(n_call)
        index, = set(slots.values())
        reading = [[g for g in w if g in slots] for w in words]
        if index == 's':
            assert all(reading[t] for t in (1, 2))
            assert inner.intersection(slots)
            for m in pay:
                assert m in inner and m not in paid
                for t, word in enumerate(words):
                    if m in word:
                        assert word.index(reading[t][0]) < word.index(m)
                paid.add(m)
                inner.remove(m)
        elif index == 'k':
            assert all(reading[t] for t in (1, 2))
            assert not inner.intersection(slots)
            inner.update(('G'+i, 'm'+i, 'K'+i))
            costs += 1
        residuals = {g: f'r{i}.{g}' for g in slots}
        out = []
        for t, word in enumerate(words):
            track = []
            for g in word:
                if g in slots:
                    if g == reading[t][0] and index == 'k':
                        track.extend(c+i for c in ('wx', 'xwGmK', 'wxGmK')[t])
                        if t == 0:
                            break
                    track.append(residuals[g])
                if g not in pay:
                    track.append(g)
            out.append(track)
        inner.update(r for g, r in residuals.items() if g in inner)
        words = out
        hist.append((index, list(residuals.values())))
        return reading

    for j in range(n):
        x, y = a[j], b[n-1-j]
        reading = step({x: 'k', y: 'k'}, j)
        assert [row[0] for row in reading] == [y, x, x]
        assert words[0][-2:] == ['w'+str(j), 'x'+str(j)]
        for t in (1, 2):
            assert (words[t].index('x'+str(j)) <
                    words[t].index('w'+str(j))) == (t == 1)
    # Concrete run through A and B, paying all original marks together.
    g = {'G'+str(j): 's' for j in range(n)}
    marks = ['m'+str(j) for j in range(n)]
    step(g, n, marks)
    assert costs == len(paid) == n
    # Terminal selections. All k placements are now absent on t.
    for i, slots in hist:
        assert not set(words[0]).intersection(slots)
        assert all(set(w).issuperset(slots) for w in words[1:])
        assert bool(inner.intersection(slots)) == (i == 's')
    _, a_extra = hist[n-1]
    _, b_extra = hist[n]
    step(dict.fromkeys(a_extra, 'k'), n+1)
    step(dict.fromkeys(b_extra, 's'), n+2)
    # The fresh debt can use an earlier s in its G on both readers.
    add = dict.fromkeys(b_extra + ['G'+str(n+1)], 's')
    step(add, n+3, ['m'+str(n+1)])
    assert len(paid) == costs == n+1


def test_cases():
    for n in range(1, 65):
        example(n)
    print("64 conflicting orders and stopping runs, 2080 original + 64 new debts")


if __name__ == '__main__':
    inputs()
    masks()
    test_cases()
