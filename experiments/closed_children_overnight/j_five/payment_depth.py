"""Finite controls for payment_depth.md. Python 3.9+, standard library."""
from itertools import combinations, permutations, product
from random import Random


def plans():
    # Names U,V stand for the two extra gaps following Z,T.
    t, u = 'hagZUjc', 'jclTVha'
    tests = dual = 0
    for k in range(1, 7):
        for placed in combinations('acgUlV', k):
            if any(not set(w).intersection(placed) for w in (t, u)):
                continue
            fst = tuple(min(w.index(g) for g in placed if g in w) for w in (t, u))
            tests += 1
            b = all(w.index('h') < i for w, i in zip((t, u), fst))
            c = all(w.index('j') < i for w, i in zip((t, u), fst))
            if fst[0] < t.index('Z') and fst[1] < u.index('T'):
                assert not b and not c
                dual += 1
            if placed == ('a',):
                assert b and not c and fst[0] < t.index('Z')
            if placed == ('c',):
                assert c and not b and fst[1] < u.index('T')
    print(tests, "first k choices,", dual, "cover both but leave unpayable m")


def first(word):
    return tuple(dict.fromkeys(word))


def merge_cases():
    # Simultaneous comparison on two tracks, three occurrences per plan,
    # and two slots. Ignore downstream uses of the outputs. The trigger
    # for the mark is allowed to be different on the two tracks.
    actions = list(product(range(3), 'ij'))
    orders = [q for q in permutations(actions)
              if all(q.index((i, 'i')) < q.index((i, 'j')) for i in range(3))]
    assert len(orders) == 90
    tests = mixed = 0
    for words in product(orders, repeat=2):
        for triggers in product('ij', repeat=2):
            suppliers = []
            for w, r in zip(words, triggers):
                assert first(i for _, i in w) == ('i', 'j')
                # Original mark precedes the residual. Shared payer's
                # position in each contributing plan precedes that mark.
                marks = [3*w.index((i, r))+1 for i in range(3)]
                payers = [m-1 for m in marks]
                earliest = min(marks)
                i = marks.index(earliest)
                new = 3*w.index((i, r))+2
                assert min(payers) < earliest < new
                suppliers.append(i)
            tests += 1
            mixed += suppliers[0] != suppliers[1]
    print(tests, "merged triggers,", mixed, "with different suppliers")


def passive():
    # Compare actual thresholds of the original marks and the new
    # marks of the merged copies in a hierarchy. Each field names an
    # ordered coordinate. Keep an old witness for every new reading.
    r = Random(211218)
    totals = [0, 0, 0, 0]
    for _ in range(10000):
        n, k, h = r.randint(1, 5), r.randint(1, 9), r.randint(1, 9)
        original = []
        new = []
        for _ in range(n):
            # Deeper rows denote the payer of the preceding layer.
            # A surviving reservation lies after its old mark. A cutoff
            # can keep an old mark even if its reservation is gone.
            ceiling = [r.randrange(90, 130) for _ in range(k)]
            rows = []
            for j in range(h):
                intervals = []
                for i in range(k):
                    reservation = ceiling[i] - r.randint(2, 6)
                    mark = reservation - 1
                    assert mark > 0
                    intervals.append((mark, reservation))
                    ceiling[i] = mark
                rows.append(intervals)
            limit = r.randrange(60, 132)
            orig, made = [], []
            for j, row in enumerate(rows):
                ms = [m for m, _ in row if m < limit]
                rs = [p for _, p in row if p < limit]
                if ms and j+1 < h:
                    pay = min(p for _, p in rows[j+1] if p < limit)
                    assert pay < min(ms)
                    totals[0] += 1
                if rs:
                    assert ms and min(ms) < min(rs)
                    totals[1] += 1
                if ms and not rs:
                    totals[2] += 1
                orig.append(ms)
                made.append(rs)
            original.append(orig)
            new.append(made)
        # A repeated list or suffix cut may change first contributors.
        # Encode different lists by disjoint coordinate intervals.
        seq = [r.randrange(n) for _ in range(r.randint(1, 7))]
        for j in range(h):
            later = []
            earlier = []
            for q, t in enumerate(seq):
                later.extend(200*q + p for p in new[t][j])
                earlier.extend(200*q + m for m in original[t][j])
            cut = r.randrange(1, 200*len(seq)+1)
            if later and min(later) < cut:
                assert min(earlier) < min(later)
                totals[3] += 1
    print(*totals, "payments, retained reservations, lost reservations, joined readings")


if __name__ == '__main__':
    plans()
    merge_cases()
    passive()
