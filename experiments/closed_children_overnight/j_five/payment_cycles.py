"""Finite tests for payment_cycles.md. Python 3.9+, standard library."""
from itertools import combinations, permutations, product


def family(n):
    # In units of 3 on t, X_i at 3*i, Y_i at 3*(i+1)+1.
    # On u the order is Y_1 X_1 Y_2 X_2 ... X_n.
    # A possible new m sits in Y_i. State 0 is the initial debt.
    deadline = lambda i: 4 if i == 0 else 3*(i+1)+1
    z_at = lambda i: 3*i
    dist = {0: 0}
    queue = [0]
    while queue:
        d = queue.pop(0)
        if z_at(n) < deadline(d):
            return dist[d]
        for i in range(1, n):
            if not z_at(i) < deadline(d):
                continue
            for j in range(1, n):
                if not (j <= i and deadline(d) < deadline(j)):
                    continue
                # Place x at the old guard. Extra compatible x placements
                # are allowed in the full proof.
                if j not in dist:
                    dist[j] = dist[d]+1
                    queue.append(j)
    raise AssertionError(n)


def alternatives(n):
    # All nonempty subsets of the X and Y lines for z,y.
    # Using an earlier x can only help the payer if z still precedes it.
    sets = [s for k in range(1, n)
            for s in combinations(range(1, n), k)]
    ok = 0
    for zs, ys in product(sets, repeat=2):
        u = [z for i in range(1, n)
             for z in (('y' if i in ys else ''), ('z' if i in zs else '')) if z]
        if u[0] != 'y':
            continue
        assert min(ys) <= min(zs)
        for d in range(n):
            if min(zs) <= d+1:
                assert min(ys) <= d+1
                ok += 1
    return ok


def ascent():
    assert [family(n) for n in range(2, 66)] == list(range(1, 65))
    print("64 path lengths 1..64,",
          sum(alternatives(n) for n in range(2, 9)), "subset comparisons")


def before(lists, s):
    seen = {s}
    while True:
        old = set(seen)
        for row in lists:
            for i in old.intersection(row):
                seen.update(row[:row.index(i)])
        if old == seen:
            return seen


def avoiding(profiles, follow):
    # Each profile uses 'x' as its payment. Its new mark, when used
    # on the branch, has one reader (the first track).
    # State = next profile, surviving labels, forbidden repeats.
    all_names = frozenset(profiles)
    f = frozenset
    targets = [(i, f(), f()) for i in all_names]
    links = {}
    while targets:
        p, pending, forbidden = a = targets.pop()
        if a in links:
            continue
        if p in forbidden or any(p in demand for demand in pending):
            # Reject upon entry, including as a terminal.
            continue
        links[a] = []
        orders, trigger, eligible = profiles[p]
        if not eligible:
            continue
        keep = pending | {f(follow[p])}
        if orders[0].index(trigger) > orders[0].index('x'):
            keep = f()
        bad = forbidden if trigger in before(orders, 'x') else forbidden | {p}
        for q in eligible:
            nxt = (q, keep, bad)
            links[a].append(nxt)
            targets.append(nxt)
    # In this control, finishing at any visited node is also allowed.
    size, active = {}, set()

    def depth(q):
        if q not in links:
            return 0
        if q in active:
            return float('inf')
        if q not in size:
            active.add(q)
            size[q] = 1 + max((depth(b) for b in links[q]), default=0)
            active.remove(q)
        return size[q]
    return max(map(depth, links))


def graph():
    profiles = {'early': (('xy', 'xy'), 'x', {'late', 'early'}),
                'late': (('xy', 'xy'), 'y', {'early', 'late'})}
    # Save just the current eligible pair (weaker cut than the full L).
    # It is always one of the compatible options, so this permits more paths.
    bound = avoiding(profiles, {i: {i} for i in profiles})
    assert bound == 3
    # Include the actual opposite-order table and the option of B.
    lower = {'A': (('zxy', 'yz'), 'y', {'A', 'B'}),
             'B': (('zx', 'z'), None, set())}
    assert avoiding(lower, {i: {'A', 'B'} for i in lower}) == float('inf')
    print("two cyclic roles bounded by", bound, "and the opposite orders survive")


def interleave(a, b):
    for places in combinations(range(len(a) + len(b)), len(a)):
        i, j = iter(a), iter(b)
        yield ''.join(next(i if p in places else j)
                      for p in range(len(a) + len(b)))


def mix():
    count = cases = 0
    for n in range(2, 5):
        letters = 'abcd'[:n]
        t = letters
        for u in map(''.join, permutations(t)):
            for s in letters:
                used = before((t, u), s)
                for outgoing in set(t)-used:
                    cases += 1
                    for w in (t, u):
                        for z in interleave(w, w.upper()):
                            combined = ''.join(q for q in z
                                               if q.isupper() or q in used)
                            assert ''.join(dict.fromkeys(combined.lower())) == w
                            winner = next(c for c in combined if c.lower() == s)
                            assert z.index(winner) <= z.index(s)
                            for name in w:
                                q = next(c for c in combined if c.lower() == name)
                                if name in used:
                                    assert z.index(q) == min(z.index(name),
                                                             z.index(name.upper()))
                                else:
                                    assert q == name.upper()
                            assert outgoing.upper() in combined and outgoing not in combined
                            count += 1
    print(cases, "cuts,", count, "interleaved selections")


if __name__ == '__main__':
    graph()
    mix()
    ascent()
