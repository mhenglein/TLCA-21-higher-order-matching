"""Small controls for the exchange, chain test and two globals in segments.md."""
from itertools import combinations, permutations
from cuts import branches, blocked_by_track
from rows import (G, P, S, C, Y, K, I, ROW, arrow, order, lam, o, left, right,
                  tables, read, check_row, normal, callback, at, PAIRS, subset)


def verdict(make, level):
    term = read(make, level)
    ok = normal(term) == normal(ROW)
    check_row(term, ok)
    return ok


def supply(a, b):
    if a == 'A':
        return lam([C], lambda c: c(K(K(b)), K(c(left, I))))
    if a == 'B':
        return lam([C], lambda c: c(left, lam([o], lambda z: c(right, K(z)))))
    assert a == 'dead'
    return lam([C], lambda c: b)


def conjunction():
    assert [order(t) for t in (P, S, C, Y, arrow(Y, G, o))] == [2, 2, 3, 4, 5]
    inside, before = tables()
    count = 0
    for name in ('A', 'B'):
        for level, terms in ((1, inside), (0, before)):
            wins = set()
            for t, u in terms.items():
                def trial(b, g, p):
                    return supply(name, b)(callback(u, b, g, p))
                hit = verdict(trial, level)
                count += 1
                if level == 1 and name == 'A':
                    assert hit == bool(t & at(2, 2) and t & at(0, 1))
                if hit:
                    wins.add(t)
            if level:
                common = sum(at(f, v) for f, v in PAIRS
                             if all(t & at(f, v) for t in wins))
                closure = {t for t in terms if subset(common, t)}
                assert (closure == wins) == (name == 'A')
                if name == 'A':
                    assert all({t for t in terms if t & at(f, v)} != wins for f, v in PAIRS)
                print(name, len(wins), 'inside hits,', len(closure), 'pass all common tests')
            if name == 'A' and not level:
                quiet = sum(at(f, v) for f, v in PAIRS if 1 not in (f, v))
                assert any((t & quiet) == at(2, 2) for t in wins)
                assert any((t & at(2, 2)) and t not in wins for t in terms)
    return count


def exchanges():
    count = 0
    for name in ('A', 'B', 'dead'):
        differences = 0
        for level in (0, 1):
            for pos in (0, 1):
                for xval in range(4):
                    for mode in range(3):
                        def trial(b, g, p):
                            source = p if level else g(I)
                            x = [K(K(b)), K(K(source)), left, right][xval]
                            y = supply(name, b)
                            def use(z):
                                return x(z, source) if pos == 0 else x(source, z)
                            def call(f, v):
                                d = [v(f(source, b)), f(v(source), v(b)), b][mode]
                                return use(d) if moved else d
                            z = y(lam([P, S], call))
                            return z if moved else use(z)
                        results = []
                        for moved in (False, True):
                            results.append(verdict(trial, level))
                        differences += results[0] != results[1]
                        count += 1
        assert bool(differences) == (name == 'dead')
        print(name, differences, 'differing exchanges')
    return count


def powerset(xs):
    return [frozenset(q) for k in range(len(xs)+1) for q in combinations(xs, k)]


def chains():
    # The original row always takes the left branch (code 2). Each right
    # group must be jointly solvable using the three binary locals alone.
    # Auxiliary rows may have several hits.
    keys = (0, 1, 2)
    options = [(1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 3, 2), (0, 3, 1),
               (1, 2, 3), (2, 1, 3), (3, 1, 1)]
    tests = 0
    successes = 0
    for rows in powerset(options):
        def try_order(order):
            sub = rows
            for i in order:
                if any(r[i] == 0 for r in sub):
                    return False
                right_rows = [r for r in sub if r[i] == 3]
                if branches(right_rows) is None:
                    return False
                sub = [r for r in sub if r[i] == 2]
            return True

        def enabled(j, i):
            sub = [r for r in rows if all(r[k] == 2 for k in j)]
            return (all(r[i] != 0 for r in sub) and
                    not blocked_by_track([r for r in sub if r[i] == 3], (2, 2, 2)))

        for k in powerset(keys):
            actual = any(try_order(w) for w in permutations(k))
            test = all(any(enabled(j, i) for i in k-j) for j in powerset(k) if j < k)
            assert actual == test
            successes += actual
            tests += 1
    print(successes, 'chains work,', tests-successes, 'fail')
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    print('PASS:', conjunction(), 'global applications,', exchanges(), 'exchanges,',
          chains(), 'chain tests')
