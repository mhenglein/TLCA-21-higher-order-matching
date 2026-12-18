"""Checks for the cut cost in order-five-j.tex. Python 3.9+, standard library.

The nodes of a cut belong to the long syntax, even for identical children.
Equal rows at one node are counted once. The checks of local rules do not
enumerate arbitrary solutions.
"""
from itertools import permutations, product

from one import B, H, T, run
from replay import G, I, J, K, S, lam, normal, o, order
from rows import check_row
from sharp import schedule, substitution, supplies, tracks, trial, types, value


def cycle(h, k):
    """Two directions starting from each position, plus the same tail."""
    result = [tuple((i + j*step) % h for j in range(h)) + tuple(range(h, k))
              for i in range(h) for step in (1, -1)]
    assert len(set(result)) == 2*h
    return result


def check_family(h, k, family):
    assert 3 <= h < k and len(set(family)) == len(family)
    for pi in family:
        assert sorted(pi) == list(range(k))
        assert pi[h:] == tuple(range(h, k))
    for i in range(h):
        assert len({pi[1] for pi in family if pi[0] == i}) >= 2


def solution(h, k, restart, omit=None):
    """Put the whole common suffix in argument h+1, counting from one."""
    cty, uty, xty = types(k)

    def body(d, y):
        def block(*fs):
            def arg(i, z):
                if i < h:
                    indices = (i,)
                elif i == h:
                    indices = range(h, k)
                    if restart:
                        z = d(lam([S]*k, lambda *ws: substitution(ws, restart, z)))
                else:
                    indices = ()
                return substitution(fs, [a for a in indices if a != omit], z)
            return y(*(lam([o], lambda z: arg(i, z)) for i in range(k)))
        return d(lam([S]*k, block))

    term = lam([uty, cty], body)
    assert term.ty == xty and order(xty) == 5
    return term


def equation(ans, k, family):
    """Make initial inside requests before by p -> g I, remove b, use product."""
    def factor(pi):
        return lam([G], lambda g: ans(*supplies(k, g(I), g(K(g(I))), g, pi)))

    def combine(t, u):
        return lam([G], lambda g: t(lam([S], lambda a: u(lam(
            [S], lambda c: g(lam([o], lambda v: a(c(v)))))))))

    result = factor(None)
    for pi in family:
        result = combine(result, factor(pi))
    assert result.ty == J.ty and order(result.ty) == 4
    return result


def typed(h, k, family, packaged):
    tests = equations = 0
    for restart, omit, good in ((family[0], None, True), (None, None, True),
                                (None, 0, False), (None, k-1, False)):
        ans = solution(h, k, restart, omit)
        check_row(trial(ans, k, None), True)
        tests += 1
        for pi in family:
            check_row(trial(ans, k, pi), good)
            tests += 1
        if packaged:
            assert (normal(equation(ans, k, family)) == normal(J)) == good
            equations += 1
    return tests, equations

def firsts(parts):
    return tuple(dict.fromkeys(i for part in parts for i in part))


def small_layouts():
    """All orders with repetitions contracted in the first three arguments.

    The common suffix may supply missing letters. Compare the actual orders
    through the first trigger, without assuming any slot belongs in a given arm.
    """
    h, k = 3, 4
    family = cycle(h, k)
    options = [p for n in range(h+1) for p in permutations(range(h), n)]
    possible = set()
    pairs = 0
    for prefix in product(options, repeat=h):
        used = firsts(prefix)
        for tail in options:
            if len(firsts((used, tail))) != h:
                continue
            pairs += 1
            if all(firsts([prefix[i] for i in pi[:h]] + [tail, (h,)]) == pi
                   for pi in family):
                possible.add(prefix)
    assert possible == {((0,), (1,), (2,))}
    return pairs


def local_checks(k):
    pi = tuple(range(k))
    # All three inside actions at a unary child of y. The only continuation
    # tests a child on b. Fresh tests give p to that child's argument.
    answers = list(product((B, T, H), repeat=k))
    universe = (1 << len(answers))-1

    def mask(predicate):
        return sum(1 << j for j, row in enumerate(answers) if predicate(row))

    goal = mask(lambda row: run(pi, row, B) == H)
    at_b = [mask(lambda row: row[i] == H) for i in pi]
    at_p = [mask(lambda row: row[i] != B) for i in pi]
    y_tests = y_ok = 0
    for tests in product((False, True), repeat=k):
        accepted = universe
        for i, test in enumerate(tests):
            if test:
                accepted &= at_p[i]
        for cont in (None,) + pi:
            met = accepted if cont is None else accepted & at_b[cont]
            ok = met & ~goal == 0
            assert ok == (cont is not None and all(tests[:cont]))
            y_tests += 1
            y_ok += ok

    # Check the d menu implications for every reduced word and endpoint,
    # not just words supplied by the proposed answer.
    words = list((p, z) for n in range(k+1) for p in permutations(pi, n)
                 for z in (B, H))
    all_trials = [schedule(pi, j) for j in pi]
    for word, end in words:
        met = [run(word, row, end) == H for row in all_trials]
        if all(met) or (all(met[:-1]) and end == H):
            assert value(pi, word, end) == H
    # If the actual callback reads every coordinate, each positive erased
    # fresh challenge at j has all predecessors T and H just at j.
    # Deleting any other coordinate retains this challenge. Removing k
    # without a continuation also allows the endpoint to become b.
    erasures = [set() for _ in pi]
    omissions = 0
    for j in pi:
        for other in product((B, T), repeat=k-1):
            opts = list(other)
            opts.insert(j, H)
            if run(pi, opts, B) != H:
                continue
            assert opts[:j] == [T]*j
            erased = tuple(B if x == H else x for x in opts)
            erasures[j].add(erased)
            for i in pi:
                if j == i:
                    continue
                bad = pi[:i] + pi[i+1:]
                assert run(bad, opts, B) == H
                assert value(pi, bad, B) == B
                if i < k-1:
                    assert value(pi, bad, H) == B
                omissions += 1
    erasures.append({(T,)*k})  # the continued row has no f-source to erase
    for i, xs in enumerate(erasures):
        assert xs and all(xs.isdisjoint(ys) for ys in erasures[i+1:])
    return y_tests, y_ok, len(words), omissions

def derivation(h, k, family, save):
    """Compute maxima recursively on long bodies, using sets at each node.

    Row (pi, live, vector) records the original test, whether the source
    is global, and the values of f, then z, then w, in binding order.
    """
    count = len(family)
    ones = (T,)*k

    def cost(rows, *children):
        local = sum(not alive for _, alive, _ in rows)
        for _, live, assignment in rows:
            assert assignment.count(H) == 1-live
        return (max(local, sum(t[0] for t in children)),
                max(len(rows), sum(t[1] for t in children)))

    def unary(rows, letters, done):
        if not letters:
            return done(rows)
        onward = set()
        for row in rows:
            val = row[2][letters[0]]
            assert val != B
            if val == T:
                onward.add(row)
        return cost(rows, unary(onward, letters[1:], done))

    def leaf(rows):
        assert all(assign[k] == H for _, _, assign in rows)
        return cost(rows)

    def inner(rows):
        if not save:
            return leaf(rows)
        # Only q and the chosen continued inside row pass the suffix.
        again = set()
        assert len(rows) == 2
        for pi, live, vals in rows:
            if pi is None:
                assert not live and vals[k] == H
                again.add((pi, False, vals+ones))
            else:
                assert pi == family[0] and live and vals[k] == B
                for j in range(k):
                    again.add((pi, False, vals+schedule(pi, j)))
        indices = tuple(k+1+i for i in family[0])
        return cost(rows, unary(again, indices, leaf))

    initial = {(pi, True, ()) for pi in [None]+family}
    at_y = {(None, True, ones)}
    for pi in family:
        for j in range(k):
            if save and j == k-1 and pi == family[0]:
                at_y.add((pi, True, ones))
            else:
                at_y.add((pi, False, schedule(pi, j)))
    node = cost(at_y)
    assert node == (count*k-save, count*k+1)
    arms = [{(None, False, ones+(H,))} for _ in range(k)]
    for pi, live, fs in at_y:
        if pi is None:
            continue
        rank = k-1 if live else pi.index(fs.index(H))
        stop = min(rank, h)
        for i in pi[:stop]:
            # Erase the old source and request a return of this child's z.
            dark = tuple(B if f == H else f for f in fs)
            arms[i].add((pi, False, dark+(H,)))
        arms[pi[stop]].add((pi, live, fs+(B,)))

    cuts = []
    for i, rows in enumerate(arms):
        if i < h:
            cuts.append(unary(rows, (i,), leaf))
        elif i == h:
            cuts.append(unary(rows, tuple(range(h, k)), inner))
        else:
            cuts.append(leaf(rows))
        assert cuts[-1] == cost(rows)
    cut = cost(initial, cost(at_y, *cuts))
    expected = k + count*sum(min(i+1, h+1) for i in range(k))
    assert cut == (expected-save, expected)
    if k == h+1 and count == 2*h:
        assert cut == (k**3-save, k**3)
    return node, cut


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    print('full leading and tail layouts', small_layouts())
    for size in (4, 5, 6):
        print('k, y menus, sufficient, d words, omissions',
              size, *local_checks(size))
    for h0, k0, choices in ((3, 4, cycle), (3, 5, cycle), (3, 6, cycle),
                             (4, 5, cycle), (4, 5, tracks), (5, 6, cycle),
                             (6, 7, cycle), (7, 8, cycle)):
        group = choices(h0, k0)
        check_family(h0, k0, group)
        derivation(h0, k0, group, False)
        node0, peak = derivation(h0, k0, group, True)
        print('h,k,requests', h0, k0, len(group)+1, 'y', node0, 'cut', peak,
              'rows and products', typed(h0, k0, group, k0 <= 5 and choices == cycle))
