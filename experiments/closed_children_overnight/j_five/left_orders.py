"""The separator test and both upper bounds on left paths in section 23.3.

Python 3.9+, no extra packages. For each tested path, use only isolated
single-call tests to predict which supplied rows win. Compare with the
original terms, including a control replacing a captured argument by a restart.
"""
from collections import Counter
from functools import lru_cache
from graphlib import CycleError, TopologicalSorter
from math import factorial
from random import Random

from bounded_returns import P, S, arrow, b, fst, g, lam, o, p, validate
from least_tables import observe
from left_landmarks import family, indicator, is_prefix, target
from lists_prepare import replace
from prefix_boundary import pool, positions, samples
from prefix_checks import words
from prefix_orders import chain
from uniform import const

INF = float('inf')


def body(letters, slots, last):
    for i in reversed(letters):
        last = slots[i](last, b)
    return last


@lru_cache(None)
def isolated(m, y, word):
    c = lam([P]*m, lambda *xs: body(word, xs, b))
    if observe(y(c), 0):
        return 'hit'
    d = lam([P]*m, lambda *xs: body(word, xs, p))
    return 'pass' if observe(y(d), 1) else 'miss'


@lru_cache(None)
def dark(y):
    return replace(y, {g: lam([S], lambda _: b)})


@lru_cache(None)
def test(m, y, v, w):
    def call(*xs):
        return body(v, xs, g(lam([o], lambda z: body(w, xs, z))))
    return observe(dark(y)(lam([P]*m, call)), 0)


def requirements(m, times, y):
    first, hit = {}, {}
    for r, (w, ts) in times.items():
        first[r] = hit[r] = INF
        for j, t in enumerate(ts, 1):
            status = isolated(m, y, w[:j])
            if status != 'pass':
                first[r] = min(t, first[r])
            if status == 'hit':
                hit[r] = t
                break
    wins = [i for i in times if hit[i] < INF and
            all(hit[i] < first[j] for j in times if j != i)]
    if not wins:
        return None
    r, = wins
    a, h = first[r], hit[r]
    later = set()
    for s, (w, ts) in times.items():
        if s != r:
            u = sum(t < a for t in ts)
            v = sum(t < h for t in ts)
            assert isolated(m, y, w[:v]) == 'pass'
            if not test(m, y, w[:u], w[u:v]):
                later.add(s)
    return r, a, h, later


def compress(times, answers, by_size):
    # Keep every delayed winner for (L). For (Q) keep only earlier
    # multiple winners, move single winners and put them into chains.
    counts = Counter(r for r, _, _, _ in answers)
    last = {r: max(h for s, _, h, _ in answers if r == s) for r in counts}
    many = sorted(r for r, count in counts.items() if count > 1)
    fixed = (many[:-1] if by_size else
             sorted({r for r, a, h, _ in answers if a != h}))
    keep = []
    groups = {}
    for r in counts:
        w, ts = times[r]
        if r in fixed:
            keep.extend(((t, 0), fixed.index(r), j) for j, t in zip(w, ts))
            continue
        end = ts.index(last[r])+1
        u = w[:end]
        assert u not in groups
        stamps = [(t, 0) for t in ts[:end]]
        if by_size and counts[r] == 1:
            stamps = [(last[r], i) for i in range(end)]
        groups[u] = r, stamps
    maxima = sorted(u for u in groups if not any(is_prefix(u, v) and u != v for v in groups))
    assignment = {u: next(v for v in maxima if is_prefix(u, v)) for u in groups}
    if by_size and many:
        old, = (assignment[u] for u, (r, _) in groups.items() if r == many[-1])
        maxima.remove(old)
        maxima.insert(0, old)
    for i, v in enumerate(maxima, len(fixed)):
        for k, j in enumerate(v):
            t = min(ts[k] for u, (_, ts) in groups.items()
                    if assignment[u] == v and k < len(ts))
            keep.append((t, i, j))
    return len(fixed)+len(maxima), [(r, j) for _, r, j in sorted(keep)]


def compare(m, path, ys, counts):
    path = tuple(dict.fromkeys(path))
    times = positions(path)
    d = 1+max(times, default=-1)
    original = chain(m, d, path)
    winners, answers = [], []
    for y in ys:
        outcome = requirements(m, times, y)
        ok = outcome is not None and all(outcome[0] < r for r in outcome[3])
        assert observe(original(y, b), 0) == ok
        counts['full'] += 1
        if ok:
            winners.append(y)
            answers.append(outcome)
            counts['win'] += 1
            counts['delayed'] += int(outcome[1] < outcome[2])
        else:
            counts['order veto'] += int(outcome is not None)
    if not answers:
        return
    # Each compression starts from the same original data.
    for subset in (list(range(len(answers))),
                   [i for i in range(len(answers)) if i % 3 == 0]):
        selected = [answers[i] for i in subset]
        for use_size in (True, False):
            size, short = compress(times, selected, use_size)
            if use_size:
                q, f = len(selected), factorial(m)
                assert size <= min(q, f+max(0, q-f-1)//2)
            else:
                assert size <= min(len(selected), target(m))
            t = chain(m, size, short)
            for i in subset:
                assert observe(t(winners[i], b), 0)
                counts['short'] += 1
            counts['strictly shorter'] += int(size < d)


def binder_order(m, path, ys):
    """Return a legal order of the used blocks on this one path, or None.

    The rows must be productive left supplies of arity m over b and g.
    Use a list of (block number, zero-based slot) pairs. Each pair is
    read only on its first occurrence. A failure does not rule out
    other paths. The caller is responsible for the left restriction.
    """
    times = positions(path)
    graph = TopologicalSorter()
    for i in times:
        graph.add(i)
    for y in ys:
        found = requirements(m, times, y)
        if found is None:
            return None
        r, _, _, later = found
        for s in later:
            graph.add(s, r)
    try:
        return tuple(graph.static_order())
    except CycleError:
        return None


def crossing():
    # r wants x ... y and s wants y ... x. The intervening read of
    # the other block restarts its callback on each of the two rows.
    def first(c):
        z = const(c(fst, fst))
        return c(const(g(lam([o], lambda p0: c(fst, const(p0))))), z)

    def second(c):
        z = const(c(fst, fst))
        return c(const(c(fst, z)), const(g(lam([o], lambda p0: c(const(p0), fst)))))

    ys = [lam([arrow(P, P, o)], fn) for fn in (first, second)]
    cross = [(0, 0), (1, 1), (0, 1), (1, 0)]
    serial = [cross[i] for i in (0, 2, 1, 3)]
    assert binder_order(2, cross, ys[:1]) == (0, 1)
    assert binder_order(2, cross, ys[1:]) == (1, 0)
    assert binder_order(2, cross, ys) is None
    assert binder_order(2, serial, ys) is not None
    for swap in (0, 1):
        term = chain(2, 2, [(i ^ swap, j) for i, j in cross])
        assert [observe(term(y, b), 0) for y in ys] == [swap == 0, swap == 1]
        term = chain(2, 2, [(i ^ swap, j) for i, j in serial])
        assert all(observe(term(y, b), 0) for y in ys)
    print('opposite precedence on one path, both orders work on another')


def captured():
    def term(save):
        def request(c):
            guard = const(g(lam([o], lambda z: c(fst, const(z), const(b)))))
            y = (lam([o, o], lambda a, _: c(fst, fst, const(a))) if save
                 else const(c(fst, fst, fst)))
            return c(guard, const(b), const(c(fst, y, fst)))
        return lam([arrow(P, P, P, o)], request)

    yes, no = term(True), term(False)
    assert all(isolated(3, yes, w) == isolated(3, no, w) for w in words(range(3)))
    assert test(3, yes, (2,), (1,)) and not test(3, no, (2,), (1,))
    for s, r in ((0, 1), (1, 0)):
        t = chain(3, 2, ((s, 2), (r, 0), (s, 1), (r, 1)))
        assert observe(t(yes, b), 0) and observe(t(no, b), 0) == (r < s)
    print('equal isolated tables, different separator tests')
    return [yes, no]


def nested(m, seed):
    """Generate finite supplies with earlier ground binders still in scope."""
    rng = Random(seed)
    def give(c):
        def choice(names, depth):
            n = rng.randrange(6 if depth else 3)
            if n == 0:
                return fst
            if n <= 2:
                return const(rng.choice((b, g(lam([o], lambda p0: p0)), *names)))
            if n == 3:
                return const(call(names, depth-1))
            if n == 4:
                return lam([o, o], lambda a, _: call(names+(a,), depth-1))
            return lam([o, o], lambda a, _: g(lam(
                [o], lambda z: call(names+(a, z), depth-1))))
        def call(names, depth):
            return c(*(choice(names, depth) for _ in range(m)))
        return call((), 2)
    t = lam([arrow(*([P]*m), o)], give)
    validate(t, {b, g})
    return t


def exercise(m, counts):
    rng = Random(2021233+m)
    ys = [nested(m, i) for i in range(64)]
    ys.extend(indicator(m, v) for v in words(range(m)) if v)
    paths = []
    for n in (1, target(m)-factorial(m)):
        path, rows = family(m, n)
        ys.extend(rows[:2*n+2])
        compare(m, path, rows, counts)
        for i in range(n+1):
            # Keep the tested source and an overlapping block only.
            j = i+1
            two = [(int(a == j), b) for a, b in path if a == i or a == j]
            paths.extend((two, [(1-a, b) for a, b in two]))
    if m == 3:
        ys.extend(captured())
    for d in range(1, 6):
        for _ in range(12):
            bag = [(r, j) for r in range(d) for j in range(m)]
            rng.shuffle(bag)
            paths.append(bag[:rng.randrange(1, len(bag)+1)])
    for path in paths:
        compare(m, path, ys, counts)


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    crossing()
    counts = Counter()
    two = [y for y, _, _ in pool()]
    for _, path in samples():
        compare(2, path, two, counts)
    for m in (3, 4):
        exercise(m, counts)
    print('full terms and two independent compressions:', sorted(counts.items()))
    print('single-call tests:', isolated.cache_info().misses,
          'isolated and', test.cache_info().misses, 'with a separator')


if __name__ == '__main__':
    main()
