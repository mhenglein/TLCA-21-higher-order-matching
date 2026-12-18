"""One slot per callback. Exact worst budget as a function of list size.
Python 3.9+. The arithmetic in weights() does not enumerate terms or words.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial

from bounded_returns import (
    BEFORE, INSIDE, G, I, Search, Term, arrow, b, g, lam, normal, o, p, require, run)
from sharp_returns import cb_type, local, slot_type


def weights(m):
    """Numbers of before and inside requests of each forced weight."""
    counts = Counter()
    for k in range(m+1):
        words = factorial(m)//factorial(m-k)
        counts[max(k-1, 0)] += words
        for j in range(m-k+1):
            counts[k+j] += words*comb(m-k, j)
    return counts


def worst(m, q=None):
    if m < 1 or q is not None and q < 0:
        raise ValueError("m >= 1, q >= 0")
    result = 0
    for w, n in sorted(weights(m).items(), reverse=True):
        if q is not None:
            n = min(q, n)
            q -= n
        result += n*w
    return result


def records(m):
    for n in range(m+1):
        for w in permutations(range(m), n):
            yield w, None
            rest = sorted(set(range(m))-set(w))
            for k in range(len(rest)+1):
                for t in combinations(rest, k):
                    yield w, t


def weight(item):
    w, t = item
    return max(len(w)-1, 0) if t is None else len(w)+len(t)


def request(arities, item):
    w, suffix = item
    def chain(cs, seq, z):
        for i in reversed(seq):
            z = cs[i](local(arities[i], z))
        return z

    def body(*cs):
        end = p if suffix is None else g(lam([o], lambda x: chain(cs, suffix, x)))
        return chain(cs, w, end)
    y = lam(tuple(cb_type((s,)) for s in arities), body)
    return (INSIDE if suffix is None else BEFORE), (y,)


def literal(arities, nested):
    """A spare b. In the nested version each slot can pass to one more call."""
    cbs = tuple(cb_type((s,)) for s in arities)
    def call(y):
        def fill(z):
            def arm(s):
                return lam([slot_type(s)], lambda f: f(z, *([b]*(s-1))))
            return y(*(arm(s) for s in arities))
        return fill(fill(b) if nested else b)
    return lam([arrow(*cbs, o)], call)


def normalize(term, row):
    w, (y,) = row
    body = term(y)
    if w == INSIDE:
        body = g(Term(arrow(o,o), 'lam', p, body))
    out = Term(arrow(o, G, o), 'lam', b, Term(arrow(G, o), 'lam', g, body))
    return normal(out) == normal(lam([o, G], lambda z, h: h(I)))


def schedule(m, items, n_max):
    """Use first-letter deferrals, removing the longest ones first."""
    immediate = [0]*m
    groups = [[] for _ in range(m)]
    missing = n_max
    for w, t in items:
        if t is None and w:
            groups[w[0]].append(len(w))
        if t is not None and len(w)+len(t) == m:
            missing -= 1
        for j in w+(t or ()):
            immediate[j] += 1
    cost = 0
    for i, group in enumerate(groups):
        keep = sorted(group, reverse=True)[missing//m:]
        first = immediate[i]-len(keep)
        assert sum(keep) <= first
        cost += max(first, sum(keep))
    return cost


def all_subsets():
    for m in (1,2):
        data = sorted(records(m), key=weight, reverse=True)
        n_max = weights(m)[m]
        best = [0]*(len(data)+1)
        for q in range(len(data)+1):
            for values in combinations(data, q):
                price = schedule(m, values, n_max)
                assert sum(map(weight, values)) <= price
                best[q] = max(best[q], price)
            assert best[q] == worst(m,q)
        print(m, 'callbacks:', 2**len(data), 'schedules, worst by size', best)
    for m in range(1, 101):
        h = sum(factorial(m-1)//factorial(j) for j in range(m))
        n = sum(factorial(m)//factorial(j) for j in range(m+1))
        assert n == m*h+1 and h >= m
        # Check the scaled slack for the largest allowed remainder and
        # arbitrary d via both endpoints (linear in d).
        for d in (0,h):
            assert (h-d)*(n-h) <= (n-m*d-(m-1)+d)*h


def raw(arities, letters, leaf):
    """A normalized supply with any terminal, even an earlier bound variable.
    -1 in letters denotes g. A negative leaf denotes b or the inside p."""
    def build(*cs):
        def step(rest, bound):
            if not rest:
                return (p if leaf == -2 else b) if leaf < 0 else bound[leaf]
            i = rest[0]
            op, k = (g, 1) if i < 0 else (cs[i], arities[i])
            return op(lam([o]*k, lambda *xs: step(rest[1:], bound+xs)))
        return step(letters, ())
    return lam(tuple(cb_type((s,)) for s in arities), build)


def compare():
    n_raw = n_normal = 0
    for a in ((1,), (2,), (1,1), (1,2)):
        data = sorted(records(len(a)), key=weight, reverse=True)
        rows = [request(a, item) for item in data]
        yty = rows[0][1][0].ty
        engine = Search(8_000_000)
        engine.types = (yty,)
        predicted = {engine.input(*r) for r in rows}
        assert len(predicted) == len(data)
        single = literal(a, False)
        for n in range(5):
            for letters in product(range(-1, len(a)), repeat=n):
                size = sum(1 if i < 0 else a[i] for i in letters)
                for w in (BEFORE, INSIDE):
                    for leaf in range(-1-w, size):
                        r = w, (raw(a, letters, leaf),)
                        hit = normalize(single, r)
                        assert hit == (engine.input(*r) in predicted)
                        n_raw += 1
        # Choose top-weight prefixes, starting with the forcing empty-prefix
        # request, and check both sides of each cap by the general solver.
        for q in range(1, len(rows)+1):
            require([yty], rows[:q], worst(len(a),q))
            n_normal += q
        lifted = [(w, (y, b)) for w,(y,) in rows]
        require([yty, o], lifted, worst(len(a)), pure=True)
        assert run([yty], rows, 0, pure=True).status == 'EMPTY_AT_CAP'
        print(a, 'distinct successful values', len(data), 'cut', worst(len(a)))
    print('raw normal forms checked:', n_raw, 'top-prefix witness rows:', n_normal)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    all_subsets()
    compare()
    for a in ((1,2,3), (2,1,2,1)):
        m = len(a)
        data = list(records(m))
        assert Counter(map(weight, data)) == weights(m)
        assert schedule(m, data, weights(m)[m]) == worst(m)
        for nested in (False, True):
            ans = literal(a, nested)
            assert all(normalize(ans, request(a, item)) for item in data)
        print(a, len(data), 'values, uniform cut', worst(m))

    # Failing shortcut. Only the first callback hits on identity. The
    # second one returns b, so c0 (K (c1 (K p))) misses inside.
    y = request((1,1), ((0,1), None))[1][0]
    a = lam([arrow(o,o)], lambda f: f(p))
    bad = lam([arrow(o,o)], lambda f: b)
    check = lambda t: normal(Term(arrow(o,o,o), 'lam', b, Term(arrow(o,o), 'lam', p, t)))
    assert check(a(I)) == check(p)
    assert check(y(a,bad)) == check(b)
    print('PASS: order, repeated letters, older binders, deferred branches and failed shortcut')


if __name__ == '__main__':
    main()
