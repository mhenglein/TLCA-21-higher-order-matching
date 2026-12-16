"""Checks for outsider.md. Run with Python 3.9+ and no dependencies."""
from collections import Counter
from itertools import combinations, permutations, product

from forks import D, H, L, R, covers
from replay import I, K, lam, o
from rows import left, read, right
from support import check_row
from triple import change

F, J, V, E = 'F', 'J', 'V', 'E'


def subsets(seq):
    return (set(s) for k in range(len(seq)+1) for s in combinations(seq, k))


def ordinary(a, b, partial):
    """Two unary words. Factor a shared initial segment first."""
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    mapping = change((a[i:], b[i:]), partial)[1]
    if i:
        mapping[a[0]] = a[:i]
    return mapping


def shorten(a, b, partial, full_b):
    """The longer word at the outsider will read extra letters from full_b."""
    assert set(a).isdisjoint(partial) and set(b) <= full_b
    if set(a) - set(b) and set(b) - set(a):
        x = next((i for i in a if i not in full_b), next(i for i in a if i not in b))
        y = next((j for j in b if j in partial), next(j for j in b if j not in a))
        return {x: a, y: b}
    if set(b) <= set(a) and set(a) - full_b:
        k = next(i for i in range(len(a)) if a[i] not in full_b)
        mapping = ordinary(a[:k], b, set())
        mapping[a[k]] = a
        return mapping
    return ordinary(a, b, partial)


def check_shorten():
    n = 4
    words = [v for k in range(n+1) for v in permutations(range(n), k)]
    sizes = Counter()
    for a, b in product(words, repeat=2):
        for extra in subsets(set(a) - set(b)):
            full = set(b) | extra
            for part in subsets(set(b) - set(a)):
                m = shorten(a, b, part, full)
                sizes[len(m)] += 1
                assert len(m) <= 5
                for w in a, b:
                    assert tuple(dict.fromkeys(
                        y for x in w if x in m for y in m[x])) == w
                for x, seq in m.items():
                    assert x in part or part.isdisjoint(seq)
                    assert x not in full or set(seq) <= full
    print("unary compressions", sum(sizes.values()), sorted(sizes.items()))
    return sizes


def path(word, row):
    """E is a guarded non-w branch. L passes, H and R return p."""
    for x in word:
        if row[x] != L:
            return int(row[x] in (H, R))
    return row[E]


def demands(a, b, trail, same, good_b):
    """Both conflicting markers present. At a the first conflict is terminal."""
    j = F if same else J
    m = shorten(a, b, set(), set(b + trail))
    names = tuple(m) + (F, V) + (() if same else (J,))
    t = dict.fromkeys(names, D)

    def test(**choices):
        values = {**t, **choices}
        return tuple(values[i] for i in names)

    req_a, req_b = [], []
    for w, answer in ((a, req_a), (b, req_b)):
        t = dict.fromkeys(names, D)
        for i in w:
            if i in m:
                t[i] = H
                answer.append(test())
                t[i] = L
        if answer is req_a:
            t[j] = R
            req_a.append(test())
        else:
            req_b += [test(F=R), test(F=L, V=H)]
            if good_b:
                for v in trail:
                    if v in m or v == J:
                        t[v] = L
                req_b.append(test(F=L, V=L))
    assert len(req_a)+len(req_b) <= 14
    return j, m, names, req_a, req_b


def use_first(a, b, trail, same, good_b):
    j, m, names, req_a, req_b = demands(a, b, trail, same, good_b)
    aw = a + (j,)
    bw = b + (F,) + trail

    def rewritten(w):
        for x in w:
            if x in m or x == j or x == F:
                yield x
                if x == F:
                    yield V
            elif isinstance(x, str):
                # Other binary names now use F.
                yield F
                yield V

    n = 0
    for w, req, end in ((aw, req_a, 0), (bw, req_b, int(good_b))):
        changed = tuple(rewritten(w))
        for t in req:
            assert path(changed, {**dict(zip(names, t)), E: end})
        for k in range(len(w)+1):
            if k == len(w) and not end:
                continue
            for source in ((H, R) if k < len(w) and isinstance(w[k], str) else (H,)):
                original = dict.fromkeys(set(aw+bw), D)
                for x in w[:k]:
                    original[x] = L
                if k < len(w):
                    original[w[k]] = source
                assert path(w, {**original, E: end})
                # Minimal positive rows suffice by monotonicity.
                def unit(xs):
                    for x in xs:
                        if original[x] != L:
                            return H if original[x] == R else original[x]
                    return L
                def assign(x):
                    if x in m:
                        return unit(m[x])
                    if x == V:
                        return unit(bw)
                    return original[x]
                values = [assign(x) for x in names]
                assert any(covers(values, t) for t in req)
                n += 1
    return n


def check_paths():
    seqs = [w for i in range(4) for w in permutations(range(3), i)]
    total = 0
    for a, b in product(seqs, repeat=2):
        for extra in subsets(set(a) - set(b)):
            for same, good in product(range(2), repeat=2):
                trail = tuple(sorted(extra)) + ('X',) + (() if same else (J,))
                total += use_first(a, b, trail, same, good)
    print("two-marker path tests", total)
    return total


def typed():
    """A fresh variable first occurs under g before, or in a return after F."""
    def tree(f, j, x, u, v, b, p):
        return u(f(v(x(j(p, b), b)), b))

    def rewrite(f, j, x, u, v, p):
        # The optional replay P includes the entire outsider word.
        def replay(z):
            return u(f(v(x(j(z, p), p)), p))

        def put(v):
            return lambda r, s: v(r, p)
        guard = put(f)
        first = lambda r, s: guard(replay(r), s)
        return first, put(j), first, u, v

    n = 0
    for fi, ji, xi, ui, vi, good in product(range(4), range(4), range(4),
                                            range(3), range(3), (0, 1)):
        env = {F: fi, J: ji, 'x': xi, 'u': ui, 'v': vi, E: good}
        wanted = bool(path(('u', F, 'v', 'x', J), env))

        def sample(b, g, p):
            bs = (K(K(b)), K(K(p)), left, right)
            us = (K(b), K(p), I)
            args = (bs[fi], bs[ji], bs[xi], us[ui], us[vi])
            changed = rewrite(*args, p)
            return tree(*changed, b, p if good else b)
        check_row(read(sample, 1), wanted)
        n += 1

    for is_a, arm in product(range(2), repeat=2):
        def before(b, g, p):
            f = (left, right)[is_a]
            # w passes P, a passes G. The other entries can miss.
            v = K(b) if is_a else I
            e = I if is_a else K(b)
            def use(s, t):
                return f(v(s), e(t))
            return g(lam([o], lambda z: use(z if not arm else b, z if arm else b)))
        check_row(read(before, 0), is_a == arm)
        n += 1
    print("typed replays and before checks", n)
    return n


if __name__ == '__main__':
    assert check_shorten() == {0: 1, 1: 1076, 2: 11472, 3: 2616, 4: 240}
    assert check_paths() == 22698
    assert typed() == 1156
