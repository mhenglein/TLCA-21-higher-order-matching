"""An order chosen partway through the alphabet, §23.3 (IC1)--(IC5).

Python 3.9+ without -O. These checks use the actual two-slot operations.
The lower bound and the maximization over all cuts are ordinary proofs.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import sys

from both_orders import (P, b, book, bound, controls, cost, depth, embedding,
                         encoder, equation_check, g, graft, iterative, jobs, lam,
                         node, o, order, recover, row, source_at, src,
                         supply, tc, ty, validate, word, words, worst)


def beta(a, r):
    return 1 if a == r == 0 else 2*a


@lru_cache(None)
def best(t, c, k):
    h = 2**(k+max(0, c-1))
    now = 1+bound(t, h)
    if t <= 1 or h >= t:
        # Splitting can give at most 4+3(t-1)4^(t-1) at t >= 1.
        return now, False
    later = sum(w*best(t-1, c+i, k)[0] for i, w in enumerate((1, 2, 1)))
    return max(now, later), later > now


def count(m, s):
    return depth(m, 2*s-1) + sum(best(s-a-1, 0, beta(a, r))[0]
                                 for a in range(s) for r in range(3))


@lru_cache(None)
def full(t, c, k):
    """Literal recurrence, with neither the shortcut nor the closed sum."""
    n = 2**(k+max(c-1, 0))
    now = 1+sum(3*4**(t-1-i//n) for i in range(t))
    more = 0 if not t else sum(full(t-1, c+i+j, k) for i, j in product(range(2), repeat=2))
    return max(now, more)


def check_numbers():
    for t, c, k in product(range(13), range(7), range(6)):
        assert best(t, c, k)[0] == full(t, c, k)
    print('three slots, contributions and totals')
    for s, expected in enumerate((4, 17, 75, 348, 1_738, 8_806), 1):
        assert count(3, s) == expected
        print(s, [best(s-1-a, 0, beta(a, r))[0] for a in range(s)
                  for r in range(3)], count(3, s))
    big = count(4, 288)
    assert 207*4**288 < big < 208*4**288
    print('four slots, calls', big)
    print('dividing by 2^576, integer part', big//4**288)


def groups(a, r):
    """Before any new bits. Pairs (group, primary field), X first."""
    earlier = [(x, y) for x in range(a) for y in range(2)]
    return earlier if r else earlier[:-1]+[(a, 0)]


class Cut:
    def __init__(self, names, s, a, r, prefix, start):
        self.prefix = prefix
        self.start = start
        t = s-start//2
        nbits = beta(a, r)+max(0, len(prefix)-1)
        n = min(max(1, t), 2**nbits)
        perms, schedule = worst(tuple(range(start//2, s)), n)
        self.vars = groups(a, r) + list(prefix[:-1])
        assert len(self.vars) == nbits
        # The first bits specify the order. The others have a fixed value.
        # Always read the current bit on exit 0.
        self.used = self.vars[:(n-1).bit_length()]
        if not r and (a, 0) not in self.used:
            self.used.append((a, 0))
        self.variants = []
        vs = [prefix+tuple(start+j-2 for j in w) for w in words(t+1)[:-1]]
        for k, string in enumerate(product('lr', repeat=(n-1).bit_length())):
            val = dict.fromkeys(self.vars, 'r')
            val.update(zip(self.vars, string))
            p = perms[k % n]
            loc = tuple(embedding(word(p), schedule))
            shift = {v: len(names)+i for v, i in zip(vs, loc)}
            assert len(shift) == len(vs) == 4**t-1
            for v, i in shift.items():
                assert schedule[i-len(names)] == p[v[-1]//2-start//2]
            self.variants.append((val, p, shift))
        names.extend(schedule)
        self.anchor = len(names)
        names.append(prefix[-1]//2 if prefix else a)


def selected(a, w, stop):
    return tuple(x for x in w if 2*a+2 <= x < stop)


def allocate(s, split):
    names, roots, cuts, pending = [], {}, {}, set()

    def rec(a, r, start, w):
        if start == 2*s or not split(s-start//2, len(w), beta(a, r)):
            leaf = Cut(names, s, a, r, w, start)
            assert (a, r, w) not in roots
            roots[a, r, w] = leaf.anchor
            cuts[a, r, start, w] = leaf
            return
        for ys, xs in product((1, 0), repeat=2):
            picked = w+(start,)*ys
            pending.add((a, r, w+(start,)))
            pending.add((a, r, picked+(start+1,)))
            rec(a, r, start+2, picked+(start+1,)*xs)
    for a, r in product(range(s), range(3)):
        rec(a, r, 2*a+2, ())
    assert pending == {key for key in roots if key[2]}
    assert len(roots) == len(cuts)
    return names, roots, cuts

def make_tree(s, anchors, cuts):
    def exit_tree(a, r):
        def idx(w, shift=None):
            if shift and w in shift:
                return shift[w]
            return anchors[a, r, w]

        i, q, k = (anchors[a, x, ()] for x in (1, 0, 2))

        def letter(d, w, first):
            if first is None and (a, r, d, w) in cuts:
                leaf = cuts[a, r, d, w]
                return route(leaf, leaf.variants, 0)
            if d == 2*s:
                assert first is not None
                return finish(w, first)
            left = w+(d,)
            return node(idx(left, first), 1-d % 2, letter(d+1, left, first),
                        letter(d+1, w, first))

        def route(leaf, variants, j):
            if j == len(leaf.used):
                (_, _, shift), = variants
                return letter(leaf.start, leaf.prefix, shift)
            x = leaf.used[j]
            if isinstance(x, tuple):
                y, slot = x
                pos = anchors[y, slot+1, ()], 1-slot
            else:
                pos = idx(tc.seen(leaf.prefix, x)), x % 2

            def arm(d):
                group = [v for v in variants if v[0][x] == d]
                return route(leaf, group, j+1) if group else None
            return node(*pos, arm('l'), arm('r'))

        def finish(w, shift):
            z = w[-1] if w else 2*a
            early = node(anchors[a-1, 2, ()], 0) if a and not r else None
            late = None
            for p in range(2*a+2, 2*s):
                if p in w:
                    continue
                old = early if p < z else late
                pair = (old, None) if (p ^ 1) in w else (None, old)
                v = node(idx(tc.seen(w, p), shift), p % 2, *pair)
                if p < z:
                    early = v
                else:
                    late = v
            if r == 2:
                inner = node(i, 1, None, node(k, 0, early if w else late))
            elif r == 1:
                inner = node(i, 1, node(q, 0), early if w else late)
            else:
                inner = node(q, 0, early, None if w else late)
            if not w:
                return inner
            arms = (inner, late) if (z ^ 1) in w else (late, inner)
            return node(idx(w, shift), z % 2, *arms)
        return letter(2*a+2, (), None)

    tree = None
    for a in reversed(range(s)):
        q, i, k = (anchors[a, r, ()] for r in range(3))
        tree = node(i, 0, node(q, 1, exit_tree(a, 0), exit_tree(a, 1)),
                    node(k, 1, exit_tree(a, 2), tree))
    return tree


def verify(names, tree):
    seen = set()

    def check(t, path):
        if t is not None:
            v, left, right = t
            assert v not in path
            seen.add(v[0])
            check(left, path | {v})
            check(right, path | {v})
    check(tree, set())
    assert seen == set(range(len(names)))

def cases(s, anchors, cuts):
    _, _, old = tc.plan(s)
    original = {k: v for v, k in old.items()}
    for key, spec, hit, compare in tc.cases(s, old):
        name, a, p = key[0], key[1], key[2] if len(key) > 2 else None
        if name == 'control' and p in (1, 3, 7):
            yield key, spec, anchors[original[hit]], ()
            continue
        if name in ('root', 'second'):
            continue
        if name == 'control':
            r = 1 if p in (2, 4) else 2
        else:
            r = 0 if name == 'boundary' else p
        w = key[3] if len(key) > 3 else ()
        chosen = w[:-1] if name == 'parent' else w
        for start in range(2*a+2, 2*s+1, 2):
            leaf = cuts.get((a, r, start, selected(a, chosen, start)))
            if leaf is not None:
                break
        assert leaf is not None
        if name == 'witness' and w[-1] < start:
            # At every prefix node forbid ALL mates, including old and current bits.
            yield ('prefix', a, r, w), spec, anchors[original[hit]], ()
            continue
        for num, (val, perm, shift) in enumerate(leaf.variants):
            if name == 'boundary' and 'l' in val.values():
                continue
            out = list(spec)
            for c in range(a):
                out[c] = tuple('+r'+val[c, j] for j in range(2) if (c, j) in val)
            if r == 0:
                if a:
                    y = '!r' if name in ('start', 'boundary') else 'r-'
                    out[a-1] = out[a-1][0], y
                y = '+ll' if name in ('start', 'boundary', 'order') else spec[a][1]
                out[a] = '+l'+val[a, 0], y
            for z in leaf.prefix[:-1]:
                h = z//2
                if isinstance(out[h], str):
                    u, v = out[h].lower()
                    assert u in 'lr' and v in 'lr'
                    out[h] = '+'+u+v, '+'+v+u
                pair = list(out[h])
                pair[1-z % 2] = '+l'+val[z]
                out[h] = tuple(pair)
            for x, y in enumerate(perm, start//2):
                out[y] = spec[x]

            def lift(j):
                c, d, v = original[j]
                if (a, r) == (c, d) and v in shift:
                    return shift[v]
                return anchors[c, d, v]
            yield (*key, leaf.prefix, num), tuple(out), lift(hit), tuple(lift(j) for j in compare)

    for key, spec, hit in controls(s, anchors, jobs(s)):
        if key[0] == 'switch':
            a = key[1]//2
            spec = (('+rr', '+rr'),)*a+spec[a:]
        yield key, spec, hit, ()


def divide(t, c, k):
    return best(t, c, k)[1]


def direct(s, split=divide, reverse=False):
    names, anchors, cuts = allocate(s, split)
    tree = make_tree(s, anchors, cuts)
    verify(names, tree)
    tail = node(anchors[s-1, 2, ()], 0)
    for v in reversed(jobs(s)):
        i = src(anchors, v)
        tail = node(len(names)+v, v % 2, node(i, 1-v % 2), tail)
    final = graft(s, tree, anchors, tail)
    size = len(names)+depth(3, 2*s-1)
    if split is divide:
        assert size == count(3, s)
    names += [v//2 for v in jobs(s)]
    roles = Counter()
    flipped = total = longest = 0
    for key, spec, i, flips in cases(s, anchors, cuts):
        actual, steps = source_at(final, names, spec)
        assert actual == i, (s, key, spec, i, actual, steps)
        total += steps
        longest = max(longest, steps)
        roles[key[0]] += 1
        for j in flips:
            assert i < j, (s, key, spec, i, j)
            if reverse:
                assert source_at(final, names, spec, (i, j))[0] is None, (s, key, spec, i, j)
                flipped += 1
    print(s, size, len(cuts), sum(roles.values()), flipped, total, longest)
    print(roles)
    return size

def example():
    # Keep one interval: the right arm of y_q, with controls 1 to 4.
    m, s = 3, 4
    names, anchors, cuts = allocate(s, divide)
    q, i = (anchors[0, r, ()] for r in (0, 1))
    main = make_tree(s, anchors, cuts)[1][2]
    selected_names = names[q:i+1]
    d = len(selected_names)
    assert d == 74 and selected_names[0] == selected_names[-1] == 0

    def restrict(v):
        if v is not None:
            (idx, j), l, r = v
            assert q <= idx <= i
            return node(idx-q, j, restrict(l), restrict(r))

    def test_tree(v):
        return restrict(node(i, 0, node(q, 1, None, v)))

    def packed(v):
        def term(y, spare):
            def write(t, fs):
                if t is None:
                    return spare
                (idx, j), l, r = t
                return fs[idx][j](write(l, fs), write(r, fs))

            def step(fs):
                if len(fs) == len(selected_names):
                    return write(test_tree(v), fs)
                code = book(m)[selected_names[len(fs)]]
                return y(lam([P]*m, lambda *ff:
                             recover(m, ff, code, lambda pair: step(fs+(pair,)), spare)))
            return step(())
        return lam([ty(m), o], term)

    central = test_tree(main)
    verify(selected_names, central)
    ans = packed(main)
    assert cost(ans) == d and order(ans.ty) == 5
    validate(ans, set())
    us = []
    types = Counter()
    for key, specs, source, _ in cases(s, anchors, cuts):
        if key[0] in ('switch', 'stop', 'delay') or key[1] != 0:
            continue
        if key[0] == 'control':
            if key[2] > 4:
                continue
        elif key[2] != 1:
            continue
        assert source_at(central, selected_names, specs)[0] == source-q
        u = encoder(m, [supply(a) for a in specs])
        validate(u, {b, g})
        assert order(u.ty) == 4
        us.append(u)
        types[key[0]] += 1
        assert iterative(row(ans(u, b), 0), limit=1_000_000), key

    head, after_y, skip_y = main
    second, choice, skip_x = after_y
    opposite, left, right = choice
    assert head == (anchors[0, 1, (2,)], 1)
    assert second == (anchors[0, 1, (2, 3)], 0)
    assert opposite == (head[0], 0) and left and right
    assert len(us) == 544
    print('single interval m, s, rows, minimum', m, s, len(us), d, types)

    def replace_choice(l, r):
        return packed((head, (second, (opposite, l, r), skip_x), skip_y))

    equation_check(us, ans, replace_choice(right, left), d,
                   extra_controls=(replace_choice(left, left), replace_choice(right, right)),
                   product_limit=36_000_000)


if __name__ == '__main__':
    sys.setrecursionlimit(4500)
    check_numbers()
    example()
    print('Four names with four prescribed cut rules')
    for split, expected in ((lambda t, c, k: t >= 2, 258),
                            (lambda t, c, k: c < 2, 285),
                            (lambda t, c, k: t > 0, 258),
                            (lambda t, c, k: (t+c+k) % 2 == 1, 348)):
        assert direct(4, split, True) == expected
    print('Optimized cuts')
    for size in range(1, 7):
        direct(size, reverse=True)
