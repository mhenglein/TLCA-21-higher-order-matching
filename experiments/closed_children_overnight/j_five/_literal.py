"""Reference search for literal.md on normalized tuples from check.py.

Small examples only. Build the reachable clauses, then use least closure.
No cutoffs or depth-first assumptions about cycles in the decision rules.
"""
from functools import lru_cache
from itertools import product
from replay import normal, o, order


def domains(t):
    args = []
    while isinstance(t, tuple):
        a, t = t
        args.append(a)
    assert t == o
    return tuple(args)


def columns(t):
    # Arity of each new local in each child.
    assert order(t) <= 4
    return tuple(tuple(len(domains(x)) for x in domains(d)) for d in domains(t))


def erase(xs, z, h):
    # Entries: 0 miss, 1 constant z, 2+2j projection, 3+2j wrapped.
    return tuple(0 if (x == 1 and not z or x >= 3 and x % 2 and not h)
                 else x for x in xs)


def tuples(supplies):
    # Two tuples of closed typed terms. The only rigid heads are 'a','c'.
    a, b = supplies
    assert [x.ty for x in a] == [x.ty for x in b]
    return tuple((columns(x.ty), normal(x)[1], normal(y)[1]) for x, y in zip(a, b))


def valid(ar, row):
    t, w, xs = row
    return (t in (0, 1) and w in ('a', 'ca', 'z', 'cz', 'ha', 'hz')
            and len(ar) == len(xs) and all(0 <= x < 2*r + 2 for r, x in zip(ar, xs))
            and erase(xs, 'z' in w, 'h' in w) == xs)


def state(ar, rows):
    # Canonicality up to all permutations is unnecessary for finiteness.
    seq = sorted(set(rows))
    assert all(valid(ar, r) for r in seq)
    for t in (0, 1):
        for a in 'ac':
            assert sum(a in w for i, w, xs in seq if i == t) <= 1
    chars = [xs for t, w, xs in seq]
    keep = list(dict.fromkeys(zip(ar, zip(*chars))))
    return tuple(r for r, _ in keep), tuple(
        (t, w, tuple(col[j] for r, col in keep)) for j, (t, w, _) in enumerate(seq))


def menus(cols, tree, row):
    """Emit lists of (child index, row), once per selected written occurrence."""
    color, word, old = row

    def walk(expr, depth, pre, leaf):
        i, args = expr
        if i == 'c':
            if pre == 'c':
                yield from walk(args[0], depth, '', leaf)
            return
        if i == 'a' or i >= len(cols):
            if not pre and leaf == i:
                yield ()
            return

        rs = cols[i]
        assert len(rs) == len(args)
        # Each v is either the leaf of W or all of W.
        ends = [(j, '') for j in range(len(rs))]
        if leaf in ('a', 'z'):
            ends.append((None, ''))
        if pre:
            ends.extend((j, pre) for j in range(len(rs)))
        for v, restore in ends:
            remaining = '' if restore else pre
            # A surviving k occupies a slot different from v.
            prefixes = [None]
            if remaining:
                prefixes.extend(j for j, r in enumerate(rs) if j != v and r)
            for k in prefixes:
                label = remaining if k is None else 'h'
                suffix = leaf if v is None else 'z'
                keep = erase(old, v is None and leaf == 'z', k is None and label == 'h')
                choices = []
                for j, r in enumerate(rs):
                    if j == v:
                        choices.append([1])
                    elif j == k:
                        choices.append([3+2*l for l in range(r)])
                    else:
                        choices.append([0] + [2+2*l for l in range(r)])
                for slots in product(*choices):
                    first = i, (color, label + suffix, keep + slots)
                    parts = []
                    for j, val in enumerate(slots):
                        if not val:
                            continue
                        if j == v:
                            q, base = restore, leaf
                        else:
                            q, base = (remaining if j == k else ''), depth + val//2 - 1
                        parts.append(walk(args[j], depth + rs[j], q, base))
                    for more in product(*parts):
                        yield (first,) + sum(more, ())

    for out in walk(tree, len(cols), word[:-1], word[-1]):
        assert all(len(r[2]) == len(old) + len(cols[i]) for i, r in out)
        assert all(sum(a in r[1] for _, r in out) <= int(a in word) for a in 'ac')
        yield out


def local(ar, rows, i):
    # A local rule. Keep old columns until after first-order tests.
    groups = [[] for _ in range(ar[i])]
    for t, w, xs in rows:
        x = xs[i]
        if not x or (x == 1 and w != 'z'):
            return None
        if x == 1:
            continue
        if x % 2:
            if w[0] != 'h':
                return None
            w = w[1:]
            xs = erase(xs, 'z' in w, False)
        groups[x//2-1].append((t, w, xs))
    return tuple(tuple(g) for g in groups if g)


@lru_cache(maxsize=1024)
def first(ar, rows, root=None):
    # Rather than materialize all vectors, match a tree from the root.
    if root is not None:
        parts = local(ar, rows, root)
        return parts is not None and all(first(ar, g) for g in parts)
    if all(w == 'a' for _, w, _ in rows):
        return True
    if all(w[0] == 'c' for _, w, _ in rows):
        if first(ar, tuple((t, w[1:], xs) for t, w, xs in rows)):
            return True
    for j in range(len(ar)):
        parts = local(ar, rows, j)
        # A unanimous projection with no prefix gives no progress.
        if parts is not None and parts != (rows,) and all(first(ar, g) for g in parts):
            return True
    return False


def clauses(params, s):
    ar, rows = s
    groups = [tuple(r for r in rows if r[0] == t) for t in (0, 1)]
    if first(ar, rows):
        yield 'tree', ()
        return
    if not all(groups):
        return
    if not all(first(ar, g) for g in groups):
        return
    for i in range(len(ar)):
        sub = local(ar, rows, i)
        if sub is not None and sub != (rows,):
            yield 'local', tuple(state(ar, g) for g in sub)
    if len(rows) <= 2:
        if all(w[0] == 'c' for _, w, _ in rows):
            yield 'c', (state(ar, [(t, w[1:], xs) for t, w, xs in rows]),)
        for cs, f, g in params:
            ways = [menus(cs, (f, g)[r[0]], r) for r in rows]
            for batch in product(*ways):
                reqs = [[] for _ in cs]
                for i, r in sum(batch, ()):
                    reqs[i].append(r)
                yield 'call', tuple(state(ar + block, rs)
                                    for block, rs in zip(cs, reqs) if rs)
        return

    # Different roots. Both first-order tests already passed.
    for i, j in product(range(len(ar)), repeat=2):
        if i != j:
            sep = [(t, 'z', tuple(int(k == b) for k in range(len(ar))))
                   for t, b in enumerate((i, j))]
            yield 'split', (state(ar, sep),)
    # A local root against a rigid root.
    for u, v in ((0, 1), (1, 0)):
        if len(groups[v]) != 1:
            continue
        ((_, w, xs),) = groups[v]
        if w[0] not in 'ac':
            continue
        for i, r in enumerate(ar):
            if xs[i] < 2 and first(ar, groups[u], i):
                sub = [(v, w, xs + (xs[i],)), (u, 'z', (0,)*len(ar) + (1,))]
                yield 'proxy', (state(ar + (r,), sub),)


def decide(params, start, stats=None):
    # Least closure over the reachable part, without enumerating unused columns.
    todo = [start]
    rules = {}
    while todo:
        s = todo.pop()
        if s in rules:
            continue
        choices = set(clauses(params, s))
        rules[s] = choices
        todo.extend(t for _, ts in choices for t in ts if t not in rules)
    won = set()
    while True:
        layer = {s for s, choices in rules.items() if s not in won
                 and any(all(t in won for t in ts) for _, ts in choices)}
        if not layer:
            break
        won.update(layer)
    if stats is not None:
        stats['states'] = len(rules)
        stats['max_rows'] = max(len(s[1]) for s in rules)
        stats['rules'] = sorted({name for choices in rules.values() for name, _ in choices})
    return start in won


START = state((), [(0, 'a', ()), (1, 'ca', ())])
