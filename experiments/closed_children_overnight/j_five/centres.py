"""Small independent checks for centres.md, standard library and local modules."""
from functools import lru_cache
from itertools import permutations, product

from blocks import probes as probe_tables
from insertion import observe, scan
from joint import C, W
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word


def op(t, second, b, f, c):
    if t == 't':
        return c(K(f(b)), I)
    if t == 'u' and second:
        return c(I, f)
    return c(f, I)


def probes():
    checked = 0
    for t, second in product('qtsu', (False, True)):
        tab = {}
        for rho in codes(2):
            result = observe(1, lambda b, p, z, w: op(
                t, second, b, w, lam([S, S], lambda *v: word(rho, v, z))))
            fire = int(t == 'u' and second)
            end = 'Z' if t == 't' and 0 in rho else 'I'
            assert result == ((0,) if fire in rho else (), end)
            tab[rho] = result
            assert scan(tab, [('v', i) for i in rho], 'I') == (
                (('w', 0),) if fire in rho else (), end)
            checked += 1
    print(checked, "typed probes and scans including mixed stops")


def compose(fs):
    return lam([o], lambda z: word(range(len(fs)), fs, z))


def witness(pi, drop=False):
    # The second operation on the marked copy is outermost.
    # On u, the shadows (other uses of y2) are placed earlier on d'.
    def make(y1, y2, e, *outside):
        def prepare(index, first, other):
            if index < 0:
                w = compose([first[-1], *first[:-1]])
                later = [other[i] for i in pi] + [other[-1]]
                return y1(w, lam([S, S], lambda x, _: e(x, compose(later))))
            if drop and index == 0:
                return prepare(index-1, [I]+first, [I]+other)
            return y2(outside[index], lam([S, S], lambda u, v:
                      prepare(index-1, [u]+first, [v]+other)))
        return y2(compose(outside), lam([S, S], lambda u, v:
                  prepare(len(pi)-1, [u], [v])))
    return lam([W, W, C] + [S]*len(pi), make)


def inside(x, t, b, p, z, fs):
    def start(a, d):
        if t == 't':
            return a(b)
        if t == 's':
            return a(z)
        return a(d(z))
    ys = [lam([S, C], lambda w, c: op(t, second, b, w, c))
          for second in (False, True)]
    return x(*ys, lam([S, S], start), *fs)


def typed():
    readings = rows_checked = packed = 0
    assert order(J.ty) == 4 and order(W) == 4 and order(C) == 3
    for n in range(1, 5):
        base = tuple(range(n))
        for pi in permutations(base):
            x = witness(pi)
            assert order(x.ty) == 5
            for t in 'tsu':
                out = observe(n, lambda b, p, z, *fs: inside(x, t, b, p, z, fs))
                assert out == (pi if t == 'u' else base, 'Z' if t == 't' else 'I')
                readings += 1
            for drop in (False, True):
                if drop and (pi[0] != 0 or n == 1):
                    continue
                term = witness(pi, drop)
                rows = []
                for t in 'qtsu':
                    def row(b, g, p):
                        if t == 'q':
                            y = lam([S, C], lambda w, c: c(w, I))
                            e = lam([S, S], lambda a, d: g(lam([o], lambda z: a(d(z)))))
                            return term(y, y, e, *([I]*n))
                        want = pi[0] if t == 'u' else 0
                        return inside(term, t, b, p, p,
                                      [K(p) if j == want else K(b) for j in base])
                    result = read(row, t != 'q')
                    check_row(result, not (t == 'u' and drop))
                    rows.append(result)
                    rows_checked += 1
                assert (normal(pack(rows)) == normal(J)) == (not drop)
                packed += 1
    print(readings, "open readings,", rows_checked, "rows by two evaluators,",
          packed, "packed J tests")


# One centre, one marked track and three outside tracks on private
# ordinary lines. Every outside subset has an ordinary shadow.
# The marked track uses P (pass on 12 and emit there) or A (same
# emission but stop). Outside use R,L,V,U,G as defined in blocks.py.
# A head may either forbid 0/1, copy membership of 0/1, or ignore.
# Coordinates within a block can be split, so earlier includes equal.
TABS = probe_tables()
COLORS = range(8)


def subset(a, b):
    return a & b == a


def supersets(a):
    return (b for b in COLORS if subset(a, b))


@lru_cache(None)
def action(rule, x, y):
    result = 0
    for k, f in enumerate(rule):
        bit = 1 << k
        if (f == 'R' and bit & x) or (f == 'L' and bit & y):
            return None
        if (f == 'V' and bit & x) or (f == 'U' and bit & y):
            result |= bit
    return result


@lru_cache(None)
def direct(rule, x, y):
    # Use actual open probe tables instead of the symbolic color rule.
    result = 0
    for k, f in enumerate(rule):
        bit = 1 << k
        rho = tuple(i for i,z in enumerate((x,y)) if bit & z)
        emitted, end = TABS[f][rho]
        assert (emitted, end) == TABS[f][rho[::-1]]
        if end != 'I':
            return None
        if emitted:
            result |= bit
    return result


def finite(word, passes, stops):
    # Ordinary closure on one particular finite block list.
    types = [set(supersets(a)) for a in word]
    while True:
        old = list(map(frozenset, types))
        for i, here in enumerate(old):
            guards = set().union(*old[:i+1])
            for rule, x, y in product(passes, guards, here):
                b = direct(rule, x, y)
                if b is not None:
                    types[i].update(supersets(b))
        if old == types:
            break
    ok = set()
    for rule, x, y in product(stops, set().union(*types), types[-1]):
        b = direct(rule, x, y)
        if b is not None:
            ok.add(b)
    return types, ok


def subseq(a, b):
    it = iter(b)
    return all(x in it for x in a)


@lru_cache(None)
def shuffles(a, b):
    if not a or not b:
        return {a+b}
    out = {(a[0],)+s for s in shuffles(a[1:], b)}
    out |= {(b[0],)+s for s in shuffles(a, b[1:])}
    if a[0] == b[0]:
        out |= {(a[0],)+s for s in shuffles(a[1:], b[1:])}
    return out


def basis(passes, stops):
    # The mark in a minimal premise here is always last. Inferences
    # use one marked point before (or in) the other marked block.
    keep = {x: set() for x in COLORS}

    def add(c, word):
        words = keep[c]
        if any(t[-1] == word[-1] and subseq(t[:-1], word[:-1]) for t in words):
            return False
        keep[c] = {w for w in words if w[-1] != word[-1]
                   or not subseq(word[:-1], w[:-1])} | {word}
        return True

    for c in COLORS:
        for b in supersets(c):
            add(b, (c,))

    def joins(rs):
        for rule, x, y in product(rs, COLORS, COLORS):
            out = action(rule, x, y)
            if out is None:
                continue
            for a, b in product(keep[x], keep[y]):
                # Either the marks coincide, or the first is earlier.
                placed = {(s+(b[-1],)) for s in shuffles(a, b[:-1])}
                if a[-1] == b[-1]:
                    placed |= {s+(b[-1],) for s in shuffles(a[:-1], b[:-1])}
                for word in placed:
                    yield out, word

    while True:
        additions = set(joins(passes))
        changed = False
        for out, witness in sorted(additions, key=lambda z: len(z[1])):
            for c in supersets(out):
                changed |= add(c, witness)
        if not changed:
            break
    closed = keep
    appends = set(joins(stops))
    keep = {x: set() for x in COLORS}
    for out, witness in sorted(appends, key=lambda z: len(z[1])):
        add(out, witness)
    return closed, keep


def basis_tests():
    cases = [
        (('RGG',), ('GLG',)),
        (('RUG', 'URL', 'GUR'), ('VRU', 'RGL')),
        (('VRG', 'URG', 'ULR'), ('RVG', 'UGL')),
        (('LRG', 'GLR', 'RGL'), ('RUG', 'GRU', 'UGR')),
        (('VUV', 'RVR', 'VRL'), ('RRV', 'RUL')),
    ]
    tested = comparisons = max_guard = 0
    for passes, stops in cases:
        types, appends = basis(passes, stops)
        max_guard = max(max_guard, *(len(w)-1 for sets in (types, appends)
                                      for words in sets.values() for w in words))
        for i in range(1, 5):
            for word in product((3, 5, 6, 7), repeat=i):
                expect, last = finite(word, passes, stops)

                def lookup(b, end):
                    return {c for c, items in b.items() if any(
                        w[-1] == word[end] and subseq(w[:-1], word[:end])
                        for w in items)}
                assert [lookup(types,j) for j in range(i)] == expect
                assert lookup(appends, i-1) == last
                tested += 1
                comparisons += i+1
    assert max_guard >= 2
    print(tested, "word comparisons,", comparisons, "sets checked, longest guard", max_guard)


# Two consumed centres on a common step. On t and s the local reading
# ends at its own centre. u and v may read either or both centres.
# Use actual table entries, including guards and repeated indices.
END = -1


def run_events(tab, stream):
    seen = ()
    emitted = None
    fire, end = TABS[tab][()]
    assert not fire and end == 'I'
    for index, place in stream:
        if index in seen:
            continue
        seen += (index,)
        fire, end = TABS[tab][seen]
        if fire and emitted is None:
            emitted = place
        if end != 'I':
            break
    return emitted, end


@lru_cache(None)
def projected_cases(t, indices):
    groups = (0, 1)
    if t in groups:
        paths = [(t,), (1-t, t), (2, t), (1-t, 2, t), (2, 1-t, t)]
    else:
        paths = codes(3)
    # V/U emit on 1/2. A needs 1 before 2 and stops, P passes.
    tabs = ('V', 'U', 'P', 'Q', 'A', 'G', 'left', 'right')
    choices = set()
    for path, tab in product(paths, tabs):
        # left/right give a stop at the specified index, emitting there.
        if tab in ('left', 'right'):
            def events(stream):
                first = int(tab == 'right')
                return next((((pos, choice), 'Z') for i, (pos, choice) in stream
                             if i == first), (None, 'I'))
        else:
            def events(stream):
                return run_events(tab, stream)

        def project(mask):
            stream = []
            for j in path:
                show = j < 2 and bool(mask & (1 << j))
                if t == j and not show:
                    continue
                stream.append((indices[j], (j, int(j < 2 and not show))))
            return events(stream)
        full = project(3)
        if t in groups:
            if full[0] != (t, 0):
                continue
        elif full[1] != 'I':
            continue
        p = [project(m) for m in range(4)]
        assert all(end == 'I' or t in groups and m & (1 << t)
                   for m, (_, end) in enumerate(p))
        poses = tuple(END if a is None else 2*path.index(a[0])+a[1]
                      for a, end in p)
        served = tuple(j in path and full[0] == (j, 0) for j in groups)
        dropped = tuple(j in path and not served[j] for j in groups)
        choices.add((poses, served, dropped, full[1] == 'Z'))
    return choices


def projections():
    total = loss = both = shared = 0
    for indices in product((0, 1), repeat=3):
        for layout in product(*(projected_cases(t, indices) for t in range(4))):
            lost = any(any(row[2]) for row in layout)
            mixed = any(row[3] for row in layout) and any(
                not row[3] and any(row[1]) for row in layout)
            # When the two centres use one physical name, it has a
            # single index and no track reads both its positions.
            common = indices[0] == indices[1] and all(
                sum(used)+sum(drop) <= 1 for _, used, drop, _ in layout)
            for poses, used, drop, stop in layout:
                hidden, first, second, actual = poses
                assert first == (actual if used[0] else hidden)
                assert second == (actual if used[1] else hidden)
                assert min((j for j in poses[:3] if j != END),
                           default=END) == actual
            total += 1
            loss += lost
            both += mixed
            shared += common
    assert 0 < loss < total and both and shared
    print(total, "projected four-track cases,", loss, "with losses,",
          both, "mixed,", shared, "consistent with one marked name")


def splits():
    tests = drops = 0
    for k in range(2, 5):
        for marked in range(1, 5):
            for last in product(range(k), repeat=marked):
                # All other tracks see the whole split.
                for child in range(k):
                    old = set(range(5))
                    visible = {i for i in range(5) if i >= marked or last[i] >= child}
                    marks = {i for i, j in enumerate(last) if j == child}
                    if marks:
                        assert marks <= visible <= old
                        assert (visible < old) == (child > min(last))
                        drops += visible < old
                tests += 1
    print(tests, "simultaneous splits,", drops, "strict losses in their marked groups")


if __name__ == '__main__':
    probes()
    typed()
    projections()
    splits()
    basis_tests()
