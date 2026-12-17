"""Visible older variables at J. Python 3.9+, see visible.md."""
from collections import Counter
from itertools import product
from saved_test import WIDE, TURN, CASES, route, value, supply, slot
from arm_tags import CT, ST, MAIN, put
from asymmetric import D, H, L, R, ID, callbacks
from first_exit import PATH, EXIT, LATE
from bare import proj, const
from replay import G, I, J, K, S, lam, normal, o, pack, order, arrow
from rows import read
from support import check_row


def operation(types, y, modes, main, test, side):
    """L means outer, R means fresh at the first arm only."""
    def outer(x, *big):
        def inner(f, *small):
            def start(i, z):
                j = 1-i
                stay = side[i](proj(2, i), *big)
                go = side[j](proj(2, j), *small)
                pick = modes[i](stay, go)
                choice = y(lam(types, lambda a, *w: test(
                    const(2, a(*put((stay, stay), i, pick))), *w)))
                return f(*put((choice, choice), i, z))

            def unary(a, b):
                return lam([o], lambda v: a(b(v)))

            change = lam([o, o], lambda l, r: x(start(0, l), start(1, r)))
            return main(change, *(unary(a, b) for a, b in zip(big, small)))
        return y(lam(types, inner))
    return y(lam(types, outer))


def typed(s, term, modes, src, before):
    def run(b, g, p):
        y = supply(s, b)
        c = lam(ST, lambda *a: term(b, g, p, *a))
        d = lam(ST, lambda *a: term(b, lam([S], lambda _: b), p, *a))
        def entry(h):
            return const(2, p if h == H else b) if h < L else proj(2, h-2)
        def use(i):
            return c if not before or i == src else d
        return operation(ST, y, list(map(entry, modes)), use(MAIN),
                         d if before else c, [use(0), use(1)])
    return read(run, int(not before))


def matrix():
    counts = Counter()
    for s in CASES:
        for k, t in callbacks(True).items():
            if not value(s, k):
                continue
            kind, src, q, early = route(s, k)
            j = q[0]-2
            for ms in product((D, L, R), repeat=2):
                if kind == PATH:
                    label = MAIN
                else:
                    # Only the mode for h matters.
                    h = j if src == MAIN else 1-j
                    if ms[h] == D or (kind == LATE and ms[h] == L):
                        continue
                    if h != j and ms[h] == R:
                        continue
                    label = j if ms[h] == L else MAIN
                check_row(typed(s, t, ms, label, True), True)
                counts[kind, label == MAIN] += 1
        for k, t in callbacks(False).items():
            if value(s, k):
                for ms in product((L, R, H), repeat=2):
                    check_row(typed(s, t, ms, None, False), True)
                    counts['inside'] += 1
    assert counts == {(PATH, True): 8919, (EXIT, True): 60,
                      (EXIT, False): 207, (LATE, True): 15, 'inside': 3987}
    print('modes', counts)


def visible(s, t, q):
    """Place a different unary tag around every node of the callback."""
    _, tree = normal(lam([o, G, *ST], lambda b, g, *a: t(b, g, b, *a)))

    def size(x):
        return 1 + sum(map(size, x[1]))

    def tagged(use_y):
        def run(b, g, *tags):
            labels = iter(tags)
            def fill(vs, node):
                i, args = node
                mark = next(labels)
                if i == 1:
                    arg, = args
                    return mark(g(lam([o], lambda x: fill([*vs, x], arg))))
                return mark(vs[i](*(fill(vs, a) for a in args)))

            c = lam(ST, lambda *a: fill([b, g, *a], tree))
            if use_y:
                return supply(s, b)(c)
            return c(*slot(q, b, b))
        _, u = normal(lam([o, G] + [S]*size(tree), run))
        seen = []
        while u[0] != 1:
            assert 2 <= u[0] < size(tree)+2
            seen.append(u[0])
            u, = u[1]
        return tuple(seen)
    return tagged(True), tagged(False)


def marks():
    counts = Counter()
    for s in CASES:
        for k, t in callbacks(True).items():
            if not value(s, k):
                continue
            kind, _, q, _ = route(s, k)
            parent, child = visible(s, t, q)
            assert set(child) <= set(parent)
            lost = set(parent)-set(child)
            assert not lost or kind == EXIT
            counts[kind, bool(lost)] += 1
            counts['distinct parent tags'] += len(set(parent))
            counts['lost'] += len(lost)
            counts['repeated'] += int(len(set(parent)) < len(parent))
    assert counts == {(PATH, False): 991, (LATE, False): 5, (EXIT, True): 69,
                      'distinct parent tags': 2590, 'lost': 75, 'repeated': 166}
    print('tags', counts)


def profiles(s):
    ps = set()
    for k in callbacks(True):
        if value(s, k):
            kind, src, q, (f, r, t) = route(s, k)
            assert f or q[0] in (D, L)
            if kind == EXIT and f == L:
                assert r
            if kind == LATE:
                assert s == TURN and (f, r, t) == (L, D, D)
            assert (src != MAIN) == (f == R)
            path = frozenset(x for a, x in
                             ((f, ('f', f)), (r, ('r', 0)), (t, ('t', 0))) if a)
            ps.add((kind, f == R, path))
    return ps


def updates(n):
    # A literal R is present. Other literal requests are immaterial.
    ps = [profiles(TURN if i == 0 else WIDE)
          for i in range(n+1)]
    states = range(n+1)
    for test in product(*ps):
        change = {i for i, (_, switch, _) in enumerate(test) if switch}
        has_late = test[0][0] == LATE
        if any(z[0] == EXIT for z in test) and not has_late:
            # Literal R is Path, so first departure separates.
            continue
        kill = {i for i, (k, _, _) in enumerate(test) if k == EXIT}
        gain = {(i, j) for i in states for j in states if test[i][2]-test[j][2]}
        # With these supplies all non-Path requests have first arm L.
        # Unswitched Exit at L can take either reply.
        # Classify the switches against T. Other exits accept either answer.
        needs = []
        if change:
            for i in sorted(change):
                needs.extend([frozenset([(0, i)]), frozenset([(i, 0)])])
                for j in sorted(kill-change):
                    needs.append(frozenset([(j, i), (j, 0)]))
        yield frozenset(kill), frozenset(gain), tuple(needs)


def graph(n):
    menu = set(updates(n))
    start = frozenset()
    pending = {start}
    edges = {}
    while pending:
        old = pending.pop()
        successors = {}
        for kill, gain, needs in menu:
            if needs and all(w & old for w in needs):
                continue
            new = gain | frozenset((i, j) for i, j in old if i not in kill)
            successors[new] = max(successors.get(new, 0), int(bool(needs)))
            if new not in edges and new != old:
                pending.add(new)
        edges[old] = successors
        assert len(edges) < 10000
    # Longest walk by relaxation. A further increase detects a paid cycle.
    score = {s: 0 for s in edges}
    best = 0
    for _ in range(len(edges)+1):
        revised = {s: max((w+score[t] for t, w in outs.items()), default=0)
                   for s, outs in edges.items()}
        if score == revised:
            best = score[start]
            break
        score = revised
    else:
        best = None
    return len(menu), len(edges), sum(map(len, edges.values())), best


def counts():
    for n, expected in enumerate(((6, 4, 9, 1), (33, 33, 278, 2),
                                  (192, 601, 26053, 3)), 1):
        data = graph(n)
        assert data == expected
        print('visible', n, data)


TYPES = list(ST)
GLOBAL = arrow(CT, o)
RHS = arrow(*(TYPES*3), o)


def source(i, b):
    if i == 5:
        return supply(('B', L, D), b)
    if i == 6:
        return supply(('V', D, (ID, D)), b)
    if i == 7:
        return supply(('B', R, D), b)
    if i >= 3:
        return lam([CT], lambda c: c(proj(2, i-3), K(b), K(b)))
    return supply(TURN if i == 0 else WIDE, b)


def example(i, b, g):
    """Only the final formal e varies, in addition to the global y."""
    def term(*vs):
        a, d, e = (vs[3*j:3*j+3] for j in range(3))
        x, y, f = a[0], d[0], e[0]
        if i == 0:
            end = g(lam([o], lambda z: a[1](d[1](e[1](z)))))
            return x(y(f(end, e[-1](b)), d[-1](b)), a[-1](b))
        if i == 1:
            end = g(lam([o], lambda z: a[-1](e[-1](z))))
            return x(a[1](a[-1](b)), f(e[1](e[-1](b)), end))
        if i == 2:
            return y(d[1](f(e[1](d[-1](b)), e[-1](b))), g(d[-1]))
        if i == 5:
            return a[1](d[1](e[1](g(lam([o], lambda z: x(y(f(z, b), b), b))))))
        if i == 6:
            return g(lam([o], lambda z: a[1](d[1](e[1](z)))))
        if i == 7:
            return g(I)
        def body(z):
            for p in f, y, x:
                z = p(z, b) if i == 3 else p(b, z)
            return z
        return g(lam([o], body))
    return lam(TYPES*3, term)


def scheme(how):
    def build(y, e):
        def first(*a):
            def second(*d):
                c = lam(TYPES, lambda *v: e(*a, *d, *v))
                if how == 'plain':
                    return y(c)
                def mode(s, w):
                    def mark(*v):
                        return e(const(2, a[0](w, s)), *a[1:], *d, *v)
                    if how == 'old':
                        return y(lam(TYPES, lambda *d0: y(lam(TYPES, lambda *u:
                            e(const(2, a[0](w, s)), *a[1:], *d0, *u)))))
                    if how == 'swap':
                        w, s = s, w
                    return y(lam(TYPES, mark))
                bit = lam([o, o], mode)
                return operation(TYPES, y, (bit, bit), c, c, (c, c))
            return y(lam(TYPES, second))
        return y(lam(TYPES, first))
    return lam([GLOBAL, RHS], build)


def examples():
    records = []
    def probe(i, use_r, use_f):
        def run(b, g):
            def term(f, r, t):
                x = g(I)
                if use_f:
                    x = f(x, b)
                return r(x) if use_r else x
            return source(i, b)(lam(TYPES, term))
        return lam([o, G], run)
    check_row(probe(5, True, True), True)
    check_row(probe(5, False, True), False)
    check_row(lam([o, G], lambda b, g: source(6, b)(
        lam(TYPES, lambda f, r, t: g(r)))), True)
    for s in (('V', D, (ID, D)), ('B', L, D), ('B', R, D)):
        for k in callbacks(True):
            if value(s, k):
                kind, _, q, _ = route(s, k)
                assert kind == PATH and q[0] in (D, s[1])
    for how, expected in (('plain', ()), ('marked', ()), ('old', (2,)),
                          ('swap', (0, 1))):
        m = scheme(how)
        assert order(m.ty) == 5
        def row(i):
            return lam([o, G], lambda b, g: m(source(i, b), example(i, b, g)))
        rows = [row(i) for i in range(8)]
        for i, t in enumerate(rows):
            check_row(t, i not in expected)
        assert (normal(pack(rows)) == normal(J)) == (not expected)
        records.append((how, len(rows)-len(expected)))
    print('3 calls, 8 requests', records)


if __name__ == '__main__':
    marks()
    matrix()
    counts()
    examples()
