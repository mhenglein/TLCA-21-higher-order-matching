"""Typed checks for path_split.md. Python 3.9+, standard library."""
from collections import Counter
from functools import lru_cache
from itertools import product

import choice_words as cw
import first_child as fc
from bare import const, proj
from branch_sites import H, trees
from first_child import C, LEFT, RIGHT, TYPES, Y, N
from replay import I, J, K, ROW, S, arrow, lam, normal, o, order, pack
from rows import P, read
from support import check_row


# All indices here are zero-based except paths of a tree, as in first_child.
QC = arrow(*TYPES, o, o, o, o)
GOAL = normal(ROW)
MAIN = None
BRANCH = (0, 1)


def call(y, main, a, side, queries):
    """Full order-four operator on holes, including query holes."""
    def outer(*big):
        saved = a(*big)

        def inner(*small):
            fresh = a(*small)

            def change(s, n):
                if n == 1:
                    return lam([o], lambda z: big[s](small[s](z)))

                def body(*zs):
                    def arm(i):
                        reply = side[s, i](*big)
                        tags = tuple(fresh if j == i else reply for j in range(n))
                        marked = fc.probe(y, a, big, s, tags)
                        words = [marked if j == i else saved for j in range(n)]
                        ans = queries[s](*big, saved, *words)
                        return small[s](*(zs[i] if j == i else ans for j in range(n)))
                    return big[s](*(arm(i) for i in range(n)))
                return lam([o]*n, body)
            return main(*(change(s, n) for s, n in enumerate(N)))
        return y(lam(TYPES, inner))
    return y(lam(TYPES, outer))


def generic():
    def op(y, main, a, d0, d1, e0, e1, q, t):
        side = dict(zip(product(BRANCH, repeat=2), (d0, d1, e0, e1)))
        return call(y, main, a, side, (q, t))
    expr = lam([Y]+[C]*6+[QC, QC], op)
    assert list(map(order, [o, P, C, QC, Y, J.ty, expr.ty])) == [1, 2, 3, 3, 4, 4, 5]
    assert order(expr.ty[1]) == 4
    return expr


OP = generic()


@lru_cache(None)
def fixed(j):
    return lam([*TYPES, o, o, o], lambda *xs: xs[len(TYPES)+j])


@lru_cache(None)
def query(tree, rho, slot):
    """An expression for each column on one active input, in isolation."""
    def body(f, r, t, out, left, right):
        args = (f, r, t)

        def visit(c, path):
            if not path:
                return out
            v, i = c[0], path[0]
            if v == slot:
                return (left, right)[i-1]
            return args[v](*(visit(c[i], path[1:]) if a == i else out
                             for a in range(1, N[v]+1)))
        return visit(tree, rho)
    return lam([*TYPES, o, o, o], body)


def use(y, active, dark, label, qs, op=OP):
    return op(y, active if label is MAIN else dark, dark,
              *(active if (s, i) == label else dark
                for s, i in product(BRANCH, repeat=2)), *qs)


def test(body, level=0, expect=True):
    t = read(body, level)
    check_row(t, expect)
    return t


def local_examples():
    # The SAME queries use one earlier slot V throughout.
    body = lam([P, *TYPES, o, o, o], lambda v, f, r, t, out, l, h: v(l, h))
    assert order(body.ty) == 3
    hits, outcomes = [], Counter()
    for mode, v, lab in (('exit', RIGHT, (0, 1)), (fc.LATE, LEFT, MAIN),
                         (fc.DIRECT, LEFT, MAIN), (fc.REFLECT, RIGHT, MAIN)):
        def example(b, g, p, style):
            y = cw.supply(mode, b)
            c = cw.supplied(mode, b, g, (I, I, I))
            dead = cw.supplied(mode, b, lam([S], lambda _: b), (I, I, I))
            if style == 'original':
                return y(c)
            prev = (LEFT if v is RIGHT else RIGHT) if style == 'opposite' else v
            choose = (body(prev), fixed(0))
            if style == 'none':
                return use(y, dead, dead, lab, choose)
            if style == 'all':
                return OP(y, c, c, *([c]*4), *choose)
            if style == 'wrong':
                return use(y, c, dead, MAIN if lab else (0, 1), choose)
            return use(y, c, dead, lab, choose)
        for style in ('original', 'label', 'none', 'all', 'wrong', 'opposite'):
            ok = style not in ('none', 'wrong') and (
                style != 'opposite' or mode in (fc.DIRECT, fc.REFLECT))
            t = test(lambda *args: example(*args, style), expect=ok)
            outcomes[style, ok] += 1
            if style == 'label':
                hits.append(t)
    assert normal(pack(hits)) == normal(J)
    return outcomes


def label(tree, word):
    rho = word[-1]
    for n, j in enumerate(rho):
        pos = rho[:n]
        if j+1 != fc.first_choice(word, pos):
            return (fc.sub(tree, pos)[0], j-1)
    return MAIN


def bind(tree, b, g, win, tail):
    """Place a single g. Its argument can use any of the remaining slots."""
    def body(*args):
        def rec(c, path=()):
            if path == win:
                def under(x):
                    z = x
                    for i, k in reversed(tail):
                        z = args[i](*(z if j == k else b for j in range(N[i])))
                    return z
                return g(lam([o], under))
            if not isinstance(c, tuple):
                return b
            return args[c[0]](*(rec(v, path+(i,)) for i, v in enumerate(c[1:], 1)))
        return rec(tree)
    return lam(TYPES, body)


def tails(t, rho):
    remaining = set(range(len(N)))
    for i in rho:
        remaining.remove(t[0])
        t = t[i]
    yield ()
    for s in sorted(remaining):
        for a in range(N[s]):
            yield ((s, a),)


def active_cases():
    for mode, t in product(range(5), trees(N, inside=False)):
        word, _ = fc.trace(mode, t)
        rho = word[-1]
        # Only a ground leaf can be made the source here.
        if isinstance(fc.sub(t, rho), tuple):
            continue
        lab = label(t, word)
        qs = tuple(query(t, rho, s) for s in BRANCH)
        for tail in tails(t, rho):
            def row(b, g, p, apply_op=False):
                y = fc.actual(mode, b)
                c = bind(t, b, g, rho, tail)
                if apply_op:
                    return use(y, c, fc.term(t, b, b), lab, qs)
                return y(c)
            original = read(row, 0)
            hit = normal(original) == GOAL
            check_row(original, hit)
            if hit:
                test(lambda *a: row(*a, True))
            yield hit, lab, tail, t, rho, qs


def active_checks():
    totals = Counter()
    checked = set()
    for hit, lab, tail, t, rho, qs in active_cases():
        totals['original'] += 1
        if not hit:
            continue
        totals['wins'] += 1
        totals['main' if lab is MAIN else 'side'] += 1
        if tail:
            totals['nonempty under g'] += 1
        for w in fc.nodes(t):
            subtree = fc.sub(t, w)
            if not isinstance(subtree, tuple) or subtree[0] not in BRANCH:
                continue
            s = subtree[0]
            if (t, rho, w) in checked:
                continue
            checked.add((t, rho, w))
            on = w == rho[:len(w)]
            expected = rho[len(w)] if on else 0
            prefix = fc.point(t, w)

            def ask(b, out, l, r):
                ps = [const(2, b), None, LEFT, RIGHT]
                us = [K(b), None, I]
                return qs[s](ps[prefix[0]], ps[prefix[1]], us[prefix[2]], out, l, r)
            assert normal(lam([o]*4, ask))[1] == (1+expected, ())
            totals['on' if on else 'off'] += 1
    assert totals['side'] and totals['off'] and totals['nonempty under g']
    return totals


def insides():
    totals = Counter()
    for mode, t in product(range(5), trees(N)):
        word, end = fc.trace(mode, t)
        if end != H:
            continue
        totals['positive trees'] += 1
        multi = any(len({v[-1] for v in word if v and v[:-1] == w}) > 1
                    for w in word)
        # Cycle through all three possible selections. Try a query
        # returning p too. Only the local implication is checked here.
        for k in range(4):
            def trial(b, g, p):
                m = fc.term(t, b, p)
                q = fixed(k) if k < 3 else lam([*TYPES, o, o, o], lambda *a: p)
                return use(fc.actual(mode, b), m, m, MAIN, (q, q))
            test(trial, 1)
            totals['comparisons'] += 1
            if multi:
                totals['opposite visits'] += 1
    # Cases with p in the supplied head, as can occur in an auxiliary.
    for i, j in product(BRANCH, repeat=2):
        def trial(b, g, p):
            m = lam(TYPES, lambda f, r, t: f(r(t(b), t(b)), r(t(b), t(b))))
            y = lam([C], lambda c: c(proj(2, i), proj(2, j), K(p)))
            return use(y, m, m, MAIN, (fixed(0), fixed(1)))
        test(trial, 1)
        totals['from head'] += 1
    return totals


if __name__ == '__main__':
    print('same queries on four inputs and a product at J', dict(local_examples()))
    print('active', dict(active_checks()))
    print('inside', dict(insides()))
