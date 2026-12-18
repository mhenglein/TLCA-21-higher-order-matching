"""Controls for two_pass.md. Python 3.9+, standard library."""
from collections import Counter
from itertools import product

import choice_words as cw
import first_child as fc
import path_split as ps
from branch_sites import D, H, L
from catalogue import catalogue
from first_exit import path_test
from ray import family, mask, node
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import ALL, N, P, PAIRS, at, read
from support import check_row


DARK = {mask(tree, PAIRS): tree for group in family() for tree in group}
INDEX = {x: at(*x) for x in PAIRS}


def visit(tree, delta):
    while isinstance(tree, tuple):
        s, branches = tree
        i = delta[s] - L
        assert i >= 0
        yield s, i
        tree = branches[i]
    assert tree == D


def fill(tree, k, j):
    """Only child j of the node at path k gets p."""
    s, xs = tree
    if not k:
        return node(s, *(int(i == j) for i in range(len(xs))))
    assert k[0][0] == s
    return node(s, *(fill(v, k[1:], j) if i == k[0][1] else v
                     for i, v in enumerate(xs)))


def trials():
    counts = Counter()
    for before, inside, _ in catalogue():
        def sufficient(d, q):
            return all(result or not (t & INDEX[q]) or (t >> N) & d != d
                       for t, result in before.items())

        def choices(tree, rho):
            """Probe the first visited arm on the dark tree at each address."""
            for i, (s, _) in enumerate(rho):
                chosen = [j for j in range(2-s)
                          if inside[mask(fill(tree, rho[:i], j), PAIRS)]]
                assert len(chosen) == 1
                yield chosen[0]

        counts['tables'] += 1
        for t, ok in before.items():
            if not ok:
                continue
            counts['originals'] += 1
            d = t >> N
            delta, early, _, _ = path_test((t & ALL, d), sufficient, PAIRS, INDEX)
            old = DARK[d]
            rho = tuple(visit(old, delta))
            assert {s for s, _ in rho} == {s for s, j in enumerate(early) if j}
            first = tuple(choices(old, rho))
            for v, hit in before.items():
                e = v >> N
                if not v & INDEX[delta] or e & d != d:
                    continue
                assert hit
                counts['replacements'] += 1
                new = DARK[e]
                route = tuple(visit(new, delta))
                assert route[:len(rho)] == rho
                later = tuple(choices(new, route))
                assert later[:len(rho)] == first
                assert later[len(rho):] == tuple(j for _, j in route[len(rho):])
                if len(route) > len(rho):
                    counts['longer'] += 1
                    counts['extra edges'] += len(route)-len(rho)
                    if any(s == 0 for s, _ in route[len(rho):]):
                        counts['extra binary'] += 1
                    for k in range(len(rho), len(route)):
                        f = mask(fill(new, route[:k], route[k][1]), PAIRS)
                        assert f & INDEX[delta] and d & f == d and inside[f]
                if any(i != j for (_, i), j in zip(rho, first)):
                    counts['old disagreement'] += 1
    assert counts['tables'] == 285 and counts['originals'] == 4180
    assert counts['extra binary'] and counts['old disagreement']
    return counts


def composed():
    # One older block, with f projected to the right on E, left on T.
    # Keep the guard in the whole callback. Move to a single direction
    # only on the outer call, using the ordinary two-call operation.
    ytype = fc.Y
    ctype = fc.C
    idx = lam([P, *fc.TYPES, o, o, o], lambda v, f, r, t, out, l, h: v(l, h))

    def expr(style, label, directions):
        def expression(b, y0, y, main, aux):
            def child(f, r, t):
                if style == 'bare':
                    return y(main)
                if style == 'printed':
                    return ps.OP(y, main, main, *([main]*4), idx(f), ps.fixed(0))
                return ps.use(y, main, aux, label, (idx(f), ps.fixed(0)))

            c = lam(fc.TYPES, child)
            if style in ('bare', 'split'):
                return y0(c)
            if style == 'printed':
                return cw.paired(y0, c, c, b, None)
            # In the comparison the outer auxiliary has no g.
            a = lam(fc.TYPES, lambda f, r, t: ps.use(y, aux, aux, label,
                                                       (idx(f), ps.fixed(0))))
            return cw.paired(y0, c, a, b, directions)
        return lam([o, ytype, ytype, ctype, ctype], expression)

    printed = expr('printed', None, None)
    assert order(printed.ty) == 5
    product_rows = []
    counts = Counter()
    for mode, before, label, dirs in (('exit', fc.REFLECT, (0, 1), cw.RL),
                                      (fc.LATE, fc.DIRECT, None, cw.LR)):
        for style in ('bare', 'split', 'covered', 'opposite', 'printed'):
            directions = (5-dirs[0],)+dirs[1:] if style == 'opposite' else dirs
            op = printed if style == 'printed' else expr(style, label, directions)

            def row(b, g, p):
                y0, y = fc.actual(before, b), cw.supply(mode, b)
                main = cw.supplied(mode, b, g, (I, I, I))
                dark = cw.supplied(mode, b, lam([S], lambda _: b),
                                   (I, I, I))
                return op(b, y0, y, main, main if style == 'printed' else dark)
            check = read(row, 0)
            check_row(check, style != 'opposite')
            counts[style] += 1
            if style == 'printed':
                product_rows.append(check)
    assert normal(pack(product_rows)) == normal(J)
    return counts


def edited():
    # Remove the common R at the exit supply. Pad the unary proxy to
    # binary by using only the first arm. Thus first_child.py's types
    # suffice unchanged, including for the marked tests.
    def partial(b, source, letters):
        y = cw.supply('exit', b)
        m = cw.supplied('exit', b, source, letters)
        dead = cw.supplied('exit', b, lam([S], lambda _: b), letters)

        def change(c):
            def body(f, r, t):
                proxy = lam([o, o], lambda a, unused: f(dead(fc.LEFT, r, t), a))
                return c(proxy, r, t)
            return y(lam(fc.TYPES, body))
        head = lam([fc.C], change)

        def plug(n):
            def body(f, r, t):
                return n(lam([o, o], lambda l, h: f(h, h)), r, t)
            return lam(fc.TYPES, body)
        return y(m), head, plug(m), plug(dead)

    def empty(b, z, u, v, w):
        _, head, _, a = partial(b, lam([S], lambda _: b), (u, v, w))
        main = lam(fc.TYPES, lambda *_: z)
        return cw.paired(head, main, a, b, cw.LL)
    args = [o, o, S, S, S]
    assert normal(lam(args, empty)) == normal(lam(args, lambda b, z, *_: z))
    stats = Counter()
    for level, values in product((0, 1), product((D, H, L), repeat=3)):
        for style in ('bare', 'partial', 'weak', 'actual'):
            def setup(b, g, p):
                ops = K(b), K(p if level else g(I)), I
                source = g if not level else lam([S], lambda _: b)
                prev = tuple(ops[i] for i in values)
                plain, head, m, a = partial(b, source, prev)
                if style == 'bare':
                    return plain
                if style == 'partial':
                    return head(m)
                return cw.paired(head, m, a, b, cw.LL if style == 'weak' else None)
            row = read(setup, level)
            ok = normal(row) == ps.GOAL
            check_row(row, ok)
            if style == 'bare':
                hit = ok
                stats['before' if level == 0 else 'inside'] += hit
            else:
                assert not hit or ok
                stats[style] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    print('extension', dict(trials()))
    print('split under a saved letter', dict(composed()))
    print('partial edit and an open empty probe', dict(edited()))
