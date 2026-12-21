"""Positive certificates for (D9). Python 3.9+, standard library, no -O.

Test all required pairs by typed normalization and filling, using actual
syntax positions to check extension. Instrumentation only proposes small
trees. Each such tree is rechecked from scratch by both_young.reductions.
"""
from collections import defaultdict
from functools import lru_cache
from both_young import reductions, closed, HIT
from both_dd import ROWS, turns
from bounded_returns import o, G, lam, normal
from uniform import prefix


class Watch:
    """Mark the tree positions visited by a trial reduction."""
    __slots__ = ('path', 'term', 'ty', 'args', 'used')

    def __init__(self, path, term, used):
        self.path, self.term = path, term
        self.ty, self.args = term.ty, term.args
        self.used = used

    @property
    def head(self):
        self.used.add(self.path)
        return self.term.head


@lru_cache(512)
def instrument(t):
    selected = set()

    def start(blocks, leaf):
        def emit(u, path):
            if u is None:
                return leaf
            a, l, r = u
            slot = blocks[a // 2][a % 2]
            term = slot(emit(l, 2*path), emit(r, 2*path+1))
            return Watch(path, term, selected)
        return emit(t, 1)

    return prefix(2, 7, start), selected


def sample(t, row):
    # Propose a subtree. The certificate is checked without tracing below.
    expr, selected = instrument(t)
    selected.clear()
    assert normal(lam([o, G], lambda z, g: expr(closed(row)(z, g), z))) == HIT, (t, row)

    def keep(u, path):
        if u is not None and path in selected:
            a, l, r = u
            return a, keep(l, 2*path), keep(r, 2*path+1)
    return keep(t, 1)


def addresses(t, at=1):
    if t is not None:
        yield at, t[0]
        yield from addresses(t[1], at*2)
        yield from addresses(t[2], at*2+1)


def cover(todo):
    trees = list(todo)
    length = (len(trees)+7)//8
    def bits():
        return bytearray(length)

    at = defaultdict(bits)
    groups = (defaultdict(bits), defaultdict(bits))
    half = (1 << len(ROWS))-1
    total = 0
    for j, tree in enumerate(trees):
        mask = todo[tree]
        total += bin(mask).count('1')
        tag = 1 << (j % 8)
        groups[0][mask & half][j // 8] |= tag
        groups[1][mask >> len(ROWS)][j // 8] |= tag
        for position in addresses(tree):
            at[position][j // 8] |= tag
    support = {k: int.from_bytes(b, 'little') for k, b in at.items()}
    table = [[(k, int.from_bytes(b, 'little')) for k, b in g.items()] for g in groups]
    kinds = sum(map(len, table))
    del at, groups
    print('trees, side masks, demands', len(trees), kinds, total, flush=True)
    n = 0
    cert = defaultdict(set)
    for j in range(2*len(ROWS)):
        dx, k = divmod(j, len(ROWS))
        row = turns(ROWS[k], dx, 0)
        rem = 0
        for m, trees_with_m in table[dx]:
            if m >> k & 1:
                rem |= trees_with_m
        n += bin(rem).count('1')
        while rem:
            index = rem.bit_length()-1
            t = sample(trees[index], row)
            fits = rem
            for x in addresses(t):
                fits &= support[x]
            assert fits >> index & 1
            cert[t].add(row)
            rem ^= fits
    assert total == n
    terms = sum(reductions(tree, rows) for tree, rows in cert.items())
    print('typed templates and hits', len(cert), terms)
    return len(trees), kinds, total, len(cert), terms


def add(todo, tree, left, right):
    assert left and right and 0 <= left < 1 << len(ROWS) and 0 <= right < 1 << len(ROWS)
    todo[tree] |= left | (right << len(ROWS))
