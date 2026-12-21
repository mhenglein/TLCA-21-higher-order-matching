"""Interleaving delayed tests and ordered tags in Section 23.3.

The positive checks use typed terms and the project's existing
normalizer. The layout checks alone do not bound solution size.
Python 3.9+.
"""
from itertools import permutations
from math import factorial

from both_ordered import EARLY, R, SIX, construction, request
from bounded_returns import I, P, Term, arrow, b, g, lam, o, order, p, validate
from left_landmarks import extension, is_prefix
from crossing import iterative
from lists_prepare import row as wrap
from replay import J, ROW, normal
from support import exact
from equation_roundtrip import equation
from prefix_equation import cost, occurrences
from prefix_three import pair, right_orders, source, witness
from uniform import const


def number(m):
    return sum(factorial(m)//factorial(j) for j in range(3, m, 2))


def order_data(m):
    assert m >= 4
    a = range(m)
    v = [w for k in range((m-1) % 2 or 2, m-2, 2) for w in permutations(a, k)]
    assert len(v) == number(m)
    d = tuple(range(1, m-1))   # one-based 2,3,...,m-1
    tags = tuple(w for w in permutations(a, m-2) if w != d)+(d,)
    assert all(not is_prefix(extension(m, w), d) for w in v)
    v.append(d)
    for j, w in enumerate(v):
        assert all(not is_prefix(z, w) for z in v[max(0, j-2):j])
    return v, tags


def ready(m, tag, d, label):
    """Reach only this tag. In an earlier group, reject the first
    new letter beyond d. Any branch leaving both tags skips."""
    x, y = pair(m, tag)
    core = request(2, (), label)

    def body(c):
        skip = c(*([R]*m))

        def visit(w):
            if w == tag:
                return core(lam([P, P], lambda s, t: c(*(
                    s if j == x else t if j == y else R for j in range(m)))))
            if w == d:
                return c(*(R if j in w else const(b) for j in range(m)))
            if not (is_prefix(w, tag) or is_prefix(w, d)):
                return skip
            return c(*(R if j in w else const(visit(w+(j,))) for j in range(m)))
        return visit(())

    u = lam([arrow(*([P]*m), o)], body)
    validate(u, {b, g})
    assert order(u.ty) == 4
    return u


def marker(m, word, previous, stop):
    """One right-only row. The cutoff is m-1, even though all m
    slots are present. At the last row only, skip after previous."""
    def body(c):
        def visit(w):
            if w == word:
                want = extension(m, w)[-1]

                def pin(z):
                    return c(*(R if j in w else const(z if j == want else b)
                               for j in range(m)))
                return g(lam([o], pin))
            if stop == w or stop == 'cut' and len(w) == m-1:
                return b
            if previous and w == previous:
                p = extension(m, w)
                rest = c(*([R]*m)) if stop is None else b
                return c(*(R if j in p else const(rest) for j in range(m)))
            return c(*(R if j in w else const(visit(w+(j,))) for j in range(m)))
        return visit(())
    return lam([arrow(*([P]*m), o)], body)


def before(m, hit, miss):
    def body(c):
        def visit(w):
            if w == hit:
                return g(I)
            if w == miss:
                return b
            if not (is_prefix(w, hit) or is_prefix(w, miss)):
                return c(*([R]*m))
            return c(*(R if j in w else const(visit(w+(j,))) for j in range(m)))
        return visit(())
    return lam([arrow(*([P]*m), o)], body)


def inputs(m, v, tags):
    n = len(v)-1
    ys = []
    for i, w in enumerate(v):
        stop = None if i == n else 'cut' if i+1 == n else v[i+2]
        ys.append(marker(m, w, v[i-1] if i else (), stop))
    for i, w in enumerate(v):
        clash = v[1] if i == 0 else extension(m, v[i-1])
        assert not is_prefix(w, clash) and not is_prefix(clash, w)
        ys.append(before(m, w, clash))
    for tag in tags:
        for name in SIX if tag == tags[-1] else EARLY:
            ys.append(ready(m, tag, tags[-1], name))
    return ys


def plant(m, v, tags):
    n = len(v)-1
    last = 4*(len(tags)-1)
    first = v[-1]

    def remap(t):
        if t is None:
            return None
        (r, a), l, h = t
        if r == last and a in first:
            assert l is None
            return remap(h)
        new = n if r == last else n+r+int(r < last)
        return (new, a), remap(l), remap(h)

    t = remap(construction(m, tags))
    prefix = []
    for i, w in enumerate(v):
        prefix.extend((i, a) for a in w)
        if i:
            prefix.append((i-1, extension(m, v[i-1])[-1]))
    for k in reversed(prefix):
        t = k, None, t
    return n+last+6, t


def layout(m):
    v, tags = order_data(m)
    d, tree = plant(m, v, tags)
    n = len(v)-1
    assert d == 2*factorial(m)+2+number(m)
    words = [()]*d
    earliest = {}
    pos = []
    p = tree
    while p is not None:
        (r, a), _, p = p
        assert a not in words[r]
        words[r] += (a,)
        earliest.setdefault(words[r], (len(pos), r))
        if len(words[r]) == m-1:
            pos.append((words[r], r))
        else:
            pos.append(None)
    starts = [earliest[w][0] for w in v]
    finishes = [earliest[extension(m, w)][0] for w in v]
    for j, w in enumerate(v):
        assert earliest[w][1] == earliest[extension(m, w)][1] == j
        if j:
            assert starts[j-1] < starts[j] < finishes[j-1] < finishes[j]
            if j > 1:
                assert finishes[j-2] < starts[j]
    earlier = [q for q, rec in enumerate(pos) if rec and rec[1] != n]
    assert len(earlier) == 2*factorial(m)-4
    assert all(finishes[-2] < q < finishes[-1] and pos[q][1] > n for q in earlier)
    assert words == right_orders(tree, d)
    assert all(words[j] == extension(m, v[j]) for j in range(n))
    for i, tag in enumerate(tags[:-1]):
        x, y = pair(m, tag)
        assert [pos[q][0] for q in earlier[4*i:4*i+4]] == [
            tag+(a,) for a in (x, x, y, y)]
    print('layout', m, 'extra', n, 'calls', d)
    return d, tree, v, tags


def equation_check(ys, solution, wrong, d, *, extra_controls=(), product_limit=12_000_000):
    """Head reduction for the two successive rigid names in J.
    One budget covers the whole product. Exhaustion aborts the test.
    """
    x = Term(solution.ty, 'var')
    left = equation(x, [(0, (u, b)) for u in ys])
    validate(left, {x})
    assert left.ty == J.ty and order(J.ty) == 4 and order(x.ty) == 5
    assert occurrences(left, x) == len(ys)
    assert cost(solution) == d

    def used_variables(t, used):
        # Exclude binder declarations. Collecting all references is safe
        # even when different subterms reuse the same binder object.
        if t.head == 'var':
            used.add(t)
        elif t.head == 'lam':
            used_variables(t.args[1], used)
        else:
            for a in t.args:
                used_variables(a, used)

    left_names = set()
    used_variables(left, left_names)

    def test(t, limit=product_limit):
        validate(t, {b})
        assert t.ty == x.ty
        # Unbound b in the open control is a third rigid name.
        used = left_names.copy()
        used_variables(t, used)
        # A linked environment shares its tail. Drop an argument only
        # if its binder has no reference anywhere in either input.
        term, env = left, (x, (t, None), None)
        stack = [(g, None)]
        body = False
        for steps in range(1, limit+1):
            if term is g:
                if body or len(stack) != 1:
                    return False, steps
                body = True
                term, env = stack.pop()
                stack.append((p, None))
            elif term is p:
                return body and not stack, steps
            elif term is b:
                return False, steps
            elif term.head == 'app':
                term, a = term.args
                stack.append((a, env))
            elif term.head == 'lam':
                z, term = term.args
                arg = stack.pop()
                if z in used:
                    env = (z, arg, env)
            else:
                assert term.head == 'var'
                while env is not None and env[0] is not term:
                    env = env[2]
                assert env is not None
                term, env = env[1]
        raise RuntimeError('product check budget exceeded')

    opened = lam([ys[0].ty, o], lambda y, _z: solution(y, b))
    bad = lam([ys[0].ty, o], lambda _y, _z: b)
    results = [test(t) for t in (solution, opened, wrong, bad)]
    assert [a for a, _ in results] == [True, True, False, False]
    print('one equation, closed, open, reversed and spare', results)
    for t in extra_controls:
        result = test(t, max(20_000_000, product_limit))
        assert not result[0]
        print('additional negative control', result)


def typed():
    m = 4
    d, tree, v, tags = layout(m)
    n = len(v)-1
    ys = inputs(m, v, tags)
    assert len(ys) == 5*factorial(m)//2+2+2*(n+1)
    target = list(range(n+1))*2
    for i in range(len(tags)-1):
        target.extend(n+1+4*i+j for j in (0, 0, 2, 2, 0))
    target.extend(n if j == 0 else d-6+j for j in (0, 0, 2, 2, 3, 3, 5))
    assert len(ys) == len(target)
    term = witness(m, d, tree)
    for k, row in enumerate(ys):
        validate(row, {b, g})
        assert order(row.ty) == 4
        value = wrap(term(row, b), 0)
        assert normal(value) == normal(ROW), k
        assert exact(value) and iterative(value, limit=2_000_000), k
        assert source(m, d, tree, row) == target[k], k
    print('typed terms and sources', len(ys))
    wrong = witness(m, d, swap(tree, n-1, n))
    assert not exact(wrap(wrong(ys[n-1], b), 0))
    equation_check(ys, term, wrong, d)


def swap(tree, i, j):
    if tree is None:
        return None
    (r, a), l, h = tree
    q = j if r == i else i if r == j else r
    return (q, a), swap(l, i, j), swap(h, i, j)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for m, expected in ((4, 54), (5, 262), (6, 1568), (7, 10964)):
        v, tags = order_data(m)
        assert 2*factorial(m)+2+len(v)-1 == expected
        assert len(tags)*2 == factorial(m)
        print('start and tag counts', m, len(v), len(tags))
    typed()
