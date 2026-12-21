"""The strict tag rule and the combined examples in Section 23.3.

Python 3.9+, without -O. The finite checks use typed terms. The
lower bounds for all lengths and both orders are proved in the text.
"""
from itertools import permutations
from math import factorial

from both_landmarks import before, equation_check, marker, number, order_data, swap
from both_merge import argument
from both_ordered import EARLY, request
from both_seven import ROWS, seven
from both_tag_seven import build, tagged
from bounded_returns import G, P, Term, arrow, b, g, lam, o, order, p, validate
from crossing import iterative
from left_landmarks import extension, is_prefix
from lists_prepare import replace, row as wrap
from prefix_equation import cost
from prefix_three import R, emit, pair, right_orders, source, witness
from replay import ROW, normal
from support import exact
from uniform import const


def supply(m, tag, core, penalties=()):
    """Use core at tag and reject a first new letter after a penalty.
    A different mismatch passes only through length m-1.
    """
    x, y = pair(m, tag)
    assert tag not in penalties and all(len(w) == len(tag) for w in penalties)

    def body(c):
        def visit(w):
            if w == tag:
                return core(lam([P, P], lambda v, u: c(*(
                    v if j == x else u if j == y else R for j in range(m)))))
            stop = len(w) == m-1 or w in penalties
            return c(*(R if j in w else const(b) if stop else const(visit(w+(j,)))
                       for j in range(m)))
        return visit(())

    term = lam([arrow(*([P]*m), o)], body)
    validate(term, {b, g})
    assert order(term.ty) == 4
    return term


def last_part(m, tag, start=0):
    slots = pair(m, tag)

    def relabel(t):
        if t is None:
            return None
        code, l, r = t
        i, side = divmod(code, 2)
        return (start+i, slots[side]), relabel(l), relabel(r)

    t = relabel(seven())
    for i in reversed(range(start, start+7)):
        t = tagged(i, tag, t)
    return t


def t7():
    for m in (2, 3, 4):
        count = 0
        for tag in permutations(range(m), m-2):
            ans = witness(m, 7, last_part(m, tag))
            validate(ans, set())
            assert order(ans.ty) == 5 and cost(ans) == 7
            control = witness(m, 6, build(m, tag))
            failures = []
            for i, row in enumerate(ROWS, 1):
                u = supply(m, tag, argument(row))
                assert normal(wrap(ans(u, b), 0)) == normal(ROW)
                if normal(wrap(control(u, b), 0)) != normal(ROW):
                    failures.append(i)
            assert failures == [6, 9], (m, tag, failures)
            count += 1
        print('strict (B7) slots, tags, hits, control losses', m, count, 15*count, 2*count)


def data(m, delays):
    assert m >= 3
    d = tuple(range(1, m-1))
    e = tuple(range(m-1, 1, -1))
    tags = [w for w in permutations(range(m), m-2) if w not in (d, e)]+[d]
    v = order_data(m)[0] if delays else []
    if v:
        assert v[-1] == d
    for w in v[:-1]:
        assert not is_prefix(extension(m, w), e)
    return v, tags, e


def groups(v, tags):
    """The final earlier group uses the last delayed index, if present."""
    n = max(0, len(v)-1)
    calls = n+4*len(tags)+7
    start = n+int(bool(v))
    for j, tag in enumerate(tags):
        if v and tag == v[-1]:
            yield tag, (n, calls-10, calls-9, calls-8)
        else:
            yield tag, tuple(range(start+4*j, start+4*j+4))


def plant(m, v, tags, e):
    n = max(0, len(v)-1)
    first = n+4*len(tags)
    tail = last_part(m, e, first)
    for tag, (i, j, k, h) in reversed(list(groups(v, tags))):
        x, y = pair(m, tag)
        yi, xk = ((i, y), None, None), ((k, x), None, None)
        for r, a, left in ((h, y, xk), (k, y, xk), (j, x, yi), (i, x, yi)):
            tail = (r, a), left, tail
            if not v or r != n:
                tail = tagged(r, tag, tail)
    for r in reversed(range(len(v))):
        if r:
            tail = (r-1, extension(m, v[r-1])[-1]), None, tail
        tail = tagged(r, v[r], tail)
    return first+7, tail


def inputs(m, v, tags, e):
    rows = []
    expected = []
    for i, w in enumerate(v):
        stop = None if i+1 == len(v) else 'cut' if i+2 == len(v) else v[i+2]
        rows.append(marker(m, w, v[i-1] if i else (), stop))
        clash = v[1] if i == 0 else extension(m, v[i-1])
        rows.append(before(m, w, clash))
        expected.extend([i, i])
    for tag, (i, j, k, h) in groups(v, tags):
        penalties = (e,) if tag == tags[-1] else (tags[-1], e)
        for name in EARLY[:4]:
            rows.append(supply(m, tag, request(2, (), name), penalties))
        expected.extend((i, i, k, k))
    for row in ROWS:
        rows.append(supply(m, e, argument(row)))
    return rows, expected


def pruned(t, m, d, used=frozenset()):
    if t is None:
        return
    (i, a), l, r = t
    assert 0 <= i < d and 0 <= a < m and (i, a) not in used
    for child in (l, r):
        pruned(child, m, d, used | {(i, a)})


def source_call(m, d, t, u):
    """Like prefix_three.source, with explicit head reduction for long runs."""
    names = [Term(G, 'var') for _ in range(d)]

    def go(fs):
        if len(fs) == d:
            return emit(t, fs, b)
        v = replace(u, {g: names[len(fs)]})
        return v(lam([P]*m, lambda *xs: go(fs+(xs,))))

    term, env, stack = go(()), {}, []
    found = None
    indices = {z: i for i, z in enumerate(names)}
    for _ in range(1_000_000):
        if term.head == 'app':
            term, a = term.args
            stack.append((a, env))
        elif term.head == 'lam':
            z, term = term.args
            env = {**env, z: stack.pop()}
        elif term is p:
            assert found is not None and not stack
            return found
        elif term in indices:
            assert found is None and len(stack) == 1
            found = indices[term]
            term, env = stack.pop()
            stack.append((p, {}))
        else:
            term, env = env[term]
    raise RuntimeError('written source budget exceeded')


def combined(m, delays):
    v, tags, e = data(m, delays)
    depth, t = plant(m, v, tags, e)
    n = number(m) if delays else 0
    assert depth == 2*factorial(m)+3+n
    pruned(t, m, depth)
    words = right_orders(t, depth)
    assert words[:n] == [extension(m, w) for w in v[:-1]]
    for tag, indices in groups(v, tags):
        x, y = pair(m, tag)
        assert [words[i] for i in indices] == [tag+(a,) for a in (x, x, y, y)]
    rows, wanted = inputs(m, v, tags, e)
    assert len(rows) == 4*len(tags)+15+2*len(v)
    ans = witness(m, depth, t)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == depth
    actual = []
    for j, row in enumerate(rows):
        validate(row, {b, g})
        assert order(row.ty) == 4
        value = wrap(ans(row, b), 0)
        assert exact(value) and iterative(value, limit=2_000_000), (m, j)
        actual.append(source_call(m, depth, t, row))
        if m == 3:
            assert normal(value) == normal(ROW) and source(m, depth, t, row) == actual[-1]
    wanted.extend(depth-7+j for j in (1, 1, 1, 4, 4, 4, 2, 3, 5, 2, 3, 2, 1, 2, 2))
    assert actual == wanted
    print('combined, slots, extras, typed hits, calls', m, n, len(rows), depth)
    print('sources in last seven', [x-depth+7 for x in actual[-15:]])
    controls = []
    if v:
        delayed = witness(m, depth, swap(t, n-1, n))
        assert not exact(wrap(delayed(rows[2*(n-1)], b), 0))
        controls.append(delayed)
    wrong = witness(m, depth, swap(t, depth-7, depth-6))
    assert any(not exact(wrap(wrong(u, b), 0)) for u in rows[-15:])
    equation_check(rows, ans, wrong, depth, extra_controls=controls)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    t7()
    combined(3, False)
    combined(4, False)
    combined(4, True)
