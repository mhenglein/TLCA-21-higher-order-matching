"""Short questions and delayed switches after (TC2). Python 3.9+.

A separate check of the open compression equation, followed by typed
equations and head traces on the lists in §23.3. The lower bound for
arbitrary solutions is mathematical. No enumeration of arbitrary answers.
"""
from functools import lru_cache
import sys

from both_codes import (L, R, U, addresses, capacity, codes, const, node,
                        recover, source_at, supply, unused)
from both_three_codes import (FIVE, P, b, cases, cost, equation_check, g,
                              iterative, lam, normal, o, order, plan, replace,
                              row, validate)
from bounded_returns import Term, arrow


def span(m, d):
    k = 2**(m-2)
    return (k**d-1)//(k-1)


def depth(m, n):
    d = 0
    while span(m, d) < n:
        d += 1
    return d


@lru_cache(None)
def book(m):
    return codes(m)


def encoder(m, names):
    """Ask in level order, dropping the determined bottom labels."""
    assert 0 < len(names) <= capacity(m)
    blank, order_ = addresses(m)
    todo = [p for p in order_ if len(p) <= m-2]
    choices = book(m)[:len(names)]
    assert len({tuple(c[p] for p in todo) for c in choices}) == len(choices)

    def body(c):
        def step(i, spec, group):
            if not group:
                return b
            p = todo[i] if i < len(todo) else blank
            path = {spec[p[:j]]: (L, R)[v] for j, v in enumerate(p)}

            def ask(rest):
                fields = {**path, **rest}
                return c(*[fields[j] for j in range(m)])
            if p == blank:
                h, = group
                x, y = unused(m, p, spec)
                return names[h](lam([P, P], lambda u, v: ask({x: u, y: v})))
            next_ = {}
            for v in unused(m, p, spec):
                sub = [h for h in group if choices[h][p] == v]
                next_[v] = const(step(i+1, {**spec, p: v}, sub))
            return ask(next_)
        return step(0, {}, list(range(len(names))))
    return lam([arrow(*([P]*m), o)], body)


def series(m, y, spare, steps, end):
    """A step is a name together with a function of its pair and the rest."""
    if not steps:
        return end
    d = depth(m, len(steps))
    cap = span(m, d-1)
    k = 2**(m-2)
    pos = min((k-1)*cap, len(steps)-1)
    a, act = steps[pos]
    code = book(m)[a]

    def callback(*fields):
        def at(p, j):
            if len(p) < m-2:
                return fields[code[p]](at(p+(0,), 2*j), at(p+(1,), 2*j+1))
            if j < k-1:
                sub = steps[j*cap:min(pos, (j+1)*cap)]
                reply = fields[code[p]](spare, spare)
                return series(m, y, spare, sub, reply)
            pair = tuple(fields[h] for h in unused(m, p, code))
            return act(pair, series(m, y, spare, steps[pos+1:], end))
        return at((), 0)
    return y(lam([P]*m, callback))


def close(params, term):
    for v in reversed(params):
        term = Term(arrow(v.ty, term.ty), 'lam', v, term)
    return term


def ty(m):
    return arrow(arrow(*([P]*m), o), o)


def check_series(m, s, n):
    # Every step uses both fields and a fresh rigid endpoint.
    ops = [Term(U, 'var') for _ in range(s)]
    tags = [Term(o, 'var') for _ in range(n)]
    end = Term(o, 'var')

    def make(j):
        return lambda p, t: p[j % 2](p[1-j % 2](tags[j], b), t)
    steps = [(j//2 % s, make(j)) for j in range(n)]
    y = Term(ty(m), 'var')
    lhs = series(m, y, b, steps, end)
    assert cost(close([y, b, end]+tags, lhs)) == depth(m, n)
    enc = encoder(m, ops)
    validate(enc, set(ops) | {b})
    validate(lhs, set(tags) | {b, y, end})
    actual = replace(lhs, {y: enc})
    rhs = end
    for a, act in reversed(steps):
        rhs = ops[a](lam([P, P], lambda u, v: act((u, v), rhs)))
    params = ops+[b, end]+tags
    assert normal(close(params, actual)) == normal(close(params, rhs))


def jobs(s):
    # Every name has switch X. All but the last have Y as well.
    return list(range(2*s-1))


def src(t, v):
    return t[v//2, 1+(v % 2), ()]


def controls(s, t, tasks):
    end = s-1
    ordinary = (('r-', 'r-'),)*s
    yield ('stop',), ordinary[:-1]+(('r-', '!r'),), t[end, 2, ()]
    for v in tasks:
        a, j = divmod(v, 2)
        sw = list(ordinary)
        sw[a] = FIVE[8 if j else 4]
        yield ('switch', v), tuple(sw), src(t, v)
        if a < end:
            keep = [('+rr', '+rr')]*end+[('+rr', '+ll')]
            keep[a] = ('+rr', '!r') if j else ('!r', '+rr')
            yield ('delay', v), tuple(keep), src(t, v)


def graft(s, tree, t, tail):
    """Just change the rightmost leaf and the last empty exit 2."""
    chain = None
    for v in reversed(range(2*s-2)):
        chain = node(src(t, v), 1-v % 2, None, chain)

    def visit(tr):
        (h, slot), left, right = tr
        if h == t[s-1, 2, ()]:
            assert slot == 1 and right is None
            assert left == node(t[s-1, 1, ()], 1, None, node(h, 0))
            left = node(t[s-1, 1, ()], 1, None, node(h, 0, chain))
            return (h, slot), left, tail
        return (h, slot), left, visit(right)
    return visit(tree)


def separate(s, tasks):
    labels, tree, t = plan(s)
    tail = node(t[s-1, 2, ()], 0)
    for h, v in reversed(list(enumerate(tasks, len(labels)))):
        tail = node(h, v % 2, node(src(t, v), 1-v % 2), tail)
    return labels+[v//2 for v in tasks], graft(s, tree, t, tail), t


def check_rows(s, full):
    tasks = jobs(s)
    names, tree, t = separate(s, tasks)
    stop = t[s-1, 2, ()]
    if full:
        for key, specs, source, _ in cases(s, t):
            assert source_at(tree, names, specs)[0] == source, (s, key)
    def early(tr, v):
        f, left, right = tr
        if f == (t[s-1, 1, ()], 0):
            return node(stop+1+v, v % 2, None, tr)
        return f, left, early(right, v)
    for key, specs, source in controls(s, t, tasks):
        assert source_at(tree, names, specs)[0] == source, (s, key)
        if key[0] == 'switch':
            rest = [v for v in tasks if v != key[1]]
            small, tr, _ = separate(s, rest)
            assert source_at(tr, small, specs)[0] is None
        if key[0] == 'delay':
            # Ask that same field once more just before the last group.
            assert source_at(early(tree, key[1]), names, specs)[0] is None
        if key[0] == 'stop':
            for h in range(stop+1, len(names)):
                assert source_at(tree, names, specs, (stop, h))[0] is None
    print('s, initial calls, tail letters, packed depth', s, stop+1,
          len(tasks), stop+1+depth(3, len(tasks)))


def solution(m, s, tasks):
    names, tree, t = plan(s)
    mark = object()
    with_tail = graft(s, tree, t, mark)

    def term(y, spare):
        def step(fs):
            if len(fs) < len(names):
                code = book(m)[names[len(fs)]]
                return y(lam([P]*m, lambda *ff:
                             recover(m, ff, code, lambda pair: step(fs+(pair,)), spare)))

            def request(v):
                old = fs[src(t, v)][1-v % 2](spare, spare)
                return v//2, lambda pair, tail: pair[v % 2](old, tail)
            end = fs[t[s-1, 2, ()]][0](spare, spare)

            def write(v):
                if v is mark:
                    return series(m, y, spare, list(map(request, tasks)), end)
                if v is None:
                    return spare
                (i, j), l, r = v
                return fs[i][j](write(l), write(r))
            return write(with_tail)
        return step(())
    return lam([ty(m), o], term)


def typed(m, s):
    tasks = jobs(s)
    _, _, t = plan(s)
    ans = solution(m, s, tasks)
    expected = 4**s - 1 + depth(m, len(tasks))
    assert order(ans.ty) == 5 and cost(ans) == expected
    validate(ans, set())
    us = []

    def check(key, specs):
        u = encoder(m, [supply(a) for a in specs])
        validate(u, {b, g})
        assert order(u.ty) == 4
        us.append(u)
        assert iterative(row(ans(u, b), 0), limit=1_000_000), key
    for key, specs, _ in controls(s, t, tasks):
        check(key, specs)
    for key, specs, _, _ in cases(s, t):
        check(key, specs)
    print('packed m, s, rows, cost', m, s, len(us), expected)
    equation_check(us, ans, solution(m, s, tasks[1:]), expected, product_limit=36_000_000)


def open_tree(m, term, y):
    """Hoist along a branch to obtain a tree on physical fields."""
    def parse(t, slots, level):
        if t is b:
            return None
        a, b1 = t.args
        if a is y:
            children = slots.copy()
            for j in range(m):
                v, b1 = b1.args
                children[v] = level, j
            return parse(b1, children, level+1)
        f, b0 = a.args
        return slots[f], parse(b0, slots, level), parse(b1, slots, level)
    return parse(term, {}, 0)


@lru_cache(None)
def tables(m):
    blank, order_ = addresses(m)
    todo = [p for p in order_ if len(p) <= m-2]
    inv = {tuple(c[p] for p in todo): a for a, c in enumerate(book(m))}
    return todo, inv, blank


def scan(m, d, tree):
    """Open with free names and take the right child at each output node.

    Check every key in the proof of (SC3), using zero-based positions.
    Count a first field once in each new creation of a pair.
    """
    todo, inv, blank = tables(m)
    t = tree
    codes_at = [()]*d
    starts = [True]*d
    keys = {}
    letters = []
    bins = [blank]*d
    resets = 0
    while t is not None:
        (h, slot), left, right = t
        code = codes_at[h]
        n = len(code)
        if n == len(todo):
            a = inv[code]
            pair = unused(m, blank, book(m)[a])
            if starts[h] and slot in pair:
                starts[h] = False
                key = h, tuple(bins[:h])
                v = 2*a+pair.index(slot)
                assert keys.setdefault(key, v) == v
                letters.append(v)
            t = right
        else:
            p = todo[n]
            labels = dict(zip(todo, code))
            fixed = {labels[p[:i]]: v for i, v in enumerate(p)}
            if slot in fixed:
                t = (left, right)[fixed[slot]]
            else:
                resets += 1
                codes_at[h:] = [code+(slot,)]+[()]*(d-h-1)
                starts[h:] = [True]*(d-h)
                addr = todo[n+1] if n+1 < len(todo) else blank
                bins[h:] = [addr+blank[len(addr):]]+[blank]*(d-h-1)
                assert resets < 100_000
                t = tree
    assert len(set(letters)) <= len(keys) <= span(m, d)
    return letters, len(keys)


def projected(m, d, n):
    def action(v):
        return v//2, lambda pair, t: pair[v % 2](b, t)
    y = Term(ty(m), 'var')
    tr = open_tree(m, series(m, y, b, list(map(action, range(n))), b), y)
    letters, count = scan(m, d, tr)
    assert letters == list(range(n)) and count == n
    assert by_head(m, d, tr) == letters
    print('addresses m, d, used, capacity', m, d, n, span(m, d))


@lru_cache(None)
def symbolic(m):
    names = [Term(U, 'var') for _ in range(capacity(m))]
    return names, encoder(m, names)


def by_normalization(m, d, tr):
    """Independently read the first fields on the open normal form."""
    from prefix_three import witness
    names, y = symbolic(m)
    n = len(names)
    term = witness(m, d, tr)(y, b)
    h, args = normal(close(names+[b], term))[1]
    result = []
    calls = []
    while h != n:
        if h < n:
            calls.append(h)
            (h, args), = args
        else:
            u, field = divmod(h-n-1, 2)
            if calls[u] is not None:
                result.append(2*calls[u]+field)
                calls[u] = None
            h, args = args[1]
    return result


def by_head(m, d, tr):
    """Beta reduction with the names kept free. Skip the left subtrees."""
    from prefix_three import witness
    names, y = symbolic(m)
    name = {a: i for i, a in enumerate(names)}
    t, env = witness(m, d, tr)(y, b), {}
    stack, calls, letters = [], [], []
    for _ in range(2_000_000):
        if t.head == 'app':
            t, u = t.args
            stack.append((u, env))
        elif t.head == 'lam':
            u, t = t.args
            env = {**env, u: stack.pop()}
        elif t is b:
            assert not stack
            return letters
        elif t in name:
            a = name[t]
            (t, env), = stack
            call = len(calls)
            calls.append(a)
            stack = [(Term(P, (call, i)), {}) for i in (1, 0)]
        elif isinstance(t.head, tuple):
            c, i = t.head
            if calls[c] is not None:
                letters.append(2*calls[c]+i)
                calls[c] = None
            (t, env), _left = stack
            stack = []
        else:
            assert t.head == 'var'
            t, env = env[t]
    raise RuntimeError('open branch budget exceeded')


def interleaved():
    # A branch with a completion from block 1 both before and after the
    # very first question on block 0. The repeated letter should collide.
    from random import Random

    def repeat_code(m):
        y = Term(ty(m), 'var')
        def early(*fs):
            def late(*gs):
                last = recover(m, fs, book(m)[1], lambda p: p[1](b, b), b)
                return recover(m, gs, book(m)[0], lambda p: p[0](b, last), b)
            return y(lam([P]*m, late))
        tr = open_tree(m, y(lam([P]*m, early)), y)
        letters, keys = scan(m, 2, tr)
        assert by_normalization(m, 2, tr) == letters
        assert letters == [0]*(len(tables(m)[0])+1)+[3]
        assert keys == span(m, 2)
        print('repeat code m, sequence, keys', m, letters, keys)
    for m in (3, 4):
        repeat_code(m)
    rnd = Random(2317)
    for m, d in ((3, 3), (3, 4), (4, 3)):
        def visit(remaining, size):
            if size == 0 or not remaining:
                return None
            h = rnd.choice(remaining)
            fields = tuple(r for r in remaining if r != h)
            nl = rnd.randint(0, size-1)
            return h, visit(fields, nl), visit(fields, size-nl-1)
        fields = tuple((i, j) for i in range(d) for j in range(m))
        uses = repeat = many = 0
        for _ in range(600):
            tr = visit(fields, 75)
            letters, keys = scan(m, d, tr)
            assert by_head(m, d, tr) == letters
            uses += len(letters)
            repeat += len(letters)-keys
            many = max(many, len(set(letters)))
        print('interleaved m, d, visits, repeated keys, most letters', m, d, uses, repeat, many)
        assert uses and (m != 3 or repeat)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    sys.setrecursionlimit(max(4500, sys.getrecursionlimit()))
    for arity in (3, 4):
        for length in range(28):
            check_series(arity, 6, length)
        check_series(arity, capacity(arity), 2*capacity(arity)-1)
        print('open series through 27 and at', 2*capacity(arity)-1)
        for limit in range(1, depth(arity, 2*capacity(arity))+1):
            projected(arity, limit, min(2*capacity(arity), span(arity, limit)))
    interleaved()
    for size in (1, 2, 3):
        typed(3, size)
    typed(4, 2)
    for size in range(1, 7):
        check_rows(size, True)
