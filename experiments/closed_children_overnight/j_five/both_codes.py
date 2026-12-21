"""Two-exit lists and off-path codes in (BC1)–(BC7), §23.3. Python 3.9+.

The proof of minimality for arbitrary answers is in the text. Check the
explicit rows, allocation order, packed terms and combined equations.
Letters 2*a, 2*a+1 mean Y,X at name a. Name 0 controls the exits.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
import sys

from both_chains import request
from both_departures import FIVE, node, seen, swap
from both_landmarks import equation_check
from bounded_returns import G, P, Term, arrow, b, g, lam, normal, o, order, validate
from crossing import iterative
from lists_prepare import replace, row
from prefix_equation import cost
from prefix_three import D, L, R, emit
from uniform import const


U = arrow(arrow(P, P, o), o)
F = (('l-', 'l-'), ('l-', 'r-'))
B = (('+ll', '!l'), ('!l', '*r-'))
BB = (('!l', '*l-'), ('+ll', '!r'))
M = (('+ll', 'l!'), ('l!', 'r-'))
C = (('+ll', 'l+lr'), ('l+lr', '*r-'))


def capacity(m):
    return prod((m-j)**(2**j) for j in range(m))//2


def addresses(m):
    blank = (1,)*(m-2)
    return blank, tuple(p for h in range(m) for p in product(range(2), repeat=h)
                        if p[:m-2] != blank)


def unused(m, address, labels):
    return tuple(sorted(set(range(m))-set(labels[address[:j]] for j in range(len(address)))))


def codes(m):
    _, order_ = addresses(m)

    def visit(i, labels):
        if i == len(order_):
            yield labels
        else:
            p = order_[i]
            for j in unused(m, p, labels):
                yield from visit(i+1, {**labels, p: j})
    return list(visit(0, {}))


def packing(m, names):
    """Build the open expression (BC3). The available codes come first."""
    assert 0 < len(names) <= capacity(m)
    blank, order_ = addresses(m)
    book = codes(m)[:len(names)]

    def body(c):
        def step(i, labels, choices):
            if not choices:
                return b
            addr = blank if i == len(order_) else order_[i]
            out = {labels[addr[:k]]: (L, R)[d] for k, d in enumerate(addr)}

            def call(more):
                return c(*[(out if h in out else more)[h] for h in range(m)])
            if addr == blank:
                a, = choices
                x, y = unused(m, addr, labels)
                return names[a](lam([P, P], lambda u, v: call({x: u, y: v})))
            return call({j: const(step(i+1, {**labels, addr: j},
                                       [a for a in choices if book[a][addr] == j]))
                         for j in unused(m, addr, labels)})
        return step(0, {}, list(range(len(names))))
    return lam([arrow(*([P]*m), o)], body)


def recover(m, fields, labels, rest, spare):
    blank = (1,)*(m-2)

    def body(addr):
        if addr == blank:
            return rest(tuple(fields[j] for j in unused(m, addr, labels)))
        if len(addr) == m:
            return spare
        return fields[labels[addr]](body(addr+(0,)), body(addr+(1,)))
    return body(())


def check_codes(m):
    book = codes(m)
    n = len(book)
    assert len({tuple(d.items()) for d in book}) == n == capacity(m)
    # Check every code with all the names and the continuation still free.
    names = [Term(U, 'var') for _ in book]
    z = Term(o, 'var')
    h = Term(U[0], 'var')
    # Abstract the names after substitution to compare open normal forms.
    supply = replace(packing(m, names), {b: z})
    validate(supply, set(names) | {z})

    def abstract(t):
        for v in reversed(names+[h, z]):
            t = Term(arrow(v.ty, t.ty), 'lam', v, t)
        return normal(t)
    for a, code in enumerate(book):
        c = lam([P]*m, lambda *fs: recover(m, fs, code, lambda xy: h(*xy), z))
        assert abstract(supply(c)) == abstract(names[a](h))
    print('open conversions, m and count', m, n)


def words(s):
    def go(t, lo):
        for u in range(lo, 2*s):
            yield from go(t+(u,), u+1)
        yield t
    return tuple(go((), 2))


def plan(s):
    w = words(s)
    t = {(r, v): k+r*len(w) for k, v in enumerate(w) for r in range(2)}
    q, i = (t[r, ()] for r in range(2))
    names = [(v[-1]//2 if v else 0) for v in w]*2
    assert len(names) == len(t) == 2**(2*s-1)
    assert (q, i) == (len(w)-1, len(names)-1)
    for (r, v), k in t.items():
        assert (k > q) == bool(r)
        if v:
            assert k < t[r, v[:-1]]
            for p in range(2, v[-1]):
                if p not in v:
                    assert t[r, seen(v, p)] < k

    def side(r, v=(), u=2):
        if u < 2*s:
            left = v+(u,)
            return node(t[r, left], (u ^ 1) & 1,
                        side(r, left, u+1), side(r, v, u+1))
        z = v[-1] if v else 1
        early = late = None
        for p in range(2, 2*s):
            if p in v:
                continue
            k = t[r, seen(v, p)]
            old = early if p < z else late
            a = node(k, p & 1, old) if (p ^ 1) in v else node(k, p & 1, None, old)
            if p < z:
                early = a
            else:
                late = a
        if not v:
            return node(i, 1, node(q, 0), late) if r else node(i, 1, node(q, 0, None, late))
        other = node(i, 1, node(q, 0), early) if r else node(i, 1, node(q, 0, early))
        args = (other, late) if (z ^ 1) in v else (late, other)
        return node(t[r, v], z & 1, *args)

    tree = node(i, 0, node(q, 1, side(0), side(1)))
    used = set()

    def check(v, path):
        if v is None:
            return
        f, left, right = v
        assert f not in path
        used.add(f[0])
        for child in (left, right):
            check(child, path | {f})
    check(tree, set())
    assert used == set(range(len(names)))
    return names, tree, t


def cases(s, t):
    syms = range(2, 2*s)
    q, i = (t[r, ()] for r in range(2))
    for j in range(4):
        yield ('control', j+1), (FIVE[j],)+('DD' if j % 2 == 0 else 'RR',)*(s-1), (i, i, q, q)[j]

    for r in range(2):
        root = (q, i)[r]
        for v in words(s):
            def direction(x, path=v):
                return 'l' if x in path else 'r'

            def build(control, changes, path=v):
                out = [control]
                for a in range(1, s):
                    x, y = 2*a+1, 2*a
                    if x in changes or y in changes:
                        out.append((changes[x], changes[y]))
                    else:
                        out.append((direction(x, path)+direction(y, path)).upper())
                return tuple(out)
            ds = {p: direction(p)+'-' for p in syms}
            if not v:
                if r == 0:
                    yield ('empty', r), build(B[r], {}), root
                yield ('late', r, ()), build(M[r], ds), root
                continue
            j = t[r, v]
            z, parent = v[-1], v[:-1]
            trial = {p: ds[p] if p < z else '!' if p == z else '-' for p in syms}
            yield ('witness', r, v), build(F[r], trial), j
            yield ('root', r, v), build(B[r], {}), root
            yield ('second', r, v), build(BB[r], {}), (i, q)[r]
            yield ('late', r, v), build(F[r], {**ds, z: 'l!'}), j
            other = z ^ 1
            yield ('self', r, v), build(F[r], {z: '!l', other: '*'+ds[other]}), j

            moves = {z: '!r', other: '+rr'}
            if parent:
                w = parent[-1]
                moves[w] = 'l+l'+('r' if (w ^ 1) in parent else 'l')
                if (w ^ 1) != z:
                    moves[w ^ 1] = direction(w ^ 1, parent)+'-'
            yield ('parent', r, v), build(F[r] if parent else C[r], moves, parent), j

            def install(p):
                return {u: '+'+direction(u)+direction(u ^ 1) for u in (p, p ^ 1)}
            if r:
                yield ('from-q', r, v), build(('+ll', '!r'), install(z)), q
            for p in range(2, z):
                if p not in v:
                    spec = {**install(z), **install(p), p: '!r'}
                    yield ('order', r, v, p), build(('LL', 'LR')[r], spec), t[r, seen(v, p)]


@lru_cache(None)
def supply(spec):
    if isinstance(spec, str):
        ops = [{'L': L, 'R': R, 'D': D}[x] for x in spec]
        return lam([U[0]], lambda c: c(*ops))
    return request(*spec)


def answer(m, names, tree):
    book = codes(m)

    def term(y, spare):
        def step(fs):
            if len(fs) == len(names):
                return emit(tree, fs, spare)
            return y(lam([P]*m, lambda *fields:
                         recover(m, fields, book[names[len(fs)]],
                                 lambda pair: step(fs+(pair,)), spare)))
        return step(())
    return lam([arrow(arrow(*([P]*m), o), o), o], term)


def explicit(s):
    m = 3
    names, tree, t = plan(s)
    ans = answer(m, names, tree)
    validate(ans, set())
    d = len(names)
    assert cost(ans) == d and order(ans.ty) == 5
    i, q = t[1, ()], t[0, ()]
    wrong = answer(m, names, swap(tree, q, i))
    us = []
    for key, specs, _ in cases(s, t):
        u = packing(m, [supply(a) for a in specs])
        validate(u, {b, g})
        assert order(u.ty) == 4
        us.append(u)
        assert iterative(row(ans(u, b), 0), limit=1_000_000), key
    print('actual terms, m, codes, cost, rows', m, s, d, len(us))
    equation_check(us, ans, wrong, d, product_limit=20_000_000)


def source_at(tree, names, specs, exchange=(), limit=1_000_000):
    """Head evaluation on the separate pairs after (BC4).

    Allocate a block on first use. Its callback captures exactly the
    earlier explicit pairs. All others still have the initial supply.
    Tree arguments retain their environment, also on a saved return.
    """
    branch, callback, pin = object(), object(), object()
    rank = dict(zip(exchange, reversed(exchange)))
    ops = tuple(map(supply, specs))
    term, env = branch, (tree, {})
    stack = []
    observed = None
    for steps in range(1, limit+1):
        if term is branch:
            assert not stack
            v, records = env
            if v is None:
                return None, steps
            (i, j), left, right = v
            if i not in records:
                older = {k: a for k, a in records.items()
                         if rank.get(k, k) < rank.get(i, i)}
                op = ops[names[i]]
                assert op.head == 'lam'
                c, app = op.args
                call, a1 = app.args
                head, a0 = call.args
                assert app.head == call.head == 'app' and head is c
                local = {g: (g, i), c: (callback, (i, older))}
                # The initial pair is already present. Reading it does
                # not restart the callback or discard younger records.
                pair = (a0, local), (a1, local)
            else:
                pair = records[i]
            stack.extend([(branch, (right, records)), (branch, (left, records))])
            term, env = pair[j]
        elif term is callback:
            assert len(stack) == 2
            i, older = env
            entries = stack.pop(), stack.pop()
            term, env = branch, (tree, {**older, i: entries})
        elif term is pin:
            assert not stack and observed is not None
            return observed, steps
        elif term is g and isinstance(env, int):
            if observed is not None:
                return None, steps
            assert len(stack) == 1
            observed = env
            term, env = stack.pop()
            stack.append((pin, None))
        elif term is b:
            return None, steps
        elif term.head == 'app':
            term, a = term.args
            stack.append((a, env))
        elif term.head == 'lam':
            v, term = term.args
            env = {**env, v: stack.pop()}
        else:
            assert term.head == 'var'
            term, env = env[term]
    raise RuntimeError('source step budget exceeded')


def trace(s):
    names, tree, t = plan(s)
    q = longest = total = negative = 0
    roles = Counter()
    for key, specs, source in cases(s, t):
        actual, steps = source_at(tree, names, specs)
        assert actual == source, (s, key, actual, source)
        if key[0] in ('parent', 'order', 'from-q') or key == ('control', 4):
            if key[0] == 'parent':
                upper = t[key[1], key[2][:-1]]
            elif key[0] == 'control':
                upper = t[1, ()]
            else:
                upper = t[key[1], key[2]]
            assert source < upper
            assert source_at(tree, names, specs, (source, upper))[0] is None
            negative += 1
        roles[key[0]] += 1
        q += 1
        total += steps
        longest = max(longest, steps)
    print('sources, s, calls, rows, steps, longest', s, len(names), q, total, longest)
    print('reversed orders rejected', negative, roles)
    assert q == (7, 48, 236, 1084, 4860, 21500)[s-1]


def restart():
    """Two physical blocks. The younger completes in five different copies."""
    book = codes(3)
    assert len(addresses(3)[1]) == 4

    def trials(names, spare, a, h):
        y = replace(packing(3, names), {b: spare})

        def tree(es, fs):
            return recover(3, fs, book[a], lambda pair:
                           pair[0](recover(3, es, book[h], lambda uv:
                                           uv[0](pair[1](spare, spare),
                                                 uv[1](spare, spare)), spare), spare),
                           spare)
        result = y(lam([P]*3, lambda *es: y(lam([P]*3, lambda *fs: tree(es, fs)))))
        end = names[h](lam([P, P], lambda u, v: names[a](lam([P, P], lambda x, w:
            x(u(w(spare, spare), v(spare, spare)), spare)))))
        for _ in range(4):
            prev = end
            end = names[a](lam([P, P], lambda x, w: x(prev, spare)))

        def close(t):
            for var in [spare]+names:
                t = Term(arrow(var.ty, t.ty), 'lam', var, t)
            return normal(t)
        assert close(result) == close(end)

    for a, h in product(range(6), repeat=2):
        trials([Term(U, 'var') for _ in book], Term(o, 'var'), a, h)
    print('two blocks, six exposed occurrences on one branch, 36 open comparisons')


def direct_sources(s):
    """Compare with ordinary normal forms using one observer per call."""
    names, tree, t = plan(s)

    def test(specs, candidate, labels):
        def fn(z, *gs):
            def step(fs):
                i = len(fs)
                if i == len(labels):
                    return emit(candidate, fs, z)
                u = replace(supply(specs[labels[i]]), {b: z, g: gs[i]})
                return u(lam([P, P], lambda x, y: step(fs+((x, y),))))
            return step(())
        k, kids = normal(lam([o]+[G]*len(labels), fn))[1]
        return k-1 if k > 0 and kids == ((len(labels)+1, ()),) else None

    for key, specs, source in cases(s, t):
        assert test(specs, tree, names) == source, key
        if key[0] in ('parent', 'order', 'from-q') or key == ('control', 4):
            if key[0] == 'parent':
                other = t[key[1], key[2][:-1]]
            elif key[0] == 'control':
                other = t[1, ()]
            else:
                other = t[key[1], key[2]]
            labels = names.copy()
            labels[source], labels[other] = labels[other], labels[source]
            assert test(specs, swap(tree, source, other), labels) is None
    print('direct sources and reversals checked for', s)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    sys.setrecursionlimit(max(4500, sys.getrecursionlimit()))
    for arity in (3, 4):
        check_codes(arity)
    restart()
    for size in (1, 2, 3):
        explicit(size)
        direct_sources(size)
    for size in range(1, 7):
        trace(size)
