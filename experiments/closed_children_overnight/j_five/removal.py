"""Eliminating order-four inputs at J. Pure Python 3.9+, run with -B.

The two decision tests here are for the lower language with a single
c : B2 -> B1 -> o. One uses finite closure, the other prints solutions
with at most two calls on a path. No depth cutoff or Lean build.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from branch_sites import D, H, L, R, at, trees
from origins import typed
from replay import G, I, J, K, S, arrow, lam, normal, o, order
from rows import C, N, PAIRS, P, Y, at as bit, callback, left, read, right, tables
from support import check_row
from tokens import erased

INSIDE, BEFORE = tables()
QUIET = tuple(a for a in PAIRS if H not in a)
FRESH = tuple(a for a in PAIRS if a.count(H) == 1)
DARK = {sum(bit(*a) for a in PAIRS if at(t, a) == H): t
        for t in trees((2, 1), inside=False)}
assert len(DARK) == 7 and set(DARK) == {t >> N for t in BEFORE}


def canonical(axes):
    # Zero absent, one global, higher numbers name live ground variables.
    live = {}
    return tuple(i if i < 2 else live.setdefault(i, 2+len(live)) for i in axes)


@lru_cache(None)
def options(c, state, fresh):
    if state == 0:
        return ((0, 0),)
    # At a local obligation the sole old ground source is the named pin.
    # An argument returning the current target inherits it. A projection
    # creates a demand for that slot's newly bound variable.
    def child(x):
        return state if x == H else 0 if x == D else fresh + x - L
    return tuple((child(f), child(u)) for f, u in PAIRS
                 if c & bit(f, u, int(state != 1)))


def low(tests):
    """Least closure of all reachable states over these fixed c values."""
    q = len(tests)
    start = (1,)*q
    edges = {}
    todo = [start]
    yes = set()
    while todo:
        state = todo.pop()
        if state in edges:
            continue
        edges[state] = set()
        used = set(state) - {0}
        if 1 not in used and len(used) <= 1:
            yes.add(state)
            continue
        for combo in product(*(options(t, x, q+2) for t, x in zip(tests, state))):
            pair = tuple(canonical(part) for part in zip(*combo))
            edges[state].add(pair)
        for edge in edges[state]:
            todo.extend(part for part in edge if part not in edges)
    while True:
        extra = {s for s in edges if s not in yes and
                 any(a in yes and b in yes for a, b in edges[s])}
        if not extra:
            return start in yes
        yes.update(extra)


def union(a, b, path=()):
    """Either unite two dark trees or report a first different head."""
    if a == D or b == D:
        return (b if a == D else a), None
    if a[0] != b[0]:
        return None, (path, a[0], b[0])
    out = [a[0]]
    for i, (t, u) in enumerate(zip(a[1:], b[1:])):
        child, split = union(t, u, path + ((a[0], L+i),))
        if split:
            return None, split
        out.append(child)
    return tuple(out), None


def quiet(c):
    return [v for v in QUIET if c & bit(*v)]


def direct(c, b, v):
    return c((K(K(b)), None, left, right)[v[0]], (K(b), None, I)[v[1]])


def short(tests):
    """Return a shape and a typed common answer, or the obstruction."""
    qs = tuple(quiet(t) for t in tests)
    if not all(qs):
        return 'individual miss', None
    t, u = (DARK[c >> N] for c in tests)
    joint, split = union(t, u)
    if split:
        path, i, j = split
        def dispatch(c, b):
            args = [K(K(b)), K(b)]
            for s, d in path:
                args[s] = (left if d == L else right) if not s else I
            for s, v in zip((i, j), qs):
                a = direct(c, b, v[0])
                args[s] = K(a) if s else K(K(a))
            return c(*args)
        return 'separator', lam([C, o], dispatch)
    for x, y in product(*qs):
        if all(not (i and j) or i == j for i, j in zip(x, y)):
            v = tuple(i or j for i, j in zip(x, y))
            return 'literal', lam([C, o], lambda c, b: direct(c, b, v))
    for i in (0, 1):
        for v in qs[i]:
            node = joint
            while node != D and v[node[0]] != D:
                node = node[v[node[0]]-1]
            if node != D:
                def resume(c, b):
                    a = direct(c, b, qs[1-i][0])
                    f = (K(K(a)), None, left, right)[v[0]]
                    if node[0] == 0:
                        return c(f, I if v[1] == L else K(b))
                    return c((K(K(b)), None, left, right)[v[0]], K(a))
                return 'restart', lam([C, o], resume)
    return 'leaf conflict', None


def pair_check():
    counts = Counter()
    runs = 0
    for tests in product(BEFORE, repeat=2):
        tag, term = short(tests)
        assert low(tests) == (term is not None), tests
        counts[tag] += 1
        if term is not None:
            for t in tests:
                row = read(lambda b, g, p: term(callback(BEFORE[t], b, g, p), b), 0)
                check_row(row, True)
                runs += 1
    assert min(counts.values()) > 0
    return counts, runs


def lower_probe(t, b):
    # Six probe names, one for each partial assignment of f and u.
    # All their arguments are ground. A miss appears at an exhausted tree.
    qs = {}
    for i, j in QUIET:
        def ask(z, w, i=i, j=j):
            f = (K(K(z)), None, left, right)[i]
            return t(f, I if j else K(w))
        qs[i, j] = lam([o, o], ask)

    def restore(f, u):
        def step(i, j):
            x = b if i else f(step(L, j), step(R, j))
            y = b if j else u(step(i, L))
            return qs[i, j](x, y)
        return step(D, D)
    return lam([P, S], restore)


def lower_probe_check():
    counts = Counter()
    for t, a in BEFORE.items():
        dark = INSIDE[t >> N]
        # Replacing the callback by its erased long form gives a dark
        # term. Its two tables need not equal those of the original.
        for w in (0, 1):
            for f, u in PAIRS:
                def use(b, g, p, v):
                    e = p if w else g(I)
                    slot = [K(K(b)), K(K(e)), left, right][f]
                    arg = [K(b), K(e), I][u]
                    term = callback(v, b, g, b)
                    return lower_probe(term, b)(slot, arg)
                row = read(lambda b, g, p: use(b, g, p, dark), w)
                check_row(row, bool((t >> N) & bit(f, u)))
                counts['dark'] += 1
                if not w:
                    other = read(lambda b, g, p: use(b, g, p, a), 0)
                    if typed(other) != bool(t & bit(f, u)):
                        counts['before differences'] += 1
    assert counts['before differences']
    return counts


def supplier(fixed, guard=True):
    # Keep the unary (U) or the binary left projection (F) literally.
    def body(c):
        def q(x):
            end = c(right, I)
            if guard:
                end = c(K(K(end)), I)
            return c(K(K(x)), K(end))
        if fixed == 'U':
            return c(lam([o, o], lambda x, y: q(x)), I)
        assert fixed == 'F'
        return c(left, lam([o], q))
    return lam([C], body)


def probe(name, b, g):
    if name == 'A':
        return lam([P, S], lambda f, u: g(lam([o], lambda z: u(z))))
    if name == 'B':
        return lam([P, S], lambda f, u: g(lam([o], lambda z: f(z, b))))
    assert name == 'C'
    return lam([P, S], lambda f, u: u(f(b, g(I))))


def inputs():
    data = []
    for name in 'ABC':
        t = 0
        for w, (f, u) in product((0, 1), PAIRS):
            def body(b, g, p):
                hit = p if w else g(I)
                a = [K(K(b)), K(K(hit)), left, right][f]
                v = [K(b), K(hit), I][u]
                return probe(name, b, g)(a, v)
            if typed(read(body, w)):
                t |= bit(f, u, w)
        data.append(t)
    assert all(t in BEFORE for t in data)
    a, b, c = data
    assert a >> N == b >> N == 0 and c >> N != 0
    assert quiet(c) == [(R, L)]
    return tuple(data)


def evaluation(head, data, w):
    return {t for t, term in data.items()
            if typed(read(lambda b, g, p: head(callback(term, b, g, p)), w))}


def package(answer):
    def factor(i):
        def body(g):
            b = g(K(g(I)))
            return answer(supplier('UFU'[i]), probe('ABC'[i], b, g))
        return lam([G], body)
    def mul(t, u):
        return lam([G], lambda g: t(lam([S], lambda a: u(lam(
            [S], lambda c: g(lam([o], lambda z: a(c(z)))))))))
    return mul(mul(factor(0), factor(1)), factor(2))


def triple(tests, values):
    a, b, c = tests
    assert not low(tests)
    assert all(low(tuple(t for t in tests if t != x)) for x in tests)
    assert values['U', 1] == values['F', 1]
    assert {t for t in tests if t in values['U', 0]} == {a, c}
    assert {t for t in tests if t in values['F', 0]} == {b, c}
    answers = (
        (True, lam([Y, C], lambda y, t: y(t))),
        (False, lam([Y, C], lambda y, t: t(left, I))),
        (False, lam([Y, C], lambda y, t: t(right, I))),
        (False, lam([Y, C], lambda y, t: supplier('U')(t))),
        (False, lam([Y, C], lambda y, t: supplier('F')(t))),
    )
    for expected, term in answers:
        assert term.ty == arrow(Y, C, o) and order(term.ty) == 5
        equation = package(term)
        assert equation.ty == J.ty and order(J.ty) == 4
        assert (normal(equation) == normal(J)) == expected
        check_row(lam([o, G], lambda b0, g: equation(g)), expected)
    return len(answers)


def screens(values, tests):
    # Check every possible dark higher head menu, including nonminimal ones.
    # Compare all callbacks in the implication. Restrict the actual fresh
    # tests separately, since they have to work after source erasure.
    counts = Counter()
    pins = {s: erased(u) for s, u in INSIDE.items()}
    accepted = {}
    for (role, w), good in values.items():
        domain = (BEFORE, INSIDE)[w]
        met = accepted[role, w] = set()
        for old, pick in product(QUIET, range(1 << len(FRESH))):
            fresh = frozenset(a for k, a in enumerate(FRESH) if pick & (1 << k))
            p = sum(bit(*a) for a in fresh)
            mask = bit(*old) | (p << (N*(1-w)))
            counts['menus'] += 1
            if any(t & mask == mask for t in set(domain)-good):
                continue
            witnesses = {t for t in good if t & bit(*old) and
                         p & (pins[t] if w else t >> N) == p}
            if not witnesses:
                continue
            counts['met'] += 1
            met.add((old, fresh))
            if old[0] == R:
                counts['right'] += 1
                assert old == (R, L) and (D, H) in fresh
                assert w or (H, L) in fresh
            if old == (L, L):
                assert (H, D) in fresh
            if not w and role == 'U' and old == (L, D):
                assert fresh
    assert counts['right'] > 0
    # Signed failing control. Omitting the inner call permits a before
    # right move at F without a simultaneous binary return.
    fast = supplier('F', guard=False)
    assert evaluation(fast, INSIDE, 1) == values['F', 1]
    good = evaluation(fast, BEFORE, 0)
    one = bit(R, L) | bit(D, H, 1)
    admit = {t for t in BEFORE if t & one == one}
    assert tests[2] in admit and admit <= good and admit - values['F', 0]
    root = [((D, L), ()), ((L, D), ()), ((R, L), ((D, H), (H, L)))]
    for t, (old, new), op in zip(tests, root, 'UFU'):
        assert (old, frozenset(new)) in accepted[op, 0]
        assert t & bit(*old) and all(t & bit(*a, 1) for a in new)
    return counts


def last_call(tests):
    # A continuation on a low argument can only ask for a constant hit.
    # Fresh returns ask for the first/second argument of f, or the input of u.
    def meets(pair, cont, fresh, w):
        f, u = pair
        return ((not cont or pair[cont-1] == H) and
                (not fresh & 1 or f == L or w and f == H) and
                (not fresh & 2 or f == R or w and f == H) and
                (not fresh & 4 or u == L or w and u == H))

    counts = Counter()
    moves = set()
    for i, w in ((0, 0), (1, 0), (2, 0), (2, 1)):
        for c, flags in product(range(3), range(8)):
            counts['low menus'] += 1
            if any(meets(a, c, flags, w) and not tests[i] & bit(*a, w) for a in PAIRS):
                continue
            for pair in PAIRS:
                quiet = tuple(D if x == H else x for x in pair)
                if not meets(pair, c, flags, w) or not meets(quiet, 0, flags, 1):
                    continue
                f, u = pair
                moves.add((i, w, f, u, c, flags))
                if i == 0:
                    assert flags & 4
                elif i == 1:
                    assert flags & 1
                elif u != H:
                    assert flags & 4 and (c == 1 or not w and flags & 2)
                else:
                    assert c == 2
                counts['met on pairs'] += 1
    # Literal body c (lambda x y. f x y) (lambda z. u z).
    chosen = {(0, 0, D, L, 0, 4), (1, 0, L, D, 0, 1), (2, 0, R, L, 0, 6),
              (2, 1, D, H, 2, 0), (2, 1, H, L, 1, 4)}
    assert chosen <= moves
    children = [set(), set()]
    for i, _, f, u, c, flags in chosen:
        tag = tests[i] >> N
        if c:
            slot = (D, D) if c == 1 else (D,)
            children[c-1].add((tag, f, u, slot))
        for k, slot in enumerate(((H, D), (D, H), (H,))):
            if flags & (1 << k):
                children[int(k == 2)].add((tag, D if f == H else f,
                                           D if u == H else u, slot))
    assert list(map(len, children)) == [3, 4]
    for axis, rows in enumerate(children):
        for _, f, u, slot in rows:
            op = (f, u)[axis]
            assert op == H or (op >= L and slot[op-L] == H)
    counts['peak'] = sum(map(len, children))
    return counts


def multiple(k):
    """Omitting any one of k+2 rows permits a solution without y.
    The order-four column and both its values are fixed as k varies.
    """
    assert k >= 1
    ty = arrow(P, *([S]*k), o)
    tx = arrow(Y, ty, o)
    assert order(ty) == 3 and order(tx) == 5

    def data(t, b, g):
        def trial(f, *us):
            if t < k:
                return g(lam([o], lambda z: us[t](z)))
            if t == k:
                return g(lam([o], lambda z: f(z, b)))
            z = f(b, g(I))
            for u in reversed(us):
                z = u(z)
            return z
        return supplier('F' if t == k else 'U'), lam([P]+[S]*k, trial)

    def omit(t, c):
        high = c(right, *([I]*k))
        if t == k:
            return high
        return c(left, *(K(high) if i == t else I for i in range(k)))

    ans = lam([Y, ty], lambda y, c: y(lam(
        [P, S], lambda f, u: c(f, u, *([I]*(k-1))))))
    assert ans.ty == tx
    runs = 0
    for i in range(k+2):
        check_row(read(lambda b, g, p: ans(*data(i, b, g)), 0), True)
        runs += 1
        for t in range(k+2):
            check_row(read(lambda b, g, p: omit(t, data(i, b, g)[1]), 0), i != t)
            runs += 1

    # Ordered use of the k unary arguments, then the binary. For the
    # written solution, the before and binary-pin rows must transmit
    # through every unary. Test all possibilities at modest k.
    implications = 0
    if k <= 5:
        for f, *us in product(range(4), *([range(3)]*k)):
            for inside in (False, True):
                z = (f == H) if inside else f in (H, R)
                for u in reversed(us):
                    z = u == H or u == L and z
                all_pass = all(u == L or inside and u == H for u in us)
                if all_pass and f == (H if inside else R):
                    assert z
                if f == (H if inside else R) and us.count(D) == 1 and H not in us:
                    assert not z
                if all_pass and f in (L, D) and H not in us:
                    assert not z
                if inside and us[0] == H:
                    assert z
                implications += 1

    # Count with tag 0 for the bottom lower shift, 1 for the word.
    # The last entry names the return at the newly bound ground input.
    fs = {(0, L, D, H, D), (1, R, L, D, H), (1, H, L, D, D)}
    us = [{(0, D, L, H), (1, R, L, H), (1, D, L, H)} for i in range(k)]
    us[0].add((1, D, H, D))
    for _, f, _, x, y in fs:
        assert f == H or (x, y)[f-L] == H
    for i, group in enumerate(us):
        for _, _, u, z in group:
            assert (i == 0 and u == H) or z == H
    assert max([2, len(fs)]+list(map(len, us))) == 4
    cut = len(fs)+sum(map(len, us))
    assert cut == 3*k+4
    return runs, implications, cut


def main():
    tests = inputs()
    assert order(C) == 3 and order(Y) == 4
    values = {(x, w): evaluation(supplier(x), data, w)
              for x in 'UF' for w, data in enumerate((BEFORE, INSIDE))}
    counts, runs = pair_check()
    print('ordered pairs by case', dict(counts), 'typed trials', runs)
    print('positive callback values', {k: len(s) for k, s in values.items()})
    print('triple rejected without y, all proper parts work, products', triple(tests, values))
    print('lower reconstruction', dict(lower_probe_check()))
    print('higher', dict(screens(values, tests)))
    print('lower', dict(last_call(tests)))
    for k in (1, 2, 3, 4, 5, 8, 12):
        print('slots, typed, word checks, cut', k, *multiple(k))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
