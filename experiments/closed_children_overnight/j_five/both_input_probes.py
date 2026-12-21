"""Typed checks for the three-slot input count, §23.3 (IP).
Non-exhaustive tests of the proof. Standard library, Python 3.9+ without -O.
"""
from itertools import permutations, product
from random import Random

from both_projection import PROJ, HIT, arms
from bounded_returns import P, Term, arrow, b, g, lam, normal, o, p, validate
from uniform import const

T = arrow(P, P, o)
U = arrow(P, P, P, o)
ONE = tuple(tuple(arms(i)) for i in range(2))
ORDERS = tuple(w for l in range(3) for w in permutations(range(2), l))


def expected(t, w):
    """Quote under b, g (and optionally p), leaving all names distinct."""
    for x in ((p,) if w else ())+(g, b):
        t = Term(arrow(x.ty, t.ty), 'lam', x, t)
    return normal(t)[1]


KEY = (expected(HIT, 0), expected(p, 1))


def hit(t, w):
    return expected(t, w) == KEY[w]


def duo(i, l, r):
    # A two-slot input with prescribed root i and two one-slot children.
    return lam([P, P], lambda *f: f[i](l(f[1-i]), r(f[1-i])))


def expose(z, i, d):
    return lam([P], lambda v: z(v, PROJ[d]) if i else z(PROJ[d], v))


def children(z, i):
    return tuple(expose(z, i, d) for d in (0, 1))


def guard(i, d):
    return lam([P, P], lambda *f: g(lam([o], lambda z:
        f[i](z if d == 0 else b, z if d else b))))


def two(w):
    # All slot roots, constants and residual predicates under a guard.
    terms = [duo(*c) for c in product(range(2), ONE[w], ONE[w])]
    if not w:
        tests = (const(b),)+PROJ
        guards = {}
        for q in two(1):
            # q is built over b,p. Bind its p as the guard's new variable.
            op = Term(arrow(o, T), 'lam', p, q)
            a = lam([P, P], lambda *f: g(lam([o], lambda z: op(z, *f))))
            key = tuple(hit(a(*pair), 0) for pair in product(tests, repeat=2))
            guards[key] = a
        # 2 constants, two choices of first slot with 5*5-1
        # nonempty branch pairs, overlap of 2**4-1 nonempty tests.
        assert len(guards) == 35
        terms += list(guards.values())
    else:
        terms += [lam([P, P], lambda *_: t) for t in (b, p)]
    assert len(terms) == (74 if w else 197)
    return terms


def word(letters, order, end):
    for j in reversed(order):
        end = letters[j](const(end))
    return end


def ask(z, i, own, other):
    v = (const(own), const(other))
    return z(*v[::-1]) if i else z(*v)


def gate(z, l, r):
    return z(const(l), const(r))



def exposed(z, pos, d):
    def body(x, y):
        return z(*((x, y)[:pos]+(PROJ[d],)+(x, y)[pos:]))
    return lam([P, P], body)


def realize(flags, reading, slot):
    """IP3. reading[i](a,b) is a ground term. slot(i,j,a,b,x,y) is a body."""
    def outer(c):
        def field(j):
            if flags[j] is not None:
                return PROJ[flags[j]]

            def supply(x, y):
                def out(i):
                    a, z = (exposed(c, i, d) for d in range(2))
                    if i == j:
                        return reading[i](a, z)
                    return b if flags[i] is None else slot(i, j, a, z, x, y)
                return c(*(const(out(i)) for i in range(3)))
            return lam([o, o], supply)
        return c(*(field(j) for j in range(3)))
    v = lam([U], outer)
    validate(v, {b, g})
    return v


def check_exposed():
    rng = Random(23)
    n = 0

    def fragment(i, j, a, z, x, y):
        # Pass an older ground variable after calling the other arm,
        # sometimes below a fresh guard.
        return a(lam([o, o], lambda u, v:
                     z(lam([o, o], lambda r, s:
                           (x, y, u, v, r, s)[(2*i+j) % 6]), PROJ[j % 2])),
                 lam([o, o], lambda r, s: g(lam([o], lambda t:
                     z(const(t), const(r))))))
    reading = (lambda a, z: fragment(0, 0, a, z, HIT, b),
               lambda a, z: g(lam([o], lambda x: z(const(x), const(a(*PROJ))))),
               lambda a, z: z(PROJ[0], const(a(PROJ[1], const(HIT)))))
    samples = [two(w) for w in range(2)]
    for flags in product((None, 0, 1), repeat=3):
        v = realize(flags, reading, fragment)
        for i in range(3):
            for d in range(2):
                ins = lam([P]*3, lambda *f: g(lam([o], lambda t:
                          f[i](t if not d else b, t if d else b))))
                assert hit(v(ins), 0) == (flags[i] == d)
                n += 1
            for w in (0, 1):
                for _ in range(32):
                    a, z = rng.choices(samples[w], k=2)
                    if flags[i] is None:
                        goal = reading[i](a, z)
                    else:
                        def field(j):
                            return (PROJ[flags[j]] if flags[j] is not None else
                                    lam([o, o], lambda x, y: fragment(i, j, a, z, x, y)))
                        goal = (a, z)[flags[i]](*(field(j) for j in range(3) if j != i))

                    def probe(*f):
                        rest = f[:i]+f[i+1:]
                        return f[i](a(*rest), z(*rest))
                    assert hit(v(lam([P]*3, probe)), w) == hit(goal, w)
                    n += 1
    print('27 flag vectors with saved arguments, tests', n)



def shared_end():
    """IP5. Two different dark traces end at the same written occurrence.
    B(L,K z) returns z at root 0 via its first child, at root 1 directly.
    """
    unary = arrow(P, o)
    tested = observed = 0

    def marked(which, mask):
        def term(c, t):
            def body(x, y):
                z = (x, y)[which]
                k = c(const(z))
                branch = gate(t, k if mask & 1 else z, k if mask & 2 else z)
                return t(PROJ[0], const(branch))
            return c(lam([o, o], body))
        field = lam([unary, T], term)
        validate(field, set())
        return field
    for level in range(2):
        sample = two(level)
        truth = p if level else HIT
        for direction in range(2):
            signatures = set()
            for mask in range(4):
                result = marked(direction, mask)
                for z, l, r in product(sample, (b, truth), (b, truth)):
                    c = lam([P], lambda f: f(l, r))
                    assert hit(result(c, z), level) == hit(
                        z(PROJ[0], const((l, r)[direction])), level)
                    tested += 1
                if level:
                    continue
                signature = []
                for i, a, u, v in product(range(2), repeat=4):
                    c = lam([P], lambda f: g(lam([o], lambda fresh:
                            f(fresh if a == 0 else b, fresh if a else b))))
                    z = duo(i, ONE[0][2*u], ONE[0][2*v])
                    answer = hit(result(c, z), 0)
                    assert answer == (a == direction and bool(i or u) and not (mask >> i & 1))
                    signature.append(answer)
                    observed += 1
                signatures.add(tuple(signature))
            if not level:
                assert len(signatures) == 4
    print('shared ends, ordinary and guard observations', tested, observed)



def simultaneous():
    """Both fields call B. Use both disjoint and overlapping present arms."""
    rng = Random(23)
    n = 0
    for run in range(72):
        defs = []
        rec = []
        for i in range(2):
            j = i if run % 2 else run % 4 // 2
            w = rng.choice(ORDERS)
            d = rng.randrange(2)
            mark = bool(w) and (run+i) % 4 == 0
            routes = [None, None]
            if not mark and (run+i) % 3:
                routes[i] = (1-d, rng.choice(ORDERS))
            defs.append(example(i, 0, j, d, w, mark, tuple(routes), run % 6, True))
            rec.append((j, d, w))

        def body(a, z):
            def term(pair):
                return lam([o, o], lambda *x: pair[0](a, z, x))
            return a(*map(term, defs))
        term = lam([T, T], body)
        validate(term, {b, g})
        for level in range(2):
            for h, q, k in product(range(2), range(2), range(13 if not level else 9)):
                c = rng.choices(ONE[level], k=2)
                if k < 9:
                    t = rng.choices(ONE[level], k=2)
                    z = duo(q, *t)
                    code = ('slot', q, t)
                else:
                    z = guard(q, k % 2)
                    code = ('guard', q, k % 2)
                fs = [pair[1](h, c, code, True) for pair in defs]
                other = lam([o, o], fs[1-h])
                predicted = fs[h](c[0](other), c[1](other))
                assert hit(term(duo(h, *c), z), level) == hit(predicted, level)
                n += 1
        for i, q, l, r, a in product(range(2), repeat=5):
            z = duo(q, ONE[0][2*l], ONE[0][2*r])
            j, d, w = rec[i]
            assert hit(term(guard(i, a), z), 0) == (
                q == j and a == d and all((l, r)[s] for s in w))
            n += 1
    print('two B-headed fields, probes', n)


def shortened():
    """Move a test of the opposite literal's selected C into the inner field.
    Check guards at C and D, local and older variables, and both levels.
    """
    seen = 0
    rng = Random(5)
    for level in range(2):
        sample = ONE[level]
        for a, e, direc, mode in product(range(2), range(2), range(2), range(6)):
            w = (direc, 1-direc)
            for x, y, d in product(sample, repeat=3):
                c = (x, y)
                other = rng.choice(sample)

                def candidate(move):
                    def outer(l, r):
                        def inner(u, v):
                            out = (l, r, u, v, other(const(l)), c[a](PROJ[1]))[mode]
                            return c[a](const(out)) if move else out
                        return word(c, (1-a,) if move else w,
                                    (d, other)[e](lam([o, o], inner)))
                    return c[a](lam([o, o], outer))
                assert hit(candidate(0), level) == hit(candidate(1), level)
                seen += 1
    print('shortened words behind a literal', seen)


def repeated():
    """Only passes taking a constant field are erased in a Q word."""
    tested = lost = 0
    for level in range(2):
        sample = ONE[level]
        for c, m in product(sample, repeat=2):
            for x in (b, p if level else HIT):
                one = c(const(m(const(x))))
                two_passes = c(const(m(const(c(const(x))))))
                assert hit(one, level) == hit(two_passes, level)
                tested += 1
            # A new binder can instead be observed by a guard.
            for d in range(2):
                direct = c(lam([o, o], lambda *v: m(const(v[d]))))
                blocked = c(lam([o, o], lambda *v: m(const(c(const(v[d]))))))
                left, right = hit(direct, level), hit(blocked, level)
                if left != right:
                    assert not level and left and not right
                    lost += 1
    assert (tested, lost) == (234, 16)
    print('constant word deletions, losses with a new variable', tested, lost)


def example(field_index, literal_dir, j, d, w, mark, routes, mode, split=False):
    """F_i has one present B arm j. The opposite field is literal.
    routes[h] selects either arbitrary action or (e, word) at absent arm.
    mode varies saved ground inputs in the action there.
    """
    assert not mark or (w and routes == (None, None))
    k = 1-j

    def inner(c, t, x, y):
        # Actual body of U in (IP11). Older x's, both fresh y's
        # and a call using both C and D occur in these controls.
        return (*x, *y, c[0](const(t[1](const(x[1])))),
                t[0](lam([o, o], lambda u, v: c[1](const(u)))))[mode]

    def free(c, t, x):
        return c[1](lam([o, o], lambda u, v:
                    t[0](const((*x, u, v)[mode % 4]))))

    def field(a, z, x):
        dj, dk = children(z, j), children(z, k)
        c = [children(a, h) for h in range(2)]

        def active(*y):
            if mark:
                return y[w[0]]
            def body(h):
                return inner(c[h], dk, x, y)
            return ask(z, j, word(dj, w, x[d]), gate(a, body(0), body(1)))

        def absent(*y):
            def body(h):
                if routes[h] is None:
                    return ask(z, k, free(c[h], dk, x), b)
                e, v = routes[h]
                return word(c[h], v, y[e])
            if mark:
                return ask(z, j, word(dj, w[1:], x[d]),
                           gate(a, free(c[0], dk, x), free(c[1], dk, x)))
            return gate(a, body(0), body(1))
        args = (lam([o, o], active), lam([o, o], absent))
        return z(*(args[::-1] if j else args))

    def body(a, z):
        fs = (lam([o, o], lambda *x: field(a, z, x)), PROJ[literal_dir])
        return a(*(fs[::-1] if field_index else fs))
    result = lam([T, T], body)
    validate(result, {b, g})

    def observed(h, c, z, field_only=False):
        def act(*x):
            if z[0] == 'slot':
                _, q, t = z
                if q == j:
                    return word(t, w, x[d])
                if routes[h] is None:
                    return free(c, t, x)
                e, v = routes[h]
                call = t[e](lam([o, o], lambda *y: inner(c, t, x, y)))
                return word(c, v, call)
            if z[0] == 'const':
                return z[1]
            _, q, test_dir = z
            if q == j:
                return HIT if mark and w[0] == test_dir else b
            if routes[h] is None:
                return b
            e, v = routes[h]
            return g(lam([o], lambda fresh: word(c, v, fresh if e == test_dir else b)))
        if field_only:
            return act
        if h == field_index:
            return act(c[0](PROJ[literal_dir]), c[1](PROJ[literal_dir]))
        return c[literal_dir](lam([o, o], act))
    return (field if split else result), observed


def prescribed():
    rng = Random(21)
    n = probes = 0
    tries = [(v, e) for v in ORDERS for e in range(2)]
    for j, i, w in product(range(2), range(2), ORDERS):
        for flag in range(2+len(tries)):
            if flag == 1 and not w:
                continue
            r = [None, None]
            if flag >= 2:
                v, e = tries[flag-2]
                r[0] = e, v
                r[1] = 1-e, tuple(reversed(v))
                if flag % 3:
                    r[flag % 2] = None
            a, d = rng.randrange(2), rng.randrange(2)
            term, action = example(i, a, j, d, w, flag == 1, tuple(r), flag % 6)
            n += 1
            for level in range(2):
                suite = ONE[level]
                for h, z in product(range(2), range(11 if not level else 7)):
                    c = rng.choices(suite, k=2)
                    if z < 5:
                        v = rng.choices(suite, k=2)
                        zz = duo(z % 2, *v)
                        data = ('slot', z % 2, v)
                    elif z < 7:
                        val = b if z == 5 else p if level else HIT
                        zz = lam([P, P], lambda *_: val)
                        data = ('const', val)
                    else:
                        q, side = divmod(z-7, 2)
                        zz = guard(q, side)
                        data = ('guard', q, side)
                    got = term(duo(h, *c), zz)
                    goal = action(h, c, data)
                    assert hit(got, level) == hit(goal, level)
                    probes += 1
                for presence, side in product(product(range(2), repeat=2), range(2)):
                    c = [suite[2*f] for f in presence]
                    for q in range(2):
                        v = term(guard(i, side), duo(q, *c))
                        good = q == j and side == d and all(presence[l] for l in w)
                        assert hit(v, level) == (good and level == 0)
                        probes += 1
    print('B-headed fields, probes', n, probes)


if __name__ == '__main__':
    repeated()
    shared_end()
    check_exposed()
    prescribed()
    simultaneous()
    shortened()
