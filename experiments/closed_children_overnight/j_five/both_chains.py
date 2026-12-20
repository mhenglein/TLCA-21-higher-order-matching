"""Section 23.3. The 4,177 productive two-slot classes. Python 3.9+.

Check 39 readings by literal normalization on eight tests. Reconstruct
every pair with its admissible literal fields. Check both open readings,
the literal tests, productivity and all positive singleton witnesses.
No search cutoff is used as a refutation.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from both_five import WORDS, tree
from both_projection import A, C, HIT, PROJ, observe
from bounded_returns import G, P, b, g, lam, normal, o, order, p, validate
from lists_prepare import check, replace
from prefix_three import witness
from uniform import const

DIRS = 'lr'
GUARDS = [w+'!'+v for w in WORDS for v in ('', 'l', 'r', 'lr')
          if not set(w).intersection(v)]
DASHES = [w+'-' for w in WORDS]
SAVED = [w+'+'+d+i for w in WORDS for d in DIRS for i in DIRS]
CROSS = ['@'+d+i for d in DIRS for i in DIRS]
NAMES = GUARDS+DASHES+SAVED+CROSS
CODES = 'ff 76 ce 46 f7 c7 ee 66 e7 e6 00 81 20 a1 a0 d9 9b 7b 3c d1 93 f3 b5 e8 ' \
        'aa 6a 2c e1 a3 e3 a5 e0 a2 e2 a4 e9 ab f2 b4'


def first(s):
    return s[1] if s[0] in '+@' else s[0]


def read(s, apply, pin=None):
    """Apply each direction to its binary argument."""
    if not s:
        assert pin is not None
        return pin
    if s == '-':
        return b
    if s[0] == '!':
        return g(lam([o], lambda z: read(s[1:], apply, z)))
    if s[0] == '+':
        return apply(s[1], PROJ[DIRS.index(s[2])])
    if s[0] == '@':
        return apply(s[1], lam([o, o], lambda *v: apply(
            DIRS[1-DIRS.index(s[1])], const(v[DIRS.index(s[2])]))))
    return apply(s[0], const(read(s[1:], apply, pin)))


@lru_cache(None)
def gate(name):
    return lam([A, A], lambda *fs: read(name, lambda d, v: fs[DIRS.index(d)](v)))


def cases():
    for x, y in product(NAMES, repeat=2):
        yield x, y
        if first(x) in DIRS:
            yield '*'+x, y
        if first(y) in DIRS:
            yield x, '*'+y
    for d, i in product(DIRS, repeat=2):
        yield '*+'+d+i, '*+'+i+d


def request(s, t):
    names = (s.lstrip('*'), t.lstrip('*'))
    flags = [j for j, v in enumerate((s, t)) if v.startswith('*')]
    assert all(v in NAMES for v in names)

    def supply(c):
        def app(j, a, u):
            return c(u, a) if j else c(a, u)

        def field(j, d, value):
            return app(j, PROJ[DIRS.index(d)], value)

        def run(j, word):
            return read(word, lambda d, v: field(j, d, v))

        if not flags:
            return c(*[const(run(j, w)) for j, w in enumerate(names)])
        if len(flags) == 2:
            a, z = names
            assert a[0] == '+' and z == '+'+a[2]+a[1]
            return c(PROJ[DIRS.index(a[1])], PROJ[DIRS.index(a[2])])
        j, = flags
        w = names[j]
        d = first(w)

        def other(*v):
            if w[0] in '+@':
                rest = v[DIRS.index(w[2])]
                if w[0] == '@':
                    rest = field(j, DIRS[1-DIRS.index(d)], const(rest))
            else:
                rest = run(j, w[1:])
            return app(j, const(rest), const(run(1-j, names[1-j])))
        return field(j, d, lam([o, o], other))

    u = lam([C], supply)
    validate(u, {b, g})
    assert order(u.ty) == 4
    return u


def readings():
    def ordinary(l, r):
        return lam([P], lambda y: y(l, r))

    def guard(both):
        return lam([P], lambda y: g(lam([o], lambda z: y(z, z if both else b))))

    h = lam([P], lambda y: HIT)
    a, c, d, e = [ordinary(l, r) for l, r in product((b, HIT), repeat=2)]
    tests = [(h, guard(False)), (c, d), (a, c), (guard(True), e),
             (e, guard(True)), (a, h), (d, d), (h, a)]
    masks = {}
    for s in NAMES:
        masks[s] = sum(int(observe(gate(s)(*args), 0)) << k
                       for k, args in enumerate(tests))
    assert len(set(masks.values())) == len(masks) == 39
    assert ' '.join(f'{v:02x}' for v in masks.values()) == CODES
    print('eight arm pairs separate all', len(masks), 'readings')
    return masks


@lru_cache(None)
def quoted(s):
    return normal(lam([o, G], lambda z, h: replace(gate(s), {b: z, g: h})))


def exposure(u, j):
    def test(z, h, l, r):
        return replace(u, {b: z, g: h})(lam(
            [P, P], lambda x, y: y(l(x), r(x)) if j else x(l(y), r(y))))
    return normal(lam([o, G, A, A], test))


def flag(j, i):
    def test(*pair):
        return g(lam([o], lambda z: pair[j](b, z) if i else pair[j](z, b)))
    return lam([P, P], test)


def classes(masks):
    flags = [(j, d, flag(j, i)) for j in range(2) for i, d in enumerate(DIRS)]
    singleton = [witness(2, 1, tree({1: j, 2: 1-j, 3: 1-j}, 1)) for j in (0, 1)]
    keys = set()
    active = Counter()
    for pair in cases():
        u = request(*pair)
        check(u(lam([P, P], lambda x, y: p)), 1, True)
        names = [s.lstrip('*') for s in pair]
        for j, s in enumerate(names):
            assert exposure(u, j) == quoted(s)
        bits = tuple(observe(u(t), 0) for j, d, t in flags)
        assert bits == tuple(pair[j].startswith('*') and first(names[j]) == d
                             for j, d, t in flags)
        key = tuple(masks[s] for s in names), bits
        assert key not in keys
        keys.add(key)
        for j, s in enumerate(names):
            check(singleton[j](u, b), 0, s in GUARDS)
        active[sum(bits), any(s in GUARDS for s in names)] += 1
    assert len(keys) == 4177
    assert active == {(0, True): 680, (1, True): 1028,
                      (0, False): 841, (1, False): 1624, (2, False): 4}
    print('distinct productive classes', len(keys), 'individually solvable',
          sum(n for (_, yes), n in active.items() if yes))


def literal_example():
    rows = ('rl-,!l', 'r-,!', '!,-', '!r,*l-')
    t = tree({1: 2, 2: 1, 3: 1, 4: 0, 6: 3}, 2)
    candidate = witness(2, 2, t)
    for s in rows:
        check(candidate(request(*s.split(',')), b), 0, True)
    check(candidate(request('!r', 'l-'), b), 0, False)
    print('literal-field example hits four rows, fails after relabelling')


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    classes(readings())
    literal_example()


if __name__ == '__main__':
    main()
