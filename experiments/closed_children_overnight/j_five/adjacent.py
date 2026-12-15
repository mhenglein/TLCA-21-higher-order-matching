"""Typed controls for adjacent.md. Python 3.9+, no packages."""
from collections import Counter
from itertools import product
from _powers import a, c, power
from _unbounded import read as normal_length
from replay import I, K, S, arrow, lam, normal, o, order


C = arrow(S, o, o)


def read(term):
    # Read a closed ground word iteratively. Avoid a Python stack frame
    # for every c in a long output. Check short words with check.py too.
    assert term.ty == o
    node, env, stack, n = term, {}, [], 0
    for _ in range(200000):
        if node.head == 'app':
            stack.append((node.args[1], env))
            node = node.args[0]
        elif node.head == 'lam':
            v, node = node.args
            env = {**env, v: stack.pop()}
        elif node.head == 'var':
            node, env = env[node]
        elif node.head == 'c':
            n += 1
            node, env = stack.pop()
        else:
            assert node.head == 'a' and not stack
            if n <= 180:
                assert normal_length(term) == n
            return n
    raise RuntimeError('word evaluation budget exceeded')


def repeat(step, n, x):
    for _ in range(n):
        x = step(x)
    return x


def supplied(offset, k, keep):
    return lam([S, o], lambda f, x: power(offset, repeat(f, k, x if keep else a)))


def num(n):
    return lam([S, o], lambda f, x: repeat(f, n, x))


def difference(p, h):
    parts = Counter({(): 1})
    for (w, b), (v, d) in product(p.items(), repeat=2):
        parts[tuple(sorted(w+v))] -= (h+2)*b*d
    return sorted((w, b) for w, b in parts.items() if b)


def evaluate(poly, xs):
    total = 0
    for word, coeff in poly.items():
        for i in word:
            coeff *= xs[i]
        total += coeff
    return total


def build(r, p, h, outer=True, guard=True, balance=True):
    assert r > 0 and h > 0
    parts = difference(p, h)

    def make(sign):
        def body(*args):
            ns, f, x = args[:r], args[r], args[r+1]
            value = x
            for w, b in reversed(parts):
                copies = max(0, sign*b)
                if not balance and copies == 0:
                    continue
                op = lam([o], lambda u: repeat(f, copies, u))
                for i in reversed(w):
                    op = ns[i](op)
                value = op(value)
            if guard:
                for n in reversed(ns):
                    value = n(I, value)
            return f(value) if outer else value
        return lam([C]*r+[S, o], body)

    fs = make(-1), make(1)
    assert fs[0].ty == fs[1].ty and order(fs[0].ty) == 4
    return fs


def counts(pair, supplies, step, seed):
    return tuple(read(y(*supplies, step, seed)) for y in pair)


def check():
    cases = [(1, {(0,): 1, (): -2}), (1, {(0, 0): 1, (): -2}),
             (2, {(0,): 2, (1,): -2, (): -1}), (2, {(0, 1): 1, (): -2})]
    settings = [(0, 0, True), (0, 1, True), (0, 2, True), (2, 1, True),
                (1, 2, True), (0, 1, False), (3, 2, False)]
    total = no_seed = const_step = zeros = 0
    for (r, poly), h in product(cases, (1, 2, 4)):
        pair = build(r, poly, h)
        for spec in product(settings, repeat=r):
            args = tuple(supplied(*s) for s in spec)
            p = evaluate(poly, tuple(k for offset, k, keep in spec))
            for d in (0, 1, h, None):
                f = K(c(a)) if d is None else lam([o], lambda u: power(d, u))
                left, right = counts(pair, args, f, c(a))
                if d is None:
                    assert left == right == 1
                    const_step += 1
                elif not all(keep for offset, k, keep in spec):
                    assert left == right
                    no_seed += 1
                else:
                    assert right-left == d*(1-(h+2)*p*p)
                    if p:
                        assert left == right or left >= right+h+1
                    elif d > 0:
                        zeros += 1
                        assert left >= 1 and right == left+d
                total += 1
    print('direct:', total, 'tests,', const_step, 'constant steps,', no_seed,
          'discarded seeds and', zeros, 'strict increases')
    return total


def witnesses():
    total = 0
    for p, ns in [({(0,): 1, (): -2}, [2]), ({(0, 1): 1, (): -2}, [2, 1])]:
        for h in (1, 2, 4):
            f, g = build(len(ns), p, h)
            args = tuple(num(q) for q in ns)
            z = lam([f.ty, S, o], lambda y, s, v:
                    y(*args, lam([o], lambda u: repeat(s, h, u)), v))
            assert order(z.ty) == 5
            i, j = read(z(f, c, a)), read(z(g, c, a))
            assert i > 0 and j == i+h
            if j <= 180:
                assert normal(z(f)) == normal(num(i)) and normal(z(g)) == normal(num(j))
            if h == 1:
                print('positive pure observer:', ns, (i, j))
            total += 1
    return total


def reentry():
    # No natural root of 2k-1. Inspect observers with repeated input
    # occurrences, including one nested inside a Church argument.
    total = 0
    for h in (1, 2, 3):
        f, g = build(1, {(0,): 2, (): -1}, h)
        for n, m in product(range(2), range(3)):
            args = num(n), num(m)
            expressions = [
                lambda y, s, x: y(args[0], s, y(args[1], s, x)),
                lambda y, s, x: y(y(args[0]), s, y(args[1], s, x)),
                lambda y, s, x: y(args[0], lam([o], lambda u: y(args[1], s, u)), x),
                lambda y, s, x: y(args[0], K(x), y(args[1], s, x))]
            for fn in expressions:
                z = lam([f.ty, S, o], fn)
                assert order(z.ty) == 5
                i, j = read(z(f, c, a)), read(z(g, c, a))
                assert i == j or i >= j+h+1
                total += 1
    print('negative re-entry:', total, 'typed observers')
    return total


def omissions():
    # All three polynomials have no natural-number root. Changing
    # one construction rule in each case admits a false increase.
    cases = [
        ({'outer': False}, {(0,): 1, (): 1}, (num(1),), K(a), c(a)),
        ({'guard': False}, {(0,): 2, (): -1}, (supplied(0, 1, False),), c, a),
        ({'balance': False}, {(0,): 2, (1,): -2, (): -1},
         (supplied(3, 0, True), num(0)), c, a)]
    for change, p, args, step, seed in cases:
        pair = build(len(args), p, 1)
        modified = build(len(args), p, 1, **change)
        x, y = counts(modified, args, step, seed)
        i, j = counts(pair, args, step, seed)
        assert y > x and (i == j or i >= j+2)
        print('delete', next(iter(change)), (x, y), 'intact', (i, j))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    omissions()
    print('PASS:', check(), 'closed calls,', witnesses(), 'pure witnesses,', reentry(), 'nested observers')
