"""Pure inputs through order four, exact outputs X and XXX. See three.md.

decide returns ('YES', checked term), ('NO', None) or ('UNKNOWN', None).
Only proof-covered cases receive NO. Resource limits raise errors.
"""
from itertools import product
from _powers import a, c, columns, domains, power
from _unbounded import data
from replay import I, K, S, Term, lam, normal, o, order


X, Y = Term(S, 'X'), Term(S, 'Y')
empty = (-1, ())


def word(t):
    h, args = normal(t)[1]
    result = ''
    while args:
        assert len(args) == 1 and h in ('X', 'Y')
        result += h
        h, args = args[0]
    assert h == 'a'
    return result


def read(plan, fs, gs):
    return tuple(word(plan(env, X, Y, a)) for env in (fs, gs))


def skeletons(ar, cap):
    # One slot per first-order argument followed by two unary letters.
    # In a one-letter search Y is omitted.
    left = cap

    def trees(available):
        nonlocal left
        yield empty
        for i in available:
            if not ar[i]:
                yield i, ()
                continue
            other = tuple(j for j in available if j != i)
            for vs in product(trees(other), repeat=ar[i]):
                left -= 1
                if left < 0:
                    raise RuntimeError('tree budget exceeded')
                yield i, vs

    yield from trees(tuple(range(len(ar))))


def intervals(tree, path=()):
    # Select a head on the path and a proper descendant, possibly its
    # immediate child. The insertion goes before that descendant.
    for i in range(len(path)):
        yield path[:i], path[i:]
    for j, child in enumerate(tree[1]):
        yield from intervals(child, path+(j,))


def plain(tree, xs, end):
    i, kids = tree
    return end if i < 0 else xs[i](*(plain(t, xs, end) for t in kids))


def modify(tree, xs, end, env, change):
    if change is None:
        return plain(tree, xs, end)
    before, through, mode, macro = change
    if before:
        idx, kids = tree
        update = before[1:], through, mode, macro
        return xs[idx](*(modify(t, xs, end, env, update) if i == before[0]
                         else plain(t, xs, end) for i, t in enumerate(kids)))
    pieces = []
    for j in through:
        idx, kids = tree
        parts = tuple(None if i == j else plain(t, xs, end) for i, t in enumerate(kids))
        step = lam([o], lambda z: xs[idx](*(z if t is None else t for t in parts)))
        pieces.append(step)
        tree = kids[j]
    tail = plain(tree, xs, end)
    first = pieces[0]

    def rest(value):
        for op in reversed(pieces[1:]):
            value = op(value)
        return value

    if mode in (1, 2):
        for _ in range(mode):
            tail = first(tail)
        # Only the recorded projection can actually continue to the
        # insertion. The other arms may reuse their original core terms.
        return first(rest(tail))
    if mode == 'double':
        return macro(env, lam([o], lambda z: first(rest(z))), I, tail)
    assert mode == 'guard'
    return macro(env, first, lam([o], rest), tail)


def plan(idx, bind, trees, which=-1, change=None):
    def run(env, x, y, end):
        def body(i, *vs):
            update = change if i == which else None
            return modify(trees[i], vs+(x, y), end, env, update)
        return env[idx](*(lam(ts, lambda *vs: body(i, *vs)) for i, ts in enumerate(bind)))
    return run


def cores(fs, gs, n, cap):
    used = 0
    for idx, f in enumerate(fs):
        bind = tuple(domains(t) for t in domains(f.ty))
        used_args = data(f)[1] | data(gs[idx])[1]
        parts = [skeletons(ar+(1,)*n, cap) if j in used_args else [empty]
                 for j, ar in enumerate(columns(f.ty))]
        for trees in product(*parts):
            used += 1
            if used > cap:
                raise RuntimeError('core budget exceeded')
            yield idx, bind, trees


def choices(core, modes):
    idx, bind, trees = core
    for i, tree in enumerate(trees):
        for start, path in intervals(tree):
            for mode, macro in modes:
                yield plan(idx, bind, trees, i, (start, path, mode, macro))


def pure(t):
    def valid(tree):
        i, kids = tree
        return isinstance(i, int) and all(valid(z) for z in kids)
    return valid(normal(t)[1])


def decide(fs, gs, stats=None, cap=30000):
    if not __debug__:
        raise RuntimeError('run without -O')
    fs, gs = tuple(fs), tuple(gs)
    types = tuple(f.ty for f in fs)
    assert types == tuple(g.ty for g in gs)
    assert all(order(t) <= 4 for t in types)
    assert all(pure(v) for v in fs+gs)
    small = all(sum(r > 0 for r in ar) <= 2 for t in types for ar in columns(t))
    tests = 0
    weak = strong = double = None

    def probe(op):
        nonlocal tests
        tests += 1
        if tests > cap:
            raise RuntimeError('test budget exceeded')
        return read(op, fs, gs)

    def report(method):
        if stats is not None:
            stats.update(tests=tests, small=small, method=method,
                         weak=weak is not None, strong=strong is not None)

    def success(method, body):
        answer = lam(types, lambda *env: body(env, c, I, a))
        assert normal(answer(*fs)) == normal(c(a))
        assert normal(answer(*gs)) == normal(power(3, a))
        report(method)
        return 'YES', answer

    one = []
    for core in cores(fs, gs, 1, cap):
        direct = plan(*core)
        lhs, rhs = probe(direct)
        if bool(lhs) != bool(rhs):
            def choose(env, x, y, end):
                short, long = x(end), x(x(x(end)))
                if lhs:
                    short, long = long, short
                return direct(env, K(long), I, short)
            return success('zero split', choose)
        if (lhs, rhs) == ('X', 'XXX'):
            return success('core', direct)
        if (lhs, rhs) not in (('X', 'X'), ('X', 'XX')):
            continue
        if rhs == 'XX':
            double = direct
            one.append(core)
        for op in choices(core, [(1 if rhs == 'XX' else 2, None)]):
            if probe(op) == ('X', 'XXX'):
                return success('direct repeat', op)

    if not one:
        report('no charged core')
        return 'NO', None

    for core in one:
        for op in choices(core, [('double', double)]):
            if probe(op) == ('X', 'XXX'):
                return success('nested double', op)

    # Look for a weak and a strict guard. In each test Y must be
    # present. Its multiplicity on the left can vary for the weak form.
    eligible = []

    def take(op, pair):
        nonlocal weak, strong
        left, right = pair
        if right == 'XYX' and left.startswith('XY') and set(left[1:]) == {'Y'}:
            weak = op
            if left == 'XY':
                strong = op

    for core in cores(fs, gs, 2, cap):
        op = plan(*core)
        pair = probe(op)
        take(op, pair)
        if pair == ('XY', 'XY'):
            eligible.append(core)
        if pair[1] == 'XY' and pair[0].startswith('XY') and set(pair[0][1:]) == {'Y'}:
            for repeat in choices(core, [(1, None)]):
                take(repeat, probe(repeat))
        if strong:
            break
    if weak and not strong:
        for core in eligible:
            for op in choices(core, [('guard', weak)]):
                if probe(op) == ('XY', 'XYX'):
                    strong = op
                    break
            if strong:
                break
    if weak:
        for core in one:
            for op in choices(core, [('guard', strong or weak)]):
                if probe(op) == ('X', 'XXX'):
                    return success('nested guard', op)
    if small or strong or not weak:
        report('complete finite test')
        return 'NO', None
    report('wide callback and only a weak guard')
    return 'UNKNOWN', None
