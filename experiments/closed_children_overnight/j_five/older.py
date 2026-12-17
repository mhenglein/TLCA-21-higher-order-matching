"""A bound using disagreements at older local heads. See older.md."""
from collections import Counter
from itertools import product

from catalogue import BEFORE, catalogue, moves
from arms import direction
from late import probe, triples
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, N, P, Y, at, left, read, right
from support import check_row


def trim(t, d):
    """Drop every projection unused on this quiet path."""
    assert t & at(*d)
    u, v = d
    if t & at(0, v):
        u = 0
    if t & at(u, 0):
        v = 0
    return u, v


def trimmed():
    states = triples()
    stats = Counter()
    stale = Counter()
    for a, y, _ in catalogue():
        j = direction(y)
        lost = bool(j and a[probe(j, True)] and not a[probe(j, False)])
        win = frozenset(t for t in BEFORE if a[t])
        for t, u, _ in states:
            if t not in win or u not in win:
                continue
            choices = moves(win, t)
            dt = {trim(t, d) for d, _ in choices}
            du = {trim(u, d) for d, _ in moves(win, u)}
            assert len(dt) == 1 and dt == du
            d, = dt
            assert any(e == d for e, _ in moves(win, u))
            # All shifted positives of u suffice with this d.
            needed = at(*d) | ((u >> N) << N)
            assert not any(needed & v == needed and v not in win for v in BEFORE)
            for e, tests in choices:
                assert u & at(*e) and trim(u, e) == d
                changed = any(not u & at(*x, 1) for x in tests)
                stats[e != d, changed] += 1
                if e != d:
                    strong = at(*e) | ((u >> N) << N)
                    if any(strong & v == strong and v not in win for v in BEFORE):
                        stale[lost, e, d] += 1
    assert stale == {(True, (2, 2), (2, 0)): 40, (True, (3, 2), (3, 0)): 40}
    print('insufficient untrimmed choices', sum(stale.values()))
    print('trimmed quiet choices, lost shifted list', dict(stats))
    assert stats == {(False, False): 18189, (True, False): 1589,
                     (False, True): 376, (True, True): 92}


def count(q, k):
    """Uniform estimates, with all the pairs included."""
    width, cost = 1, 0
    for i in range(1, q+1):
        end = max(k*k, 2)*width
        keep = i*(i-1)//2 * end
        width = keep+2
        cost += keep+1
    return width, cost


def term(n, guarded):
    """Use the early witness of the last row to change the other readings."""
    def body(s, y, r, v, b, *tags):
        def below(ws, x, i):
            if i == n:
                return v(x)

            def step(f, h):
                other = x if guarded else h(b)
                probe = tags[i](ws[i](h(b), other))
                return f(probe, below(ws, x, i+1))
            return y(lam([P, S], step))

        def bind(ws):
            if len(ws) == n:
                return r(lam([o], lambda x: below(ws, x, 0)))
            return s(lam([P, S], lambda w, u: bind(ws+(w,))))
        return bind(())
    return lam([Y, Y, G, S, o]+[S]*n, body)


def tagged(n, who, guarded):
    """Keep the n tags rigid. Unroll the word above and the one below g."""
    word = term(n, guarded)
    assert order(word.ty) == 5

    def use(b, g, *tags):
        s = lam([C], lambda c: c(right if who == 1 else left, K(b)))
        y = lam([C], lambda c: c(left, K(c(right, K(b)))))
        r = lam([S], lambda t: g(t) if who != 2 else t(b))
        return word(s, y, r, I if who != 2 else K(g(I)), b, *tags)
    return lam([o, G] + [S]*n, use)


def phases(n, t):
    def path(normal_tree):
        out = []
        head, args = normal_tree
        while 2 <= head < 2+n:
            out.append(head-2)
            one, = args
            head, args = one
        return out, head, args

    early, head, children = path(normal(t)[1])
    assert head == 1
    body, = children
    under, leaf, args = path(body)
    assert leaf == 2+n and not args
    return early, under


def series():
    rows = products = altered = 0
    for n in range(1, 7):
        full = list(range(n))
        for guarded in (False, True):
            packed = []
            for who in range(3):
                t = tagged(n, who, guarded)
                early, under = phases(n, t)
                assert early == (full if who == 2 else [])
                assert under == ([] if who == 2 else
                                 [0] if guarded and who == 1 else full)
                row = read(lambda b, g, p: t(b, g, *([I]*n)), 0)
                check_row(row, True)
                packed.append(row)
                rows += 1
                for i in range(n):
                    def cut(b, g, p):
                        tags = [K(b) if k == i else I for k in range(n)]
                        return t(b, g, *tags)
                    check_row(read(cut, 0), i not in early+under)
                    altered += 1
            assert normal(pack(packed)) == normal(J)
            products += 1
    assert (rows, products, altered) == (36, 12, 126)
    print('tagged successes', rows, 'products', products, 'deletions', altered)


def split_example():
    """Moving a set of sites. Distinct sites for two members, under binders."""
    def test(i, keep, fill):
        def run(b, g, p):
            def d(h, k):
                return [h(h(b)), k(k(b)), g(I), h(k(b))][i]

            def applied(tag, x):
                v = {'hit': p, 'miss': b, 'answer': g(I) if i != 3 else p}[fill]
                return v if tag in keep else b
            return d(lam([o], lambda x: applied(0, x)),
                     lam([o], lambda x: applied(1, x)))
        return run

    total = 0
    for keep in [(), (0,), (1,), (0, 1)]:
        for i in range(4):
            before = i != 3
            ok = i == 2 or (1 if i == 1 else 0) in keep
            check_row(read(test(i, keep, 'answer'), int(not before)), ok)
            check_row(read(test(i, keep, 'miss'), int(not before)), i == 2)
            total += 2
            if i in (0, 1, 3):
                check_row(read(lambda b, g, p: test(i, keep, 'hit')(
                    b, lam([S], lambda _: b), p), 1), ok)
                total += 1
    assert total == 44
    print('two-site move', total)


def quiet_tests():
    """Tag one older site per stage in the body, independently of actual inputs."""
    def measure(n, guarded):
        def run(a):
            def path(b, *tags):
                slots = (K(K(b)), left, right)
                y = lam([C], lambda c: c(left, K(c(right, K(b)))))

                def walk(i):
                    if i == n:
                        return b

                    def block(f, h):
                        z = b if guarded else h(b)
                        return f(tags[i](slots[a[i]](h(b), z)), walk(i+1))
                    return y(lam([P, S], block))
                return walk(0)
            seen = []
            h, args = normal(lam([o]+[S]*n, path))[1]
            while h:
                seen.append(h-1)
                child, = args
                h, args = child
            assert not args
            return set(seen)
        rows = [(a, run(a)) for a in product(range(3), repeat=n)]
        scores = Counter()
        for (a, e), (b, f) in product(rows, repeat=2):
            scores[sum({a[i], b[i]} == {1, 2} for i in e & f)] += 1
        return len(rows), sum(scores.values()), max(scores)

    total = pairs = 0
    for n, guarded in product(range(1, 6), (False, True)):
        q, k, maximum = measure(n, guarded)
        total += q
        pairs += k
        assert maximum == (1 if guarded else n)
    assert (total, pairs) == (726, 132858)
    print('quiet traces', total, 'pairs', pairs)


def two_last_sites():
    """One last mismatching site on each side can give two conflicts."""
    def visit(reverse):
        def run(b, a, d):
            outer, inner = (right, left) if reverse else (left, right)
            y = lam([C], lambda c: c(outer, K(c(inner, K(b)))))
            return y(lam([P, S], lambda f, h: f(
                a(outer(h(b), b)), d(outer(b, h(b))))))
        return normal(lam([o, S, S], run))[1]

    assert visit(False) == (1, ((2, ((0, ()),)),))
    assert visit(True) == (2, ((1, ((0, ()),)),))
    print('two opposite conflicts in two orders')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    trimmed()
    series()
    split_example()
    quiet_tests()
    two_last_sites()
    estimates = [count(q, 6) for q in range(5)]
    assert estimates == [(1, 0), (2, 1), (74, 74), (7994, 8067),
                         (1726706, 1734772)]
    print('width and promotions at K = 6', estimates)
