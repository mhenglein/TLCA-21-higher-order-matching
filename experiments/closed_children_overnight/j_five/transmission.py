"""Two-level checks of transmission.md. Standard library, Python >=3.9."""
from collections import Counter
from itertools import product

from lags import words, lifts
from one import B, H, T, run
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, C, Y, check_row, left, right, read, tables, at


def unary(i, b, p):
    return [K(b), K(p), I][i]


def host(mode, b, p):
    # An ordinary relay, a weaker variant on erased supplies, the live
    # variant, and one incompatible supply for a negative control.
    def applied(c):
        if mode == 'different':
            return c(left, I)
        f = {'relay': right, 'dead': K(K(b)), 'pin': K(K(p))}[mode]
        return c(left, lam([o], lambda z: c(f, K(z))))
    return lam([C], applied)


def part(y, w, b, c):
    return y(lam([P, S], lambda f, v: f(c(v), w(v(b)))))


def open_expression():
    # Normalize with two older unary inputs and the continuation free.
    def expression(a, w, c, b):
        return a(part(host('relay', b, b), w, b, c))
    actual = lam([S, S, G, o], expression)
    expected = lam([S, S, G, o], lambda a, w, c, b: a(c(w)))
    assert normal(actual) == normal(expected)
    assert [order(x) for x in (P, C, Y, arrow(Y, S, G, o), J.ty)] == [2, 3, 4, 5, 4]
    # A different dark supply can give a hole unavailable at d.
    def separated(mode):
        return lam([o, o, o], lambda l, r, b: part(
            host(mode, b, b), K(l), b, lam([S], lambda v: v(r))))
    assert normal(separated('relay')) == normal(lam([o]*3, lambda l,r,b: l))
    assert normal(separated('different')) == normal(lam([o]*3, lambda l,r,b: r))
    for mode in ('relay', 'different'):
        check_row(read(lambda b, g, p: part(
            host(mode, b, b), K(b), b, lam([S], lambda v: v(p))), 1),
                  mode == 'different')
    print('open normal form and distinct hole controls passed')


def tables_check():
    # All inside observations of the relay and its dark weakening.
    inside, _ = tables()
    def value(t, mode):
        f = {'relay': 3, 'dead': 0, 'pin': 1}[mode]
        j = H if t & at(f, B) else T if t & at(f, H) else B
        return bool(t & at(2, j))
    count = 0
    for t in inside:
        assert not value(t, 'dead') or value(t, 'relay')
        # Compare the u of lags.md and the common upper c L I.
        assert not value(t, 'dead') or t & at(2, T)
    for a, w, k, end in product(range(3), range(3), range(5), range(2)):
        for mode in ('relay', 'dead', 'pin', 'different', 'words'):
            def body(b, g, p):
                head, old = unary(a, b, p), unary(w, b, p)
                def call(v):
                    e = p if end else b
                    for _ in range(k):
                        e = v(e)
                    return e
                c = lam([S], call)
                if mode == 'words':
                    return head(c(old))
                return head(part(host(mode, b, p), old, b, c))
            slot = {'relay': w, 'words': w, 'dead': B, 'pin': H, 'different': T}[mode]
            ans = run([0]+[1]*k, [a, slot], end)
            check_row(read(body, 1), ans == H)
            if mode in ('dead', 'relay') and ans == H:
                assert run([0]+[1]*k, [a, w], end) == H
            count += 1
    print(len(inside), 'inside callback entries,', count, 'ground checks')


def outside():
    # The weak test that allows only occurrences outside g is insufficient.
    total = 0
    for k, under, good in product(range(4), (False, True), (False, True)):
        def body(b, g, p):
            def c(v):
                def iterate(z):
                    for _ in range(k):
                        z = v(z)
                    return z
                return g(lam([o], iterate)) if under else iterate(g(I))
            cb = lam([S], c)
            if good:
                return part(host('relay', b, b), I, b, cb)
            return cb(lam([o], lambda z: cb(K(z))))
        check_row(read(body, 0), good or not under or not k)
        total += 1
    print(total, 'before probes including three negative inner-g controls')


def nested():
    # A single written variable passed through successive calls. Each relay
    # recovers an earlier unary value in an invocation with f = right.
    n = 4
    def abstract(keep):
        def generate(*params):
            *ys, old, end, b = params
            def rec(i, slot):
                if i == n:
                    return end(slot)
                if i not in keep:
                    return rec(i+1, slot)
                return part(ys[i], slot, b, lam([S], lambda u: rec(i+1, u)))
            return rec(0, old)
        w = lam([Y]*n + [S, G, o], generate)
        assert order(w.ty) == 5
        return w

    cache = {}
    def probe(flags, old, keep, level):
        if keep not in cache:
            cache[keep] = abstract(keep)
        def body(b, g, p):
            ys = [host(mode, b, p) for mode in flags]
            end = lam([S], lambda v: v(b)) if level else g
            return cache[keep](*ys, unary(old, b, p), end, b)
        return read(body, level)

    all_sites = tuple(range(n))
    stats = Counter()
    good = []
    for flags, old in product(product(('relay', 'dead', 'pin'), repeat=n), (H, T, B)):
        # Track the pin by its provider, including transmission through later relays.
        owner = -1 if old == H else None
        for i, mode in enumerate(flags):
            if mode != 'relay':
                owner = i if mode == 'pin' else None
        ok = owner is not None
        full = probe(flags, old, all_sites, 1)
        check_row(full, ok)
        stats['original'] += 1
        if not ok:
            continue
        marks = () if owner == -1 else (owner,)
        dark = tuple('dead' if mode == 'pin' and i not in marks else mode
                     for i, mode in enumerate(flags))
        check_row(probe(dark, old, all_sites, 1), True)
        contracted = probe(flags, old, marks, 1)
        check_row(contracted, True)
        stats['erased'] += 1
        stats['contracted'] += 1
        if old != H and flags.count('pin') == 1:
            check_row(probe(flags, old, (), 1), False)
            stats['lost only mark'] += 1
        if len(good) < 9:
            good.append(contracted)

    # Require two different sources at once. Deleting either loses a row.
    for keep in [(), (1,), (3,), (1, 3), all_sites]:
        check_row(probe(('relay',)*n, T, keep, 0), True)
        for source in (1, 3):
            flags = tuple('pin' if i == source else 'relay' for i in range(n))
            check_row(probe(flags, B, keep, 1), source in keep)
        stats['joint checks'] += 3
    for i in range(0, len(good), 3):
        assert normal(pack(good[i:i+3])) == normal(J)
    print('nested', dict(stats), 'and', len(good)//3, 'positive products')


def obstruction():
    for old, new in product(range(5, 9), repeat=2):
        assert lifts(words(old), words(new)) == (old == new)
    print('three-track comparison still fails for all 12 unequal sizes 5..8')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    open_expression()
    tables_check()
    outside()
    nested()
    obstruction()
