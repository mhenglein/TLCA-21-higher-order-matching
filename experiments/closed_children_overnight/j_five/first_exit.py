"""Double call with the outer vector. See first_exit.md, Python 3.9+."""
from collections import Counter
from functools import lru_cache

from arm_tags import (A, CT, FAMILY, HIDDEN, MAIN, ST, TURN, YT, actual,
                      apply, failed)
from asymmetric import D, H, INDEX, L, R, VALUES, callbacks, get
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import read
from support import check_row

PATH, EXIT, LATE = 'path', 'exit', 'late'
TRIALS = tuple(s for s in FAMILY if s != TURN) + (A, HIDDEN, ('A', R, L))


def double(widths, y, main, side):
    """side(a,j) is the copy to use at slot a, selected arm j."""
    slots = [arrow(*([o]*(n+1))) for n in widths]

    def outer(*big):
        def inner(*small):
            def mix(a, n):
                def at(*z):
                    def option(j, l):
                        return z[j] if j == l else side(a, j)(*big)
                    return big[a](*(small[a](*(option(j, l) for l in range(n)))
                                    for j in range(n)))
                return lam([o]*n, at)
            return main(*(mix(a, n) for a, n in enumerate(widths)))
        return y(lam(slots, inner))
    return y(lam(slots, outer))


def below(a, b):
    return all(x == D or x == u for x, u in zip(a, b))


def path_test(key, wins, values, index):
    t, d = key
    quiet = [a for a in values if H not in a and t & index[a]]
    options = [a for a in quiet if not any(b != a and below(b, a) for b in quiet)]
    # Trim before or after checking. Below we check the implication itself.
    paths = []
    for q in options:
        if not wins(d, q):
            continue
        def live(i):
            return d & index[q[:i]+(H,)+q[i+1:]]
        early = tuple(v if v and live(i) else D for i, v in enumerate(q))
        # Stops that match the preceding projections. The candidate assignment
        # can put any values after the first stop.
        stops = 0
        for k, v in enumerate(early):
            if v:
                for a in values:
                    if a[k] == H and d & index[a] and below(a[:k]+(D,)+a[k+1:], early):
                        stops |= sum(index[z] for z in values if below(a, z))
        def endpoint(r):
            return sum(index[a] for a in values if below(r, a))
        core = (stops | endpoint(q), stops)
        front = stops | endpoint(early)
        paths.append((q, early, core, front))
    assert len(paths) == 1, (key, options, paths)
    return paths[0]


@lru_cache(None)
def classify(spec, key):
    def wins(d, q):
        return not any(d & y == d and get(x, q) for x, y in failed(spec))
    q, early, core, front = path_test(key, wins, VALUES, INDEX)
    assert core in callbacks(True) and (front, front) in callbacks(False)
    hit, head = apply(spec, core), apply(spec, (front, front))
    if hit:
        assert head
        return PATH, MAIN
    if head:
        return LATE, None
    assert early[0] == q[0] and q[0] in (L, R)
    return EXIT, (0, q[0]-2)


def row(spec, term, inside, mode):
    def run(b, g, p):
        y = actual(spec, b)
        c = lam(ST, lambda *a: term(b, g, p, *a))
        d = lam(ST, lambda *a: term(b, lam([S], lambda _: b), p, *a))
        if mode == 'original':
            return y(c)
        return double((2, 1, 1), y, c if mode in ('all', MAIN) else d,
                      lambda a, j: c if mode in ('all', (a, j)) else d)
    return read(run, int(inside))


def matrix():
    count = Counter()
    for spec in (*TRIALS, TURN):
        for inside in (True, False):
            for key, term in callbacks(not inside).items():
                ok = bool(apply(spec, key))
                check_row(row(spec, term, inside, 'original'), ok)
                category, source = 'miss', 'all'
                if ok and inside:
                    category = 'inside'
                elif ok:
                    category, source = classify(spec, key)
                    assert category != LATE or spec == TURN
                count[category, spec == TURN] += 1
                if category == EXIT:
                    check_row(row(spec, term, inside, MAIN), False)
                    check_row(row(spec, term, inside, (0, 1-source[1])), False)
                if category in (EXIT, PATH):
                    check_row(row(spec, term, inside, source), True)
                check_row(row(spec, term, inside, 'all'), ok and category != LATE)
    assert len(TRIALS) == 26
    assert [count[k, False] for k in ('miss', PATH, EXIT, LATE, 'inside')] == [
        11092, 1094, 130, 0, 528]
    assert [count[k, True] for k in ('miss', PATH, EXIT, LATE, 'inside')] == [
        439, 21, 10, 5, 19]
    print('matrix', len(TRIALS), count)

def small_catalogue():
    from catalogue import catalogue, moves
    from rows import ALL, N, PAIRS, at
    count, hits = Counter(), Counter()
    idx = {a: at(*a) for a in PAIRS}
    for table, inside, _ in catalogue():
        yes = frozenset(t for t in table if table[t])
        classes = set()
        for t in yes:
            def wins(d, q):
                return not any(not ok and v & idx[q] and (v >> N) & d == d
                               for v, ok in table.items())
            q, early, core, front = path_test((t & ALL, t >> N), wins, PAIRS, idx)
            hit = table[core[0] | core[1] << N]
            head = inside[front]
            assert not hit or head
            kind = PATH if hit else LATE if head else EXIT
            # The one-path test is equivalent to a suitable move in this table.
            compatible = any(all(not (a[0] >= L and b[0] >= L and a[0] != b[0])
                                 for b in pins)
                             for a, pins in moves(yes, t))
            assert bool(hit) == compatible
            if kind == EXIT:
                assert q[0] >= L and early[0] == q[0]
            hits[kind] += 1
            classes.add(kind)
        count[tuple(sorted(classes))] += 1
    assert count == {(PATH,): 115, (EXIT, PATH): 136, (EXIT, LATE, PATH): 34}
    assert hits == {PATH: 3432, EXIT: 680, LATE: 68}
    print('small tables', count, hits)


def example(widths, spec, label, wrong=False, original=False):
    """Allow a longer arm after g. The new slots are read under g too."""
    types = [arrow(*([o]*(n+1))) for n in widths]
    big_c = arrow(*types, o)
    big_y = arrow(big_c, o)
    def run(b, g):
        def view(v, s):
            return lam([o]*s, lambda *z: v(z[0]))
        def supply(c):
            def inject(f, r, t):
                a = lam([o]*widths[0], lambda *z: f(z[0], z[-1]))
                return c(a, view(r, widths[1]), view(t, widths[2]),
                         *(view(I, s) for s in widths[3:]))
            return actual(spec, b)(lam(ST, inject))
        y = lam([big_c], supply)
        assert y.ty == big_y and order(big_y) == 4

        def answer(head):
            def body(f, r, t, *rest):
                def first(v, i, z):
                    return v(z, *([b]*(widths[i]-1)))
                def under(x):
                    for j, a in enumerate(rest, 3):
                        x = first(a, j, x)
                    return first(t if spec == A else r, 2 if spec == A else 1, x)
                left = first(r, 1, first(t, 2, b))
                return f(left, *([b]*(widths[0]-2)), head(lam([o], under)))
            return lam(types, body)
        c = answer(g)
        dead = answer(lam([S], lambda _: b))
        if original:
            return y(c)
        src = (0, widths[0]-1) if label else MAIN
        if wrong:
            src = (0, 0)
        return double(widths, y, c if src == MAIN else dead,
                      lambda a, j: c if (a, j) == src else dead)
    return lam([o, G], run)


def products():
    total = 0
    assert (order(CT), order(YT), order(J.ty)) == (3, 4, 4)
    witness = lam([YT, CT], lambda y, c: double(
        (2, 1, 1), y, c, lambda a, j: c))
    assert order(witness.ty) == 5
    for widths in [(2, 1, 1), (3, 4, 2), (4, 2, 3, 2, 2, 2, 2)]:
        good = []
        for spec in (A, HIDDEN):
            for original, label, wrong in [
                    (True, False, False), (False, True, False),
                    (False, False, False), (False, True, True)]:
                trial = example(widths, spec, label, wrong, original)
                expected = original or (label and not wrong)
                check_row(trial, expected)
                total += 1
                if not original and expected:
                    good.append(trial)
        assert normal(pack(good)) == normal(J)
        assert normal(pack(good + [trial])) != normal(J)
    print(total, 'typed controls, 3 positive and 3 negative products')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    small_catalogue()
    matrix()
    products()
