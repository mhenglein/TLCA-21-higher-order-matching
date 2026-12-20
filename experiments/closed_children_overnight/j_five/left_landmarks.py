"""A chain of delayed hits for left supplies. Python 3.9+.

Construct the sharp family for each number of rows at which the
maximum increases beyond m!. Build actual simply typed supplies over
b and g. Right arguments are unused in all supplied slot functions.
"""
from itertools import permutations
from math import factorial

from bounded_returns import I, P, arrow, b, fst, g, lam, o, order, validate
from least_tables import observe
from prefix_boundary import tree
from prefix_three import source
from prefix_orders import chain
from uniform import const


def is_prefix(u, v):
    return v[:len(u)] == u


def extension(m, word):
    return word + (min(set(range(m))-set(word)),)


def at_size(m, q):
    p = factorial(m)
    return min(q, target(m), p + max(0, q-p-1)//2)


def target(m):
    return sum(factorial(m)//factorial(j) for j in range(0, m, 2))


def landmarks(m):
    """Nonempty words having the parity of m, short of the last level."""
    assert m >= 3
    return [w for k in range(2-m%2, m-1, 2) for w in permutations(range(m), k)]


def layout(m, n):
    assert 1 <= n <= target(m)-factorial(m)
    starts = landmarks(m)[:n]
    # The closing prefix starts differently from the previous two.
    ban = {v[0] for v in starts[-2:]}
    j = min(set(range(m))-ban)
    w = (j,) + tuple(i for i in range(m) if i != j)[:m-3]
    d = w + (max(set(range(m))-set(w)),)
    assert all(extension(m, v) != d for v in starts)
    starts.append(d)
    rest = [v for v in permutations(range(m)) if v != extension(m, d)]
    dlen = len(starts) + len(rest)
    assert dlen == factorial(m)+n
    times = []
    path = []
    for i, v in enumerate(starts):
        if i:
            assert not is_prefix(starts[i-1], v)
        if i >= 2:
            assert not is_prefix(starts[i-2], v)
        times.append(v)
        path.extend((i, j) for j in v)
        if i:
            u = extension(m, starts[i-1])
            times.append(u)
            path.append((i-1, u[-1]))
    for i, v in enumerate(rest, len(starts)):
        times.append(v)
        path.extend((i, j) for j in v)
    times.append(extension(m, d))
    path.append((len(starts)-1, times[-1][-1]))
    assert len(set(times)) == len(times)
    return starts, times, path


def indicator(m, hit, miss=None):
    """A successful isolated prefix, with optional competing miss."""
    def body(c):
        def emit(word):
            if word == hit:
                return g(I)
            if word == miss:
                return b
            if not any(v and is_prefix(word, v) for v in (hit, miss)):
                return c(*([fst]*m))
            return c(*(fst if i in word else const(emit(word+(i,)))
                       for i in range(m)))
        return emit(())
    return lam([arrow(*([P]*m), o)], body)


def delayed(m, v, prev=(), stop=None):
    """v first. Under the observer ask for its selected next letter.
    At the previous start, skip its selected next letter without restarting.
    The stop condition implements one additional precedence constraint.
    """
    def body(c):
        def emit(w):
            if w == v:
                j = extension(m, v)[-1]
                def inside(z):
                    return c(*(fst if i in v else const(z if i == j else b)
                               for i in range(m)))
                return g(lam([o], inside))
            if w == stop or (stop == 'full' and len(w) == m):
                return b
            if prev and w == prev:
                seen = extension(m, prev)
                alt = b if stop is not None else c(*([fst]*m))
                return c(*(fst if i in seen else const(alt)
                           for i in range(m)))
            return c(*(fst if i in w else const(emit(w+(i,))) for i in range(m)))
        return emit(())
    y = lam([arrow(*([P]*m), o)], body)
    validate(y, {b, g})
    return y


def family(m, n):
    starts, times, path = layout(m, n)
    end = extension(m, starts[-1])
    rows = []
    for i, v in enumerate(starts):
        stop = None if i == n else 'full' if i+1 == n else starts[i+2]
        rows.append(delayed(m, v, starts[i-1] if i else (), stop))
    for i, v in enumerate(starts):
        block = starts[1] if not i else extension(m, starts[i-1])
        assert not is_prefix(v, block) and not is_prefix(block, v)
        rows.append(indicator(m, v, block))
    rows.extend(indicator(m, v, end) for v in permutations(range(m)) if v != end)
    assert len(rows) == factorial(m)+2*n+1
    return path, rows


def check_layout(m, n):
    calls = factorial(m)+n
    size = factorial(m)+2*n+1
    assert at_size(m, size) == calls == at_size(m, size+1)
    assert at_size(m, size-1) == calls-1
    v, events, path = layout(m, n)
    blocks = [()]*calls
    first = {}
    for i, (r, letter) in enumerate(path):
        assert letter not in blocks[r]
        blocks[r] += (letter,)
        first.setdefault(blocks[r], (i, r))
    assert sorted(events, key=first.get) == events
    assert len(blocks) == len(set(blocks)) and len(events) == size
    assert all(first[u][1] == first[extension(m, u)][1] == r for r, u in enumerate(v))
    assert blocks == [extension(m, u) for u in v] + events[2*len(v)-1:-1]
    assert first[v[-1]][0] < first[extension(m, v[-2])][0]
    assert len({first[u][1] for u in permutations(range(m))}) == factorial(m)


def checks(m, n):
    calls = factorial(m)+n
    path, ys = family(m, n)
    term = chain(m, calls, path)
    assert order(term.ty) == 5
    written = tree(path)
    expected = list(range(n+1)) + list(range(calls))
    for i, y in enumerate(ys):
        assert order(y.ty) == 4 and observe(term(y, b), 0)
        # Repeat with distinct written observers on the largest list.
        if calls == target(m):
            assert source(m, calls, written, y) == expected[i]
    # Reverse just a single required binder comparison, with all
    # positions on the path unchanged.
    def reverse(i, j):
        alt = tuple((j if r == i else i if r == j else r, a) for r, a in path)
        assert not observe(chain(m, calls, alt)(ys[i], b), 0)
    for i in range(n):
        reverse(i, i+1)
    for i in range(n+1, calls):
        reverse(n, i)
    return len(ys), calls-1, len(ys) if calls == target(m) else 0


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    assert [target(m) for m in range(1, 6)] == [1, 2, 9, 36, 185]
    for m in range(3, 7):
        pairs = range(1, target(m)-factorial(m)+1)
        for n in pairs:
            check_layout(m, n)
        print('positions:', m, 'slots,', len(pairs), 'sizes, maximum', target(m))
        if m <= 4:
            results = [checks(m, n) for n in pairs]
            hits, wrong, sources = map(sum, zip(*results))
            print('typed:', hits, 'hits,', wrong, 'failed swaps,', sources, 'sources')
    print('PASS: explicit lists only, minimality uses the proof')


if __name__ == '__main__':
    main()
