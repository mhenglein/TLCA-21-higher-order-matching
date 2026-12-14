"""Small independent calculations for six-rows.md. Python 3, no packages.

Represent the four ground cells by 0..3. A unary table lists the
images of the four cells. These checks complement the Lean proof.
"""
from itertools import product
from random import Random

A, GOAL, MISS, BARE = CELLS = tuple(range(4))
ID = CELLS
F = (GOAL, MISS, MISS, MISS)
GATE, CLEAN, START, END, PLUS, MINUS = ROWS = range(6)


def play(word, xs, z):
    for i in reversed(word):
        z = xs[i][z]
    return z


def run(row, word, xs, z):
    if row == GATE:
        return MISS
    if row == MINUS:
        word = word[::-1]
    v = play(word, xs, F[z] if row == END else z)
    return F[v] if row == START else v


def check(word, order):
    """Execute the actual higher-type operator composition."""
    n = len(order)
    probes = [(i, None) for i in order] + list(zip(order, order[1:]))
    assert len(probes) == 2*n-1
    f = F
    for i, j in reversed(probes):
        xs = [ID]*n
        xs[i] = f
        values = []
        for z in CELLS:
            if j is not None:
                xs[j] = (z,)*4
            values.append(play(word, xs, z))
        f = tuple(values)
    return f[A]


def check_small():
    words = 0
    for n in range(2, 6):
        order = tuple(range(n))
        xs = (ID,)*n
        for row in ROWS:
            z = A
            if row == PLUS:
                z = check(order, order)
            v = run(row, order, xs, z)
            h = (A, F[v], v, v, v, check(order[::-1], order[::-1]))[row]
            assert h == (A if row == GATE else GOAL)
        for length in range(n+2):
            for w in product(order, repeat=length):
                words += 1
                for target in (order, order[::-1]):
                    assert (check(w, target) == GOAL) == (w == target)
        # All possible splits of a successful forward word into a prefix,
        # n-1 (possibly empty) blocks and a tail.
        for cuts in product(range(n+1), repeat=n):
            if cuts != tuple(sorted(cuts)):
                continue
            blocks = [order[i:j] for i, j in zip(cuts, cuts[1:])]
            other = order[:cuts[0]] + sum(reversed(blocks), ()) + order[cuts[-1]:]
            assert other != order[::-1]
    return words


def cuts(row, xs, z):
    if row == END:
        z = F[z]
    values = [z]
    for f in (xs if row == MINUS else reversed(xs)):
        values.append(f[values[-1]])
    return values if row == MINUS else values[::-1]


def check_shorten(data):
    n = len(data[0][1])
    seen = {}
    for t, vector in enumerate(zip(*(cuts(*args) for args in data))):
        if vector in seen:
            s = seen[vector]
            break
        seen[vector] = t
    else:
        return None
    order = tuple(range(n))
    for r, xs, z in data:
        short = xs[:s] + xs[t:] + [ID]*(t-s-1)
        assert run(r, order, xs, z) == run(r, order[:-1], short, z)
    return s, t


def counter(k, n):
    """A raw table visiting all 4^k cut states before repeating."""
    def digit(i, j):
        return i // (4**j) % 4

    for j in range(k):
        rev = j % 2
        xs = [(digit(i+rev, j),)*4 for i in range(n)]
        yield (MINUS if rev else PLUS), xs, digit(0 if rev else n, j)


def check_large():
    k = 6
    n = 4**k
    assert check_shorten(list(counter(k, n-1))) is None
    assert check_shorten(list(counter(k, n))) == (0, n)
    rng = Random(21)
    raw = list(product(CELLS, repeat=4))
    for trial in range(12):
        data = [(r if trial == 0 else rng.choice(ROWS),
                 rng.choices(raw, k=n), rng.choice(CELLS)) for r in ROWS]
        assert check_shorten(data) is not None
    print(f"Mixed raw tables passed at k={k}, n={n}. The counter first repeats at {n}.")


if __name__ == "__main__":
    print(f"Both orders passed on {check_small()} words. Checked all forward splits for n=2..5.")
    check_large()
