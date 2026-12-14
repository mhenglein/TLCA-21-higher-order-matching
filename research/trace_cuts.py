"""Small independent checks of trace order, gate splitting and mixing.

All the enumerations are finite. The last two use first-order selectors
and the dark operation. The Lean arguments have no such order limit.
"""

from itertools import combinations, product


def lists(xs):
    for n in range(1, 4):
        yield from combinations(xs, n)


def traces():
    alphabet = range(3)
    words = [w for n in range(5) for w in product(alphabet, repeat=n)]
    first = {w: tuple(dict.fromkeys(w)) for w in words}
    hits = {
        w: [next((j for j in w if mask & 1 << j), None) for mask in range(1, 8)]
        for w in words
    }
    total = ordered = 0
    for group in lists(words):
        total += 1
        starts = [first[w] for w in group]
        prefix = min(starts, key=len)
        ok = all(w[:len(prefix)] == prefix for w in starts)
        stops = zip(*(hits[w] for w in group))
        assert ok == all(None in row or len(set(row)) == 1 for row in stops)
        ordered += ok
    return total, ordered


def close(inputs, ops):
    """Least set of ground observations on these columns."""
    known = set(inputs)
    todo = list(known)
    while todo:
        x = todo.pop()
        for a in tuple(known):
            for u, v in ((a, x), (x, a)):
                for left, right in ops:
                    z = (u & left) | (v & right)
                    if z not in known:
                        known.add(z)
                        todo.append(z)
    return known


def column(entries):
    return tuple(sum(1 << j for j, x in enumerate(entries) if x == b) for b in (0, 1))


def selectors():
    # Entries 0, 1 select one of two inputs. 2 ignores both and returns dark.
    rows = tuple(product(range(3), repeat=2))
    checked = stable = 0
    for group in lists(rows):
        n = len(group)
        mask = (1 << n) - 1
        cols = tuple(zip(*group))
        ops = [column(xs + xs) for xs in cols]
        # Two observations per row, with opposite one-hot fillings of the holes.
        gates = close((0, mask, mask << n), ops)
        divides = any((x | (x >> n)) & mask == mask and 0 < x & mask < mask
                      for x in gates)
        assert divides == any(set(xs) == {0, 1} for xs in cols)
        # An independent read may choose any row. One copy for each distinct
        # supply suffices because the expressions can repeat variables.
        mixed = {column(xs + (x,)) for xs in cols for x in xs}
        trials = close((0, (1 << (n + 1)) - 1), mixed)
        # Bits 0 to n-1 are the diagonal trials. Bit n is the mixed one.
        assert divides == (mask in trials)
        checked += 1
        stable += not divides
    return checked, stable


def examples():
    def f(x):
        return "F" + x

    def identity(x):
        return x

    assert [g(h("a")) for g, h in ((f, identity), (identity, f))] == ["Fa", "Fa"]
    assert identity(identity("a")) == "a"
    # On the reentrant pair, exposing the final variable forces both
    # of the unary maps to be identities in the two-point model.
    for u, v in product(((0, 0), (0, 1)), repeat=2):
        assert u[v[1]] == v[u[1]]


if __name__ == "__main__":
    print("word lists and ordered lists", traces())
    print("selector lists and lists closed under mixing", selectors())
    examples()
