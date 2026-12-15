"""First order markers under a binder. Bare order-five checker for a word."""
from itertools import product


def identity(x):
    return x


def constant(v):
    return lambda _: v


def succ(x):
    return lambda: (1, x)


def value(x):
    """Ground terms are delayed steps ending at None. Read the unary count."""
    n = 0
    while x is not None:
        delta, x = x()
        n += delta
    return n


def pop(k):
    """Result type D -> D -> D -> D. The child receives one extra D."""
    def run(g, d, s, x):
        def before(y):
            return lambda: (0, k(s, constant(y), constant(y), identity, y))

        def both(y):
            return lambda: (0, k(before, identity, constant(y), identity, y))

        rest = lambda: (0, k(identity, identity, identity, both, x))
        return k(g, identity, constant(d(rest)), identity, x)
    return run


def count(n, refs, step=pop):
    def build(history):
        if len(history) < n:
            return step(lambda p, *tail: build(history + (p,))(*tail))

        def end(g, d, s, x):
            v = d(s(x))
            for j in reversed(refs):
                v = history[j](v)
            return v
        return end

    return value(build(())(identity, identity, succ, None))


def expected(n, refs):
    result = 1
    for i in range(n):
        cut = refs.index(i + 1) if i + 1 in refs else len(refs)
        result *= refs.count(i) * refs[:cut].count(i)
    return result


def controls():
    assert count(2, (0, 0, 1)) == 4
    assert count(2, (0, 1, 0)) == 2
    assert count(2, (1, 0)) == 0
    assert count(2, (0,)) == 0
    assert count(0, ()) == 1
    assert count(2, (0, 1)) == 1
    checked = 0
    hits = []
    for n in range(5):
        for length in range(6):
            for refs in product(range(n), repeat=length):
                score = count(n, refs)
                assert score == expected(n, refs), (n, refs, score)
                assert (score == 1) == (refs == tuple(range(n)))
                checked += 1
                if score == 1:
                    hits.append(refs)
    print("word checker", checked, "hits", hits)


if __name__ == "__main__":
    controls()
