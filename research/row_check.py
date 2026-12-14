"""Finite checks for the two minima in paper §§95–97. Run with Python 3.

At all identities, a successful long word has a unary prefix, F, a unary
suffix and d. Compute the closure of both words, without a word-length
cutoff, on the five unary actions relevant to d and F d. This checks the
word argument for small n. The reduction to words is a paper proof.
"""
from functools import lru_cache
from itertools import product


def closure(seeds, actions):
    seen = set(seeds)
    work = list(seen)
    while work:
        word = work.pop()
        for act in actions:
            new = act(word)
            if new not in seen:
                seen.add(new)
                work.append(new)
    return seen


def minimum(positive, failures):
    """Fewest extra rows after the all-I test, which is necessary in §97."""
    cuts = set()
    while positive:
        bit = positive & -positive
        positive ^= bit
        excluded = sum(1 << i for i, profile in enumerate(failures) if not profile & bit)
        if excluded:
            cuts.add(excluded)
    # Keep a row only if no other single row can exclude a strict superset.
    cuts = [cut for cut in cuts if not any(cut != c and cut & c == cut for c in cuts)]

    @lru_cache(None)
    def cover(rest):
        if not rest:
            return 0
        witness = rest & -rest
        return 1 + min(cover(rest & ~cut) for cut in cuts if witness & cut)

    return 1 + cover((1 << len(failures)) - 1)


def check(n):
    # Inputs I, F, K_d, K_t, other. Outputs d, t, other.
    rows = list(product(range(5), repeat=n))
    size = len(rows)
    ones = (1 << size) - 1

    def action(i):
        keep, wrap, d, t = (sum(1 << j for j, row in enumerate(rows) if row[i] == k)
                            for k in range(4))

        def apply(value):
            low, high = value & ones, value >> size
            return (d | (keep & low)) | ((t | (keep & high) | (wrap & low)) << size)
        return apply

    actions = list(map(action, range(n)))
    suffixes = closure([ones], actions)
    words = closure([(v & ones) << size for v in suffixes], actions)
    r = b = ones << size
    for act in reversed(actions):
        r = act(act(r))
        b = act(b)

    def nested(word):
        # Fold h k = k (K_(k I)), from the innermost binder outwards.
        results = [2 if word >> j & 1 else 3 if word >> (j + size) & 1 else 4
                   for j in range(size)]
        for _ in range(n):
            results = [results[i + results[i]] for i in range(0, len(results), 5)]
        return results == [3]

    indices = [0] + [3 * 5**i for i in range(n)]
    required = sum(1 << (size + j) for j in indices)
    failures = []
    for word in words:
        assert word >> size & 1
        passes = word & required == required
        assert passes == nested(word)
        if not passes:
            failures.append(word)
    # Here b contains every success of every word that dominates r.
    stronger = [v for v in words if v & r == r]
    assert b in stronger and all(v & b == v for v in stronger)
    bounds = minimum(r, failures), minimum(b, failures)
    assert bounds == (n + 1, 2 + n // 2)
    print(f"n={n}  tuples={size}  word profiles={len(words)}  "
          f"failures={len(failures)}  minima={bounds}")


if __name__ == "__main__":
    for count in range(1, 5):
        check(count)
