"""Check dependent closed supplies and a change of retained name.

A register is a word, at type (o -> o) -> (o -> o) -> o -> o.
The two calls to a child get different closed words. The score counts
a prefix before a reset, sums or multiplies. All are pure operations.
"""
from itertools import product
from random import Random


def profile(word):
    """Probe each previously unseen letter with a constant and the others with id."""
    seen = ""
    while True:
        result = "!"
        for c in reversed(word):
            if c not in seen:
                result = c
        if result == "!":
            return seen
        seen += result


def test(word, letter):
    # Interpret the other letter as a constant returning the current endpoint.
    return len(word) - len(word.lstrip(letter))


def supply(a, b):
    return ((a + b, b), (b, a.translate(str.maketrans("ab", "ba"))))


def combine(op, left, right):
    if op == 0:
        return left + right
    if op == 1:
        return left * right
    if op == 2:
        return left
    return right


def value(plan, flags, env, n=0):
    """Full history, with a separate keep/shorten bit at each use."""
    i, j, op = plan[n]
    a, b = [env[k] if flags[n][u] else "".join(dict.fromkeys(env[k]))
            for u, k in enumerate((i, j))]
    if n + 1 == len(plan):
        return combine(op, test(a, "a"), test(b, "b"))
    return combine(op, *(value(plan, flags, env + pair, n + 1) for pair in supply(a, b)))


def compile_cuts(plan, rows):
    # Try shortening the references in the subtree, never restoring any.
    flags = [(True, True)] * len(plan)

    def score(trial):
        return sum(value(plan, trial, row) for row in rows)

    if score(flags) != 2:
        return None
    retained = []
    for n in range(len(plan)):
        before = 2 * (n + 1)
        for keep in range(-1, before):
            trial = flags[:n] + [
                tuple(old and (k >= before or k == keep)
                      for old, k in zip(bits, node[:2]))
                for node, bits in zip(plan[n:], flags[n:])]
            if score(trial) == 2:
                flags = trial
                retained.append(keep)
                break
        else:
            raise AssertionError((plan, rows, n))
    return retained


def compiled(plan, keep, new, old=None, choices=(), n=0):
    """Forward evaluation. Earlier raw words are inaccessible except for old."""
    seen = choices + tuple(map(profile, new))
    k = keep[n]
    if k == -1:
        saved = None
    elif k >= len(choices):
        saved = (k, new[k - len(choices)])
    else:
        assert old and old[0] == k
        saved = old
    i, j, op = plan[n]
    a, b = [saved[1] if key == k else seen[key] for key in (i, j)]
    if n + 1 == len(plan):
        return combine(op, test(a, "a"), test(b, "b"))
    return combine(op, *(compiled(plan, keep, pair, saved, seen, n + 1)
                         for pair in supply(a, b)))


def check(plan, rows):
    keep = compile_cuts(plan, rows)
    if keep is not None:
        assert sum(compiled(plan, keep, row) for row in rows) == 2
    return keep


if __name__ == "__main__":
    # Each step must forward the leading aa, even when its address changes.
    chain = [(0, 1, 2), (2, 1, 2), (4, 3, 2), (6, 0, 2)]
    assert check(chain, [("aa", "b")]) == [0, 2, 4, 6]
    rng = Random(215)
    words = ["".join(p) for length in range(4) for p in product("ab", repeat=length)]
    for word in words:
        assert profile(word) == "".join(dict.fromkeys(word))
    total = 2000
    accepted = changed = 0
    for _ in range(total):
        plan = [(rng.randrange(m), rng.randrange(m), rng.randrange(4)) for m in (2, 4, 6, 8)]
        rows = [(rng.choice(words), rng.choice(words)) for _ in range(2)]
        selection = check(plan, rows)
        if selection is not None:
            accepted += 1
            changed += len(set(selection) - {-1}) > 1
    assert changed > 0
    print("chain", [0, 2, 4, 6], "plans", total, "scoring two", accepted,
          "changing retained names", changed)
