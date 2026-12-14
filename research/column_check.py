"""Exhaust the Boolean tables in §122 and check the head choice in §130.

Encode a Boolean function by its truth table as an integer. Bit e is the
output on assignment e, whose bit j gives the value of variable j. The
ground and uncurried arrow terms in §122 give constants and projections.
"""
from itertools import combinations, product


def terms(n):
    return {0, (1 << (1 << n)) - 1} | {
        sum(((e >> j) & 1) << e for e in range(1 << n)) for j in range(n)
    }


def exceptions(m):
    """Non-term operations passing every renaming and variable test."""
    goal, body = terms(m + 1), terms(m)
    tests = []
    for rho in product(range(m), repeat=m + 1):
        # The last index names the variable for the freshly bound input.
        tests.append([sum(((e >> j) & 1) << i for i, j in enumerate(rho))
                      for e in range(1 << m)])

    def accepted(table):
        for test in tests:
            minor = sum(((table >> source) & 1) << e for e, source in enumerate(test))
            if minor not in body:
                return False
        return True

    return [t for t in range(1 << (1 << (m + 1))) if t not in goal and accepted(t)]


def coherent_choices(m):
    """All choices of variable heads coherent under any two identifications."""
    pairs = list(combinations(range(m), 2))
    choices = [{i} for i in range(m)]

    def compatible(p, x, q, y):
        if x & y:
            return True
        # Two passes suffice for paths formed by two edges.
        reached = set(x)
        for _ in range(2):
            for edge in (p, q):
                if reached.intersection(edge):
                    reached.update(edge)
        return bool(reached & y)

    def extend(heads):
        if len(heads) == len(pairs):
            yield heads
            return
        p = pairs[len(heads)]
        for x in [set(p)] + [s for s in choices if s.isdisjoint(p)]:
            if all(compatible(p, x, q, y) for q, y in zip(pairs, heads)):
                yield from extend(heads + [x])

    families = list(extend([]))
    common = [set.intersection(*heads) for heads in families]
    return len(common), sum(not s for s in common)


if __name__ == "__main__":
    for m in range(4):
        extra = exceptions(m)
        assert len(extra) == [1, 8, 5, 0][m]
        if m == 2:
            assert 232 in extra  # Majority.
        print(m, "variables,", len(extra), "extra tables", extra)
    for m in range(3, 8):
        total, missing = coherent_choices(m)
        assert (total, missing) == ((8, 5) if m == 3 else (m, 0))
        print(m, "names,", total, "coherent choices,", missing, "with no common head")
