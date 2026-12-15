"""Independent three-level check of C217 on the dead three-colour board."""
from itertools import product


def rows():
    colours = range(3)
    pairs = tuple(product(colours, repeat=2))
    full = frozenset(colours)
    yield "close", full, "shut"
    yield "hit", full, "fix"
    yield "hit", frozenset(), "fix"
    for _ in (False, True):
        yield "hit", {0}, "shut"  # no accepting states
    for spare, _ in pairs:
        yield "hit", {spare}, "fix"  # singleton on the diagonal
    for c in colours:
        yield "guard", {c}, "fix"  # complement factor is one
        for spare, _ in pairs:
            # The two nested probes have disjoint supports for this register.
            yield "guard", {c} if c == spare else full - {c}, "fix"


def misses(use_stop):
    errors = []
    score = 2
    for i, (kind, slots, stop) in reversed(tuple(enumerate(rows()))):
        shut = use_stop(slots) and stop == "shut"

        def step(tail):
            mark = 1 if shut or kind != "close" else 2
            value = 1 if shut and kind == "hit" else tail
            return min(3, mark * mark * value)

        if step(2) != 2:
            errors.append(i)
        score = step(score)
    return sorted(errors), score


if __name__ == "__main__":
    assert len(list(rows())) == 44
    for name, term, expected in (
        ("identity", lambda s: False, ([0], 3)),
        ("stop", lambda s: True, ([3, 4], 1)),
        ("branch", lambda s: 1 in s, ([], 2)),
    ):
        result = misses(term)
        assert result == expected, result
        print(name, "missed rows and packed score", result)
    assert 2 * 1**2 == 2 and 2 * 2**2 == 8
