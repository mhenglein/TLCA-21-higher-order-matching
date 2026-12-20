"""Section 16. Graph descent and one name on both sides of a separator.

These bounded tests examine the order and graph rules after an activation.
They do not construct a history supplying an arbitrary display.
Run with Python 3.9+ and assertions enabled.
"""
from collections import Counter
from itertools import product


def reach(graph, start):
    found = {start}
    while True:
        more = found | {v for u, v in graph if u in found}
        if more == found:
            return found
        found = more


def rank(n, graph, start):
    return (n*n-len(graph))*n + len(reach(graph, start))


def graphs(stats):
    labels = range(3)
    edges = tuple(product(labels, repeat=2))
    for state in product(range(3), repeat=len(edges)):
        # 0 absent, 1 new, 2 inherited.
        old = {e for e, a in zip(edges, state) if a == 2}
        now = {e for e, a in zip(edges, state) if a}
        before = [rank(3, old, t) for t in labels]
        after = [rank(3, now, d) for d in labels]
        paths = [reach(now, d) for d in labels]
        for t, c, d in product(labels, repeat=3):
            if (t, c) not in now or (c, d) not in now or t in paths[d]:
                continue
            assert d in paths[t] and paths[d] < paths[t]
            assert before[t] > after[d]
            stats["unchanged" if now == old else "growth"] += 1
    # If an unrelated label can be used, being outside the component
    # of t does not by itself make the height go down.
    bad = {(0, 0), (1, 2)}
    assert 0 not in reach(bad, 1) and 1 not in reach(bad, 0)
    assert rank(3, bad, 1) > rank(3, bad, 0)


def multiple_gaps(stats):
    # The original site is a common key. Each reader of the name there
    # gets its first reading in gap 0, 1 or 2. An external reading in
    # this slot lies at a *different* key, on the left or the right.
    # None means absent. Use distinct supports for the separate children.
    # If all readers see the name here, assume a nonreturning label.
    for n in range(2, 6):
        for row in product((0, 1, 2, "L", "R", None), repeat=n):
            groups = sorted({g for g in row if isinstance(g, int)})
            if len(groups) < 2:
                continue
            # Physical copies for the occupied gaps. At an unwanted
            # earlier-gap reading the old left part has been displayed.
            # At a later one the following separator has been restored
            # before that reading, with the right part in its subdivisions.
            keys = {g: 10*(i+1) for i, g in enumerate(groups)}
            shadow = max(keys.values())+4
            outside = {"L": 0, "R": shadow+2, None: None}
            for h in row:
                if h is None:
                    continue
                on_site = h in keys
                winner = keys[h] if on_site else outside[h]
                readings = [shadow if on_site else winner]
                for g in groups:
                    if on_site and h == g:
                        other = keys[g]
                    elif h == "L" or (on_site and h < g):
                        other = keys[g]-1
                        assert winner < other < keys[g]
                    else:
                        other = shadow+3
                        assert keys[g] < winner < other
                    readings.append(other)
                assert min(readings) == winner
                if on_site and h != groups[0]:
                    # Without replacing the right part the later unwanted
                    # copy could be immediately after the earlier key.
                    assert keys[groups[0]]+1 < winner
                    stats["would_lose_without_restoration"] += 1
                if on_site and h != groups[-1]:
                    # The upper shadow alone is too late. The other selected
                    # child, not the shadow, must win in the earlier gap.
                    assert winner < keys[groups[-1]] < shadow
                    stats["needs_earlier_child"] += 1
            stats["multi_gap_patterns"] += 1


def portions(stats):
    # The old demands have rank 0 within each outside region. Use a new
    # portion per region and per proof, in reverse order of use. An edge
    # can change or drop the outside reading. Compare *at the source*
    # of each edge, not at a fixed sibling throughout the path.
    for path in product((None, "L", "R", "S"), repeat=4):
        current = None if path[0] is None else (path[0], 4)
        for stage, (start, end) in enumerate(zip(path, path[1:]), 1):
            if start is None:
                assert current is None
            else:
                assert current[0] == start and 0 < 4-stage < current[1]
                stats["corrections"] += 1
            if start is not None and end is not None and start != end:
                stats["changed_region"] += 1
            current = None if end is None else (end, 4-stage)
    # A minimum may have full support without occupying a single key.
    points = ((1, None), (None, 2))
    combined = tuple(min(x for x in pair if x is not None) for pair in zip(*points))
    assert combined == (1, 2) and len(set(combined)) != 1


if __name__ == "__main__":
    counts = Counter()
    graphs(counts)
    multiple_gaps(counts)
    portions(counts)
    print(dict(sorted(counts.items())))
