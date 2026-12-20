"""Exact fixed-chain cut costs for the worked example in section 23.1.

Use every sufficient menu and keep every written slot. No search for
terms, column compression, bypass rule or ranking heuristic in costs().
Compare separately with bounded_returns.run, which can change the term.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from basis_five import ERASE, LABELS, LONG, P, Q, REPS, SHIFT, Y, Z, request, support, words
from bounded_returns import G, I, K, b, o, p, run

# Current h classes passing each test. F tests at K p after shifting.
PASS = ({'-': 'dertg', 'D': 'e', 'I': 'etg', 'F': 'rt'},
        {'-': 'dert', 'D': 'e', 'I': 'et', 'F': 'ert'})
YES = ({'O': '', 'C': 'dertg', 'D': 'e', 'W': 'ert', 'T': 'etg', 'U': 'et', 'V': 'rt'},
       {'O': '', 'C': 'dert', 'D': 'e', 'W': 'ert', 'T': 'et'})


def check_tables():
    from basis_five import hits
    for w, table in enumerate(YES):
        for test, u, v in [('D', K(b), w), ('I', I, w), ('F', K(p), 1)]:
            assert {c for c, h in REPS[w][G].items() if hits(h(u), v)} == set(PASS[w][test])
        for name, y in REPS[w][Y].items():
            assert {c for c, h in REPS[w][G].items() if hits(y(h), w)} == set(table[name])


@lru_cache(None)
def choices(a, r):
    w, y, z, slots = r
    if a in ('z', 'b'):
        return ((),) if a == 'z' and z else ()
    if a != 'y':
        return {'D': (), 'F': ((),), 'I': ((r,),)}[slots[a]]
    out = []
    for quiet, fresh in product('-DI', (False, True)):
        if quiet == '-' and y == ERASE[y]:
            continue
        allowed = set(PASS[w][quiet])
        if fresh:
            allowed &= set(PASS[w]['F'])
        if allowed <= set(YES[w][y]):
            moves = []
            if quiet != '-':
                moves.append((w, y, z, slots+quiet))
            if fresh:
                moves.append((1, SHIFT[y], 0, slots.replace('F', 'D')+'F'))
            out.append(tuple(moves))
    return tuple(out)


def minimal(vectors):
    return {x for x in vectors if not any(
        x != y and all(i <= j for i, j in zip(y, x)) for y in vectors)}


@lru_cache(None)
def profiles(word, rows):
    """Local counts at successive written nodes for one original index."""
    if not word:
        assert not rows
        return {()}
    # A local source cannot return through a suffix with no occurrence
    # of its name. This check also bounds the sweep on ignored binders.
    if any('F' in slots and slots.index('F') not in word for _, _, _, slots in rows):
        return set()
    n = sum('F' in slots for _, _, _, slots in rows)
    out = set()
    for menus in product(*(choices(word[0], r) for r in rows)):
        child = frozenset(r for menu in menus for r in menu)
        out.update((n,) + v for v in profiles(word[1:], child))
    return minimal(out)


def costs(word, keys):
    """A chain cut takes at most one node. Add vectors across indices."""
    result = {(0,)*len(word)}
    for w, y, z in sorted(set(keys)):
        options = set()
        # Choose one active coordinate. An entirely dark row is impossible.
        for u, a in [(y, 0), (ERASE[y], z)]:
            if u != ERASE[u] or a:
                options |= profiles(word, frozenset([(w, u, a, '')]))
        result = minimal({tuple(i+j for i, j in zip(x, t))
                          for x in result for t in options})
    return result


def peak(word, keys):
    return min(map(max, costs(word, keys)), default=None)


def example(spare):
    s = support(Q)
    counts = Counter()
    for d in range(1, 6):
        for word in words(d, spare):
            # Each singleton tests the operational rules against typed support.
            assert {k for k in LABELS if costs(word, [k])} == support(word)
            n = peak(word, s)
            if n is not None:
                counts[d, n] += 1
                assert n >= 5 and (d >= 5 or n >= 7)
    assert counts == {(3, 7): 1, (4, 7): 2, (5, 5): 1, (5, 7): 4}
    assert peak(Z, support(Z)) == peak(P, support(P)) == 0
    assert peak(Q, s) == 7 and peak(LONG, s) == 5
    assert costs(LONG, s) == {(0, 5+i, 0, 3-i, 0) for i in range(3)}
    for word, k in [(P, 0), (Z, 0), (Q, 4), (Q, 5)]:
        rows = [request(key) for key in sorted(support(word))]
        r = run([Y, o], rows, k, pure=not spare)
        if k == 4:
            assert r.status == 'EMPTY_AT_CAP'
        else:
            assert (r.status, r.minimum) == ('FOUND', k)
    return sorted(counts.items())


if __name__ == '__main__':
    check_tables()
    for spare in (False, True):
        print('spare', spare, '(depth, peak) counts on the 13 requests', example(spare))
    print('short', sorted(costs(Q, support(Q))), 'long', sorted(costs(LONG, support(Q))))
