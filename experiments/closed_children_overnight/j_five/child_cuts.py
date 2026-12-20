"""Two checks of the indexed rows and arity changes in sections 35 and 36.

Python 3.9+. Normalize actual terms. No general search, no assumption
that a failing callback trial also solves the other input rows.
"""
from itertools import product

from bounded_returns import (BEFORE, INSIDE, H, I, LOCAL, S, arrow, b,
                             compress, g, lam, normal, o, p, validate)
from graft_records import project, slot
from listed_weights import literal, normalize, records, request, weight, worst
from lists_prepare import check, replace
from sharp_returns import local


def column(s, j):
    # Retain this column since one of its two entries hits.
    return compress((s,), ((0, LOCAL, (H,)), (1, LOCAL, (2+j,))))


def arity_changes():
    total = changed = wrong = 0
    for s, t in product(range(1, 5), repeat=2):
        # A different receiving type would make this check meaningless.
        for i, j in product(range(s), range(t)):
            src, old = column(s, i)
            dst, new = column(t, j)
            assert src == dst and old == ((0, (i,)),) and new == ((0, (j,)),)
            if t > 1:
                two, _ = compress((t,), ((0, LOCAL, (H,)), (1, LOCAL, (2+j,)),
                                         (2, LOCAL, (2+(j+1) % t,))))
                one, _ = compress((1,), ((0, LOCAL, (H,)), (1, LOCAL, (2,)),
                                         (2, LOCAL, (2,))))
                assert two != one

            def route(x, k):
                return lam([o]*t, lambda *u: x(*(u[k] if a == i else b for a in range(s))))
            for level, pin in ((BEFORE, g(I)), (INSIDE, p)):
                for active in range(-1, t):
                    h = lam([slot(t)], lambda f: f(*(pin if a == active else b
                                                      for a in range(t))))
                    for hit in (False, True):
                        old_x = local(s, pin) if hit else project(s, i)
                        new_x = local(t, pin) if hit else project(t, j)
                        original = lam([o]*t, lambda *u: new_x(*u))
                        graft = route(old_x, j)
                        expected = hit or active == j
                        assert original.ty == graft.ty == slot(t)
                        check(h(original), level, expected)
                        check(h(graft), level, expected)
                        total += 1
                        changed += int(s != t)
                        if not hit and t > 1 and active == j:
                            check(h(route(old_x, (j+1) % t)), level, False)
                            wrong += 1
    print('eta arguments:', total, 'pairs,', changed, 'changed arity,',
          wrong, 'failed wrong-arm controls')


def callback(s, value):
    return lam([slot(s)], lambda f: f(*([value]*s)))


def erased_form(y, word, arities):
    # Erasing the previous source preserves the ordered prefix only.
    dark = replace(y, {p: b, g: lam([S], lambda _: b)})
    validate(dark, {b})
    # Distinguish prefixes by observations, even at the same support.
    identity = [callback(s, b) for s in arities]
    for i, s in enumerate(arities):
        probe = list(identity)
        probe[i] = lam([slot(s)], lambda _: p)
        check(dark(*probe), INSIDE, i in word)
        for j, t in enumerate(arities):
            if i == j:
                continue
            pair = list(probe)
            pair[j] = lam([slot(t)], lambda _: b)
            hit = i in word and (j not in word or word.index(i) < word.index(j))
            check(dark(*pair), INSIDE, hit)
    return normal(lam([o], lambda z: replace(dark, {b: z})))


def forced_pairs(arities):
    m = len(arities)
    data = sorted(records(m), key=weight, reverse=True)
    assert data[0] == ((), tuple(range(m)))
    answer = literal(arities, False)
    indexed, unindexed, seen, erasures = set(), set(), set(), {}
    trials = 0
    for a, item in enumerate(data):
        word, rest = item
        level, (y,) = request(arities, item)
        assert normalize(answer, (level, (y,)))
        dark = erased_form(y, word, arities)
        assert erasures.setdefault(word, dark) == dark
        passers = [callback(s, g(I) if level == BEFORE else p) for s in arities]
        check(y(*passers), level, True)
        losses = []
        for i, s in enumerate(arities):
            trial = list(passers)
            trial[i] = lam([slot(s)], lambda _: b)
            required = i in word or i in (rest or ())
            check(y(*trial), level, not required)
            trials += 1
            if required:
                losses.append(i)
            if level == BEFORE and required:
                # A countertrial even if a quiet projection is requested.
                quiet = lam([slot(s)], lambda f: g(lam([o], lambda v: f(*([v]*s)))))
                for j in range(s):
                    check(quiet(project(s, j)), BEFORE, True)
                trial[i] = quiet
                check(y(*trial), BEFORE, False)
                trials += 1
        # The dark form, level and constant-miss trials distinguish
        # all records. For inside words defer their first letter.
        key = level, dark, tuple(losses)
        assert key not in seen
        seen.add(key)
        if level == INSIDE and word:
            losses.remove(word[0])
        for i in losses:
            indexed.add((a, i))
            unindexed.add((dark, i))
        assert len(losses) == weight(item)
        assert len(indexed) == worst(m, a+1)
    assert len(set(erasures.values())) == len(erasures)
    assert worst(m, 0) == 0 and worst(m, len(data)+1) == len(indexed)
    if m >= 2:
        assert len(unindexed) < len(indexed)
    print(arities, len(data), 'prefixes,', trials, 'trials,', len(indexed),
          'indexed pairs,', len(unindexed), 'after forgetting indices')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for arities in ((1,), (1, 2), (1, 2, 3), (1, 2, 3, 1)):
        forced_pairs(arities)
    arity_changes()
