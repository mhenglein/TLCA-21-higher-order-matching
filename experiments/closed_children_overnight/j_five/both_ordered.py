"""Ordered tags followed by (B6), Section 23.3. Python 3.9+.

Check the construction by typed normalization. Compare the stated
scan rule with the literal terms also on altered tags and small trees.
The lower bound for arbitrary trees is an ordinary proof in the paper.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial
from random import Random

from both_six import B6, SIX
from bounded_returns import P, arrow, b, g, lam, o, order, validate
from lists_prepare import check
from prefix_equation import transfer
from prefix_three import L, R, pair, right_orders, source, witness
from uniform import const

# In order A, C, U, V, W. The next group goes at heap position 63.
EARLY = '!l,- l!r,- r-,!l r-,l!r r!,r-'.split()
FOUR = {1: 0, 2: 1, 3: 2, 6: 1, 7: 5, 14: 4, 15: 7, 30: 4, 31: 1}
PROJECTION = {'l': L, 'r': R}


@lru_cache(None)
def request(m, tag, label):
    x, y = pair(m, tag)

    def supply(c):
        def use(left, right):
            return c(*(left if k == x else right if k == y else R for k in range(m)))

        def chain(side, word, token=None):
            if word == '-':
                return b
            if not word:
                assert token is not None
                return token
            d = word[0]
            if d == '!':
                assert token is None
                return g(lam([o], lambda z: chain(side, word[1:], z)))
            t = const(chain(side, word[1:], token))
            return use(t, PROJECTION[d]) if side else use(PROJECTION[d], t)

        u, v = label.split(',')
        body = use(const(chain(0, u)), const(chain(1, v)))
        skip = const(c(*([R]*m)))
        for k in reversed(range(m-2)):
            a = tag[k]
            body = c(*(R if j in tag[:k] else const(body) if j == a else
                       skip if j < a else const(b) for j in range(m)))
        return body

    ans = lam([arrow(*([P]*m), o)], supply)
    validate(ans, {b, g})
    assert order(ans.ty) == 4
    return ans


def construction(m, tags):
    rest = None
    for n in reversed(range(len(tags))):
        tag = tags[n]
        slots = pair(m, tag)
        codes = B6 if n == len(tags)-1 else FOUR

        def subtree(p, used):
            if p not in codes:
                return rest if codes is FOUR and p == 63 else None
            q, j = divmod(codes[p], 2)
            r = 4*n+q
            child = used | {q}
            t = ((r, slots[j]), subtree(2*p, child), subtree(2*p+1, child))
            if q not in used:
                for a in reversed(tag):
                    t = (r, a), None, t
            return t

        rest = subtree(1, set())
    return rest


def scan(m, d, t, tag, label, counts):
    """Records are segment lengths, 'skip' or (first side, turn, mate).
    The test alphabet here has no saves, stars or repeated letters.
    """
    slots = pair(m, tag)
    words = label.split(',')
    pin = None
    records = [0]*d
    node = t
    while node is not None:
        (r, a), l, h = node
        rec = records[r]
        if rec == 'skip' or isinstance(rec, tuple) and a in tag:
            node = h
            continue
        if type(rec) is int and rec < len(tag):
            if a in tag[:rec]:
                node = h
                continue
            if pin is not None and r < pin:
                counts['older'] += 1
                return None
            if a > tag[rec]:
                counts['larger'] += 1
                return None
            if a == tag[rec]:
                records[r] += 1
                counts['match'] += 1
            else:
                records[r] = 'skip'
                counts['smaller'] += 1
            node = h
            continue
        if a in tag:
            node = h
            continue
        j = slots.index(a)
        first = type(rec) is int
        if first:
            word = words[j]
        elif rec[0] == j:
            node = l if rec[1] == 'l' else h
            continue
        else:
            word = rec[2]
        if word == '-':
            return None
        if not word:
            assert pin == r
            return r
        if pin is not None and r < pin:
            counts['older'] += 1
            return None
        if word[0] == '!':
            if pin is not None:
                return None
            pin = r
            word = word[1:]
            if not word:
                return r
        if first:
            records[r] = j, word[0], word[1:]
            node = l if word[0] == 'l' else h
        else:
            assert rec[1] != word[0]
            counts['switch'] += 1
            if any(type(x) is int and 0 < x < len(tag) for x in records[r+1:]):
                counts['partial reset'] += 1
            if any(type(x) is int and 0 < x < len(tag) for x in records[:r]):
                counts['partial retained'] += 1
            records[r] = rec[0], word[0], word[1:]
            records[r+1:] = [0]*(d-r-1)
            node = t
    return None


def example(m, tags, all_sources=True):
    n = len(tags)
    assert n > 0 and tags == tuple(sorted(set(tags)))
    d = 4*n+2
    t = construction(m, tags)
    term = witness(m, d, t)
    assert order(term.ty) == 5
    seq = right_orders(t, d)
    rows = []
    counts = Counter()
    for j, tag in enumerate(tags):
        last = j == n-1
        x, y = pair(m, tag)
        first = (x,) if last else (x, x, y, y)
        assert [v[:m-1] for v in seq[4*j:4*j+len(first)]] == [
            tag+(a,) for a in first]
        for k, label in enumerate(SIX if last else EARLY):
            row = request(m, tag, label)
            check(term(row, b), 0, True)
            expected = 4*j+((0, 0, 2, 2, 3, 3, 5) if last else (0, 0, 2, 2, 0))[k]
            assert scan(m, d, t, tag, label, counts) == expected
            if all_sources:
                assert source(m, d, t, row) == expected
            rows.append(row)
    assert len(rows) == 5*n+2
    assert not counts['larger']
    print('arity', m, 'tags', n, 'requests', len(rows), 'calls', d)
    if 2*n == factorial(m):
        assert d == 2*factorial(m)+2
        transfer(rows, term, d, lam([rows[0].ty, o], lambda _y, z: z))
    if n > 1:
        # Swap the first and last groups. The very first larger
        # mismatch prevents the first group's earlier A from succeeding.
        reverse = construction(m, tags[::-1])
        assert scan(m, d, reverse, tags[0], EARLY[0], counts) is None
        assert counts['larger'] == 1
        check(witness(m, d, reverse)(rows[0], b), 0, False)


def controls():
    m, d, tag = 4, 3, (3, 2)
    x, y = pair(m, tag)
    used = list(product(range(d), range(m)))
    counts = Counter()
    hits = tests = 0

    def compare(t, label):
        nonlocal hits, tests
        u = request(m, tag, label)
        r = scan(m, d, t, tag, label, counts)
        assert r == source(m, d, t, u)
        hits += int(r is not None)
        tests += 1

    # Switch at block 1 while one older and one younger tag
    # are incomplete. Only the younger prefix is reset.
    for r in (0, 2):
        trigger = (1, y), None, None
        last = (r, 2), None, trigger
        v = ((1, x), trigger, last)
        for key in reversed(((0, 3), (2, 3), (1, 3), (1, 2))):
            v = key, None, v
        for label in SIX:
            compare(v, label)

    rng = Random(634)
    for k in range(20):
        def random_tree(path, height):
            if height == 0:
                return None
            key = rng.choice([a for a in used if a not in path])
            more = path | {key}
            return key, random_tree(more, height-1), random_tree(more, height-1)
        tail = random_tree({(1, 3), (1, 2)}, 4)
        t = (1, 3), None, ((1, 2), None, tail)
        for label in SIX+EARLY:
            compare(t, label)
    assert all(counts[k] for k in ('partial reset', 'partial retained', 'older', 'smaller'))
    assert 0 < hits < tests
    print('altered trees', tests, 'hits', hits, 'events', dict(counts))


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    controls()
    for m in (2, 3, 4):
        tags = tuple(permutations(range(m), m-2))
        if m == 3:
            example(m, tags[::2])
        example(m, tags)


if __name__ == '__main__':
    main()
