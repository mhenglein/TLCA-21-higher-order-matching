"""Bounded checks for pointers.md. Python 3.9+, standard library."""
from itertools import combinations, product
from functools import lru_cache
from random import Random

ARITY = dict(a=0, b=1, c=2)
A = ('a',)
B = ('b', 0)
C = ('c', 0, 0)


def words(n):
    choices = [[(a,)+p for a, d in ARITY.items()
                for p in product(range(i), repeat=d)] for i in range(1, n+1)]
    return product(*choices)


def earliest(u, v, last=False):
    if last and bool(u) != bool(v):
        return None
    pos = [0]
    for i, a in enumerate(u):
        start = len(v) if last and i+1 == len(u) else pos[-1]+1
        end = len(v)-int(last and i+1 < len(u))
        for j in range(start, end+1):
            b = v[j-1]
            if a[0] == b[0] and all(pos[p] <= q for p,q in zip(a[1:], b[1:])):
                pos.append(j)
                break
        else:
            return None
    return tuple(pos)


def allmaps(u, v, last=False):
    for f in combinations(range(1, len(v)+1), len(u)):
        f = (0,) + f
        if last and f[-1] != len(v):
            continue
        for i, a in enumerate(u, 1):
            b = v[f[i]-1]
            if a[0] != b[0]:
                break
            if any(f[a[j]] > b[j] for j in range(1, len(a))):
                break
        else:
            yield f


@lru_cache(None)
def unions(u, v):
    # Work from the last position. Return both embeddings with the word.
    if not u or not v:
        return ((u+v, tuple(range(len(u)+1)), tuple(range(len(v)+1))),)
    result = []
    for left, right in [(1,0), (0,1), (1,1)]:
        if left and right and u[-1][0] != v[-1][0]:
            continue
        for w, f, g in unions(u[:len(u)-left], v[:len(v)-right]):
            name = u[-1][0] if left else v[-1][0]
            node = (name,) + tuple(max(f[u[-1][j]] if left else 0,
                                      g[v[-1][j]] if right else 0)
                                  for j in range(1, 1+ARITY[name]))
            final = (len(w)+1,)
            result.append((w+(node,), f+final*left, g+final*right))
    return tuple(result)


def insert(basis, u, last=False):
    if any(earliest(w, u, last) for w in basis):
        return False
    basis.difference_update([w for w in basis if earliest(u, w, last)])
    basis.add(u)
    return True


def embedding_test(small):
    random = Random(2116)

    def rw(k):
        result = []
        for i in range(1, k+1):
            a = random.choice(list(ARITY))
            result.append((a,)+tuple(random.randrange(i) for _ in range(ARITY[a])))
        return tuple(result)

    count = hits = 0
    extra = [(rw(random.randrange(1, 6)), rw(random.randrange(1, 9)))
             for _ in range(1800)]
    for pairs in (product(small, repeat=2), extra):
        for u, v in pairs:
            for last in (False, True):
                f = earliest(u, v, last)
                found = list(allmaps(u, v, last))
                assert bool(f) == bool(found)
                if f:
                    hits += 1
                    assert f == tuple(min(xs) for xs in zip(*found))
                count += 1
    print(count, "earliest embeddings compared with injections,", hits, "positive")
    # Requiring target equality would lose upward closure.
    u = A, A, ('b', 1)
    v = A, A, ('b', 2)
    assert earliest(u,v) and not earliest(v,u)
    assert u[2][1] == 1 and v[2][1] != 1


def union_test(small):
    short = [w for w in small if len(w) <= 2]
    truth = {a: {w for w in small if any(allmaps(a,w))} for a in short}
    count = overlaps = 0
    for a,b in product(short, repeat=2):
        bs = set()
        for w, f, g in unions(a, b):
            assert f in allmaps(a, w) and g in allmaps(b, w)
            if len(w) < len(a)+len(b):
                overlaps += 1
            insert(bs, w)
        oracle = truth[a] & truth[b]
        assert {v for v in small if any(earliest(w,v) for w in bs)} == oracle
        count += len(small)
    print(count, "intersection decisions,", overlaps, "unions sharing a position")


# Guards in this test are embeddings of small unmarked words.
# A rule requires an old end colour (or '-' for empty), a guard,
# and specifies the new letter's fields by guard positions.
RULES = [
    ('-', (), A),
    ('a', (A,), ('b',1)),
    ('b', (A,B), ('c',1,2)),
    ('b', (B,), A),
    ('c', (A, ('b',1), C), ('b',3)),
    ('c', (C,), ('c',1,1)),
]


def follow(u, rules):
    for end, guard, produce in rules:
        if (u[-1][0] if u else '-') == end:
            for f in allmaps(guard, u):
                out = (produce[0],)+tuple(f[p] for p in produce[1:])
                yield u+(out,)


def pred(w, rules):
    if not w:
        return
    for end, guard, produce in rules:
        if w[-1][0] != produce[0]:
            continue
        for v, f, g in unions(w[:-1], guard):
            if any(f[p] > g[q] for p,q in zip(w[-1][1:], produce[1:])):
                continue
            if end == '-':
                if not v:
                    yield ()
                continue
            if v and v[-1][0] == end:
                yield v
            yield v+((end,)+(0,)*ARITY[end],)


def close(goal, rules):
    todo = [goal]
    basis = {goal}
    for w in todo:
        if w not in basis:
            continue
        for q in pred(w,rules):
            if insert(basis,q,True):
                todo.append(q)
        assert len(todo) < 1000  # an interrupted computation would be inconclusive
    return basis


def predecessor_test(small):
    direct = {u: set(follow(u, RULES)) for u in small}
    count = hits = 0
    for goal in small:
        bs = set()
        for predword in pred(goal, RULES):
            insert(bs, predword, True)
        for u, successors in direct.items():
            actual = any(any(allmaps(goal,w,True)) for w in successors)
            computed = any(earliest(w,u,True) for w in bs)
            assert actual == computed, (u, goal, bs)
            count += 1
            hits += computed

    # Every state explored in the direct check uses at most five appends.
    # Check the complete predecessor basis on longer explicit derivations too.
    band = {()}
    trials = starts = 0
    for _ in range(5):
        band = {v for u in band for v in follow(u, RULES)}
    for rules in (RULES, RULES[:3], RULES[1:]):
        for goal in sorted(band):
            bs = close(goal, rules)
            starts += () in bs
            for u in small[:25]:
                for v in follow(u, rules):
                    if any(any(allmaps(w, v, True)) for w in bs):
                        assert any(any(allmaps(w,u,True)) for w in bs)
                    trials += 1
            assert (() in bs) == (rules == RULES)
    print(count, "one-append decisions,", hits, "positive,",
          trials, "closure implications,", starts, "five-step witnesses")


if __name__ == '__main__':
    small = [w for n in range(4) for w in words(n)]
    embedding_test(small)
    union_test(small)
    predecessor_test(small)
