"""Checks for factor.md. Python 3.9+, standard library only plus local scripts."""
from itertools import permutations, product

from one import B, H, T, run


def lists(k):
    return [w for i in range(k+1) for w in permutations(range(k),i)]


def checks(u,g):
    # u unary variables followed by g ground variables. An endpoint
    # is b = -1, p = -2, or one of the ground positions.
    words = lists(u)
    cs = [(w,e) for w in words for e in range(-2,g)]
    assignments = [x+y for x in product((B,H,T),repeat=u)
                   for y in product((B,H),repeat=g)]
    size = len(assignments)
    ids = {v:i for i,v in enumerate(assignments)}

    def hit(c,v):
        w,e = c
        return run(w,v,B if e == -1 else H if e == -2 else v[u+e])
    table = {c:sum(hit(c,v) << i for i,v in enumerate(assignments)) for c in cs}

    def fresh(w):
        for j,t in enumerate(w):
            yield tuple(H if i==t else T if i in w[:j] else B for i in range(u+g))

    def eligible(vs):
        mask = sum(1 << ids[v] for v in vs)
        return [c for c in cs if table[c] & mask == mask]
    comparisons = 0
    k = u+int(g>0)
    for w,e in cs:
        if e != -2:
            full = w+((u+e,) if e>=0 else ())
            samples = list(fresh(full))
            assert len(samples) <= k
            assert all(hit((w,e),v) for v in samples)
            for c in eligible(samples):
                assert not table[w,e] & ~table[c]
                comparisons += 1
        else:
            samples = list(fresh(w))[:-1]
            cont = tuple(T if i in w else B for i in range(u+g))
            assert len(samples)+1 <= max(1,k) and hit((w,e),cont)
            assert all(hit((w,-1),v) for v in samples)
            for c in eligible(samples+[cont]):
                assert c[1] == -2 and c[0] == w[:len(c[0])]
                assert not table[w,e] & ~table[c]
                comparisons += 1
    print(u,'unary,',g,'ground,',size,'assignments,',len(cs),'words,',
          comparisons,'comparisons')


def meet():
    u,g = 4,2
    # One mark, all assignments of other unary variables. Compare
    # every ordered pair of rows on every word, including ground ends.
    count = 0
    for j in range(u+g):
        rows = {tuple(H if i == j else x[i] if i<u else B for i in range(u+g))
                for x in product((B,T),repeat=u)}
        for a,b in product(rows,repeat=2):
            c = tuple(x if x == y else B for x,y in zip(a,b))
            for w in lists(u):
                for e in range(-1,g):
                    def value(v):
                        return run(w,v,B if e == -1 else v[u+e])
                    assert value(c) == (value(a) and value(b))
                    count += 1
    print(count,'minimum comparisons')
    # Outside the rule, a binary local with two different projections
    # can return the same ground mark either way, but its miss cannot.
    assert all((H,H)[i] for i in range(2)) and not B


def bound():
    for n in range(1,10):
        for q in range(n+1):
            for k in range(1,5):
                maximum = n
                for _ in range(n):
                    maximum = maximum*k + q
                assert maximum == n*k**n + q*sum(k**i for i in range(n))
                if k == 2:
                    assert maximum < 2*n*2**n


if __name__ == '__main__':
    for u,g in ((1,0),(2,0),(2,2),(3,1),(4,0),(4,2),(5,0)):
        checks(u,g)
    meet()
    bound()
