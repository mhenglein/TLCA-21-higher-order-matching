"""Bounded checks for reverse.md. Python 3.9+, no packages."""
from itertools import permutations, product

from joint import C, CS, Y, higher, val
from one import B, H, T
from replay import I, J, K, ROW, S, arrow, lam, normal, o, order, pack
from rows import check_row, read

II, ZZ, ZH, HZ = (T,T), (B,B), (B,H), (H,B)
Q, F = 'q', 's'


def mode(a, j):
    if a == F:
        return 'L'
    if a == Q:
        return 'D'
    return 'G' if a == j else 'L' if a+1 == j else 'D'


def ports(n,a):
    if a == Q:
        return list(range(2*n))
    if a == F:
        return list(reversed(range(2*n)))
    return list(reversed(range(2*a+2,2*n))) + [2*a,2*a+1]


def make_row(n,t,a):
    def body(b,g,p):
        def site(j):
            m = mode(a,j)
            if m == 'G':
                return lam([C],lambda c: g(lam([o],lambda x: c(K(x),K(b)))))
            return higher(m,b,p)

        def at(*fs):
            def trace(z):
                for j in reversed(ports(n,a)):
                    z = fs[j](z)
                return z
            return g(lam([o],trace)) if a == Q else trace(p)
        return t(*[site(j) for j in range(n)],lam([S]*(2*n),at))
    return read(body,a == F)


def term(n, blocks, plan):
    def start(*args):
        def go(j,vs):
            if j < len(blocks):
                return args[blocks[j]](lam([S,S], lambda u,v: go(j+1,vs+[u,v])))

            def branch(w):
                def trace(z):
                    def descend(path, env):
                        if not path:
                            return z
                        first = path[0]
                        if isinstance(first, tuple):
                            # A fresh block in one port only.
                            return args[first[0]](lam([S,S], lambda u,v:
                                descend(path[1:],env+[u,v])))
                        return env[first](descend(path[1:],env))
                    return descend(w,vs)
                return lam([o],trace)
            return args[-1](*map(branch,plan))
        return go(0,[])
    return lam([Y]*n+[args_type(n)],start)


def args_type(n):
    return arrow(*([S]*(2*n)+[o]))


def ordered(n,blocks):
    return [[2*blocks.index(i)+j] for i in range(n) for j in range(2)]


def violations(n, blocks, plan):
    # A necessary test from the shape proof, not an evaluator.
    def trace(a):
        return [k for j in ports(n,a) for k in plan[j]]
    if tuple(blocks) != tuple(range(n)):
        return True
    for i in range(n):
        found = [k for k in trace(i) if k//2 == i]
        if not found or found[0] != 2*i:
            return True
        if any(k//2 == i for j in range(2*i+2,2*n) for k in plan[j]):
            return True
        if 2*i not in plan[2*i] or 2*i+1 not in plan[2*i+1]:
            return True
        if next(k for k in trace(F) if k//2 == i) != 2*i+1:
            return True
    return False


def typed(n, blocks, plan, expect=None, packed=False):
    t = term(n,blocks,plan)
    assert order(t.ty) == 5 and order(J.ty) == 4
    labels = [Q,F,*range(n)]
    rows = [make_row(n,t,a) for a in labels]
    fails = {a for a,row in zip(labels,rows) if normal(row) != normal(ROW)}
    if expect is not None:
        assert fails == expect, (blocks,plan,fails,expect)
    for a,row in zip(labels,rows):
        check_row(row,a not in fails)
    # Filter away private slots for the necessary prefix obligations.
    common = [[i for i in path if isinstance(i,int) and i < 2*len(blocks)]
              for path in plan]
    assert fails or not violations(n,blocks,common), (n,blocks,plan)
    if packed:
        assert (normal(pack(rows)) == normal(J)) == (not fails)
    return len(rows),int(packed),int(not fails)


def cases():
    for n in range(1,8):
        blocks = tuple(range(n))
        for perm in (permutations(blocks) if n<=4 else [blocks,blocks[::-1]]):
            # Precisely the adjacent inversions of physical nesting.
            wrong = {i for i in range(n-1) if perm.index(i+1)<perm.index(i)}
            yield typed(n,perm,ordered(n,perm),wrong,perm == blocks or n<=3)
    for n in range(1,4):
        blocks = tuple(range(n))
        for i in range(n):
            dup = blocks[:i]+(i,)+blocks[i:]
            yield typed(n,dup,ordered(n,dup),{i})
    n = 2
    blocks = (0,1)
    # All permutations of slots and selected extra older references.
    for perm in permutations(range(4)):
        yield typed(n,blocks,[[k] for k in perm])
    for left, right in product(range(4), repeat=2):
        for end in (0,1):
            plan = ordered(n,blocks)
            plan[left].insert(end,right)
            yield typed(n,blocks,plan)
    # Local insertions, including a private slot before or after a shared one.
    for site, label, w in product(range(4),range(2),
            [[],[4],[5],[4,5],[5,4]]):
        plan = ordered(n,blocks)
        plan[site] = [(label,)] + w + plan[site]
        yield typed(n,blocks,plan)
        plan[site] = [(label,),site] + w
        yield typed(n,blocks,plan)
    # Try introducing the absent prefix block under the two port binders.
    for absent in range(2):
        rest = (1-absent,)
        for u,v in product(range(2),repeat=2):
            plan = [[],[],[],[]]
            plan[2*(1-absent):2*(1-absent)+2] = [[0],[1]]
            plan[2*absent:2*absent+2] = [[(absent,),2+u],[(absent,),2+v]]
            yield typed(n,rest,plan)


def erase(x):
    return tuple(B if v == H else v for v in x)


def moves(n):
    labels = [Q,F,*range(n)]
    rows = {(a,()) for a in labels}
    # Local implications of (1). For a move with continuation I,I,
    # the callback returning u p passes every other possible fresh test.
    c = ((0,),H)
    assert c in CS and val(c,*II) and not val(c,*ZH)
    for trial in [(H,B),(H,T),(T,H)]:
        assert val(c,*trial)
    for j in range(n):
        child = set()
        for a,x in rows:
            m = mode(a,j)
            if m == 'D':
                child.add((a,x+II))
            elif m == 'G':
                assert H not in x
                child.add((a,erase(x)+HZ))
            else:
                assert a == F or (a == j-1 and H in x)
                child.update([(a,x+II),(a,erase(x)+ZH)])
        rows = child
        fs = [x for a,x in rows if a == F]
        assert len(fs) == len(set(x[::2] for x in fs)) == 2**(j+1)
        assert all(x.count(H) <= 1 for a,x in rows)
    assert len(rows) == 2**n+2*n
    assert sum(H in x for _,x in rows) == len(rows)-2
    children = [set() for _ in range(2*n)]
    for a,x in rows:
        for j in ports(n,a):
            if x[j] == H:
                children[j].add((a,x+(B,)))
                break
            assert x[j] == T
            children[j].add((a,erase(x)+(H,)))
        else:
            assert a in (Q,F) and H not in x
    for j,layer in enumerate(children):
        assert all(x.count(H) == 1 and (x[j]==H or (x[j]==T and x[-1]==H))
                   for _,x in layer)
    last = children[-1]
    assert max(map(len,children)) == len(last) == 2**n+2*n-1
    assert len({(a,x[:-1:2]) for a,x in last}) == len(last)
    # Compare with keeping only the pointwise hardest row per source
    # column on s. This is NOT the original duplicate rule.
    fs = [x for a,x in rows if a == F]
    for x in fs:
        if H in x:
            k = x.index(H)//2
            y = ZZ*k+ZH+II*(n-1-k)
            assert y in fs and all(a == B or a == b for a,b in zip(y,x))
    return len(last),len(rows)


if __name__ == '__main__':
    results = list(cases())
    print(len(results),'terms, totals (typed rows, packs, successes)',tuple(map(sum,zip(*results))))
    for n in range(1,11):
        print(n,'blocks, peaks',moves(n))
