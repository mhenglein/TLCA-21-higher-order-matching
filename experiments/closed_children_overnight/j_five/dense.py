"""Small tests of dense.md, Python 3.9+.

Implement the one-interval point closure for two tracks, two indices
and one new name per operation. Compare cuts with explicit runs, and
test arbitrary orders on the corresponding open lambda terms.
"""
from itertools import permutations, product
from functools import lru_cache
from random import Random

from blocks import probes, y
from insertion import scan
from joint import C, W
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, extract, reduced, word


def events(table):
    # Empty probe z. Keep the first appearance of the one new name.
    assert table[()] == ((), 'I')
    result = {}
    for rho in codes(2):
        fired = None
        for j, i in enumerate(rho):
            w, end = table[rho[:j+1]]
            if end != 'I':
                if w and fired is None:
                    raise ValueError("first emission at stop")
                break
            if w and fired is None:
                fired = i
        else:
            result[rho] = fired
    return result


# A point type is (line on t or None, line on s or None, sign).
# The sign is -1 for t's scalar below s's on a common line,
# +1 for above, and 0 for a tie (or for incomparable coordinates).
def tied(lines):
    a, b = lines
    return {(x if x in a else None, x if x in b else None, 0) for x in set(a+b)}


def layouts(tabs, kinds):
    # Specify which events fire first, and where the two tracks
    # use the same point. Every selected point fires first somewhere.
    a, b = (events(tabs[k]) for k in kinds)
    for t, s in product(a, b):
        if a[t] is None and b[s] is None:
            continue
        both = set(t).intersection(s)
        for choices in product((False, True), repeat=len(both)):
            common = {i for i, same in zip(sorted(both), choices) if same}
            select = [(0,i) for i in t] + [(1,i) for i in s if i not in common]
            pos = lambda h,i: select.index((0 if i in common else h,i))
            first = [[pos(h,i) for i in w] for h,w in enumerate((t,s))]
            fire = [pos(h,i) if i is not None else None
                    for h,i in enumerate((a[t], b[s]))]
            yield select, first, fire


def consequences(lines, pool, layout):
    select, first, fire = layout
    # A second reading must follow its track's first reading.
    tests = []
    available = []
    for j, (_, i) in enumerate(select):
        opts = set(pool)
        for h, path in enumerate(first):
            if j in path:
                opts = {p for p in opts if p[h] is not None}
            else:
                prior = next((l for l in path if select[l][1]==i), None)
                if prior is None:
                    opts = {p for p in opts if p[h] is None}
                else:
                    tests.append((h,prior,j))  # if read
        available.append(opts)
    for h, path in enumerate(first):
        tests.extend((h,l,j) for l,j in zip(path,path[1:]))
    for pts in product(*available):
        # Scalar vertices are bits, respecting the prescribed ties.
        def key(h,j):
            a,b,sgn = pts[j]
            return 2*j + (0 if a==b and sgn==0 else h)

        edges = [0]*(2*len(pts))
        for j,(a,b,sgn) in enumerate(pts):
            if sgn:
                h = int(sgn>0)
                edges[key(h,j)] |= 1 << key(1-h,j)
        for h,l,j in tests:
            a,b = pts[l][h],pts[j][h]
            if b is None:
                continue
            if a==b:
                edges[key(h,l)] |= 1 << key(h,j)
            elif lines[h].index(a) > lines[h].index(b):
                break
        else:
            for j in range(len(edges)):
                for l in range(len(edges)):
                    if edges[l] & (1<<j):
                        edges[l] |= edges[j]
            if any(e & (1<<j) for j,e in enumerate(edges)):
                continue
            a,b = [None if j is None else pts[j][h] for h,j in enumerate(fire)]
            if a != b:
                yield a,b,0
                continue
            assert a is not None
            l,j = (key(h,v) for h,v in enumerate(fire))
            if l==j:
                yield a,b,0
            else:
                if not edges[j] & (1<<l):
                    yield a,b,-1
                if not edges[l] & (1<<j):
                    yield a,b,1


@lru_cache(None)
def saturation(lines, ops):
    pool = tied(lines)
    rules = [rule for op in ops for rule in layouts(TABS,op)]
    while True:
        extra = {x for r in rules for x in consequences(lines,pool,r)}
        if extra <= pool:
            return frozenset(pool)
        pool |= extra


def check_types():
    try:
        events(TABS['A'])
    except ValueError as exc:
        assert 'at stop' in str(exc)
    else:
        raise AssertionError('fresh stop missed')
    assert events(TABS['P']) == {():None,(0,):None,(0,1):1}
    assert events(TABS['Q']) == {():None,(1,):None,(1,0):0}
    lines = ('ac','ca')
    extra = {('c','a',0),('a','c',0),('a','a',1),('c','c',-1)}
    first_round = {x for rule in layouts(TABS,'PQ')
                   for x in consequences(lines,tied(lines),rule)}
    assert first_round == extra
    assert saturation(lines,('PQ',)) == tied(lines) | extra
    assert saturation(('ac','ac'),('PQ',)) == tied(('ac','ac'))
    assert ('a','a',-1) in saturation(('a','a'),('UV',))
    assert ('a','a',1) in saturation(('a','a'),('UV',))
    for pattern in ('PQ','UV','DP','QQ'):
        for a,b in (('a','a'), lines, ('ac','ac')):
            closed = saturation((a,b),(pattern,))
            assert tied((a,b)) <= closed
    print('opposite and equal orders, both strict scalar orders and stop filter OK')


def one_step(rows, ends, placements, kinds, new, stops):
    """Distinct points represented by small disjoint intervals.

    A path of integers after a line name represents a nested
    subinterval. Siblings are ordered by their integer labels.
    """
    result = []
    for h, (row, kind, end) in enumerate(zip(rows,kinds,ends)):
        stream = []
        parts = {}
        for name, (line, path) in row.items():
            indices = placements.get(name,())
            for j in range(len(indices)+1):
                a = (name,j)
                parts[a] = (line,path+(2*j,))
                stream.append(('x',a))
                if j < len(indices):
                    stream.append(('v',indices[j]))
                    parts[len(stream)-1] = (line,path+(2*j+1,))
        expected, last = scan(TABS[kind],stream,end)
        # Track the event that emits w even if two or more probes use it.
        out = {}
        seen = ()
        for n, (role, i) in enumerate(stream):
            if role=='x':
                out[i] = parts[i]
            elif i not in seen:
                seen += (i,)
                words,e = TABS[kind][seen]
                if e=='Z':
                    assert not words or new in out
                    stops[h].append(parts[n])
                    end = 'Z'
                    break
                if words:
                    out.setdefault(new,parts[n])
        assert tuple(out) == tuple(new if k=='w' else i for k,i in expected)
        assert end == last
        ends[h] = end
        result.append(out)
    return result


def split(lines, stops):
    cut = [ss[-1] if ss else None for ss in stops]
    barriers = {l: sorted({c[1] for c in cut if c and c[0]==l})
                for l in set(lines[0]+lines[1])}

    def slot(l,path):
        # A cut lies just before the whole stop reservation.
        return l,sum(s<=path for s in barriers[l])

    tracks = []
    for ll,c in zip(lines,cut):
        row = [(l,i) for l in ll for i in range(len(barriers[l])+1)]
        if c:
            row = row[:row.index(slot(*c))]
        tracks.append(tuple(row))
    return tuple(tracks),slot


def check_closed(lines, stops, state, kinds):
    sub,slot = split(lines,stops)
    pool = saturation(sub,(kinds,))
    for h,row in enumerate(state):
        key = lambda x: (lines[h].index(x[0]),x[1])
        vals = [key(x) for x in row.values()]
        assert sorted(set(vals))==vals
        assert all(max(vals)<key(c) for c in stops[h])
        assert all(slot(*x) in sub[h] for x in row.values())
    owners = {}
    for row in state:
        for name,pos in row.items():
            assert owners.setdefault(pos,name)==name
    for name in set(state[0]) | set(state[1]):
        a,b = [slot(*row[name]) if name in row else None for row in state]
        sign = 0
        if a==b:
            u,v = [row[name][1] for row in state]
            sign = (u>v)-(u<v)
        assert (a,b,sign) in pool, (kinds,sub,(a,b,sign))
    return sum(map(len,state))


def clipping():
    rnd = Random(731)
    lines = ('ac','ca')
    runs = seen = checks = cuts = changed = 0
    # Explicitly include the four orders of first events and a suffix loss.
    for kinds in ('PQ','DP','QD','PL','QR','PP','UV'):
        for trial in range(20):
            rows = [{l:(l,()) for l in ll} for ll in lines]
            ends = ['H','H']
            stops = [[],[]]
            for j in range(6):
                names = list(dict.fromkeys(k for row in rows for k in row))
                picks = rnd.sample(names,rnd.randrange(1,min(4,len(names))+1))
                choose = {k:rnd.choice(codes(2)[1:]) for k in picks}
                if j==0 and trial<5:
                    a,c = [('0','1'),('01','10'),('0','10'),
                           ('01','1'),('01','')][trial]
                    choose = {'a': tuple(map(int,a)), 'c':tuple(map(int,c))}
                rows = one_step(rows,ends,choose,kinds,j,stops)
                seen += sum(j in row for row in rows)
                checks += check_closed(lines,stops,rows,kinds)
                assert ends == ['Z' if ss else 'H' for ss in stops]
            cuts += sum(map(len,stops))
            changed += sum(len(ss)>=2 for ss in stops)
            runs += 1
    assert changed and seen
    print(runs,'runs of six steps,',checks,'position tests,',seen,
          'first emissions,',cuts,'stops,',changed,'tracks cut repeatedly')


def typed_steps():
    # Keep separate free names for the pieces on both sides of each
    # activation. Compare with beta-eta normalization including re-entry.
    totals = 0
    for aa,cc in product(codes(2),repeat=2):
        n = 2+len(aa)+len(cc)
        a = [('x',0)]
        c = [('x',1+len(aa))]
        for seq,indices in ((a,aa),(c,cc)):
            for i in indices:
                seq.extend([('v',i),('x',seq[-1][1]+1)])
        for kind in 'DPQ':
            positions = a+c if kind!='Q' else c+a

            def answer(b,p,w,*vars_):
                def body(*v):
                    term = p
                    for role,i in reversed(positions):
                        term = (v if role=='v' else vars_)[i](term)
                    return term
                return y(kind,b)(w,lam([S,S],body))

            got,end = extract(n+1,answer)
            expected,last = scan(TABS[kind],positions,'H')
            assert end==last and reduced(got)==tuple(
                0 if role=='w' else j+1 for role,j in expected)
            totals += 1
    print(totals, 'one-step open comparisons')


def printer(perm):
    # The first block reads slots 0 according to perm, the other
    # reads slots 1 in numerical order. Bind each pair in its own call.
    n = len(perm)

    def root(op,e,*w):
        def build(j,ls,rs):
            if j==n:
                return e(lam([o],lambda z:word(perm,ls,z)),
                         lam([o],lambda z:word(range(n),rs,z)))
            return op(w[j],lam([S,S],lambda u,v:build(j+1,ls+(u,),rs+(v,))))
        return build(0,(),())
    return lam([W,C]+[S]*n,root)


def source(kind,b,g,p):
    def main(a,c):
        if kind=='D':
            return g(lam([o],lambda z:a(c(z))))
        return a(c(p)) if kind=='P' else c(a(p))
    return lam([S,S],main)


def independence():
    tests = typed = packs = 0
    for n in range(1,6):
        for perm in permutations(range(n)):
            x = printer(perm)
            assert order(x.ty)==5 and order(J.ty)==4 and order(W)==4
            for kind in 'PQ':
                xs,end = extract(n,lambda b,p,*w:
                                 x(y(kind,b),source(kind,b,None,p),*w))
                assert end=='H'
                assert reduced(xs) == (tuple(range(n)) if kind=='P' else perm)
                tests += 1
            if n<=4:
                cases = []
                for kind in 'DPQ':
                    t = read(lambda b,g,p:
                             x(y(kind,b),source(kind,b,g,p),*([I]*n)),kind!='D')
                    check_row(t,True)
                    cases.append(t)
                    typed += 1
                assert normal(pack(cases))==normal(J)
                packs += 1
    print(tests,'orders by open normalization,',typed,'typed rows,',packs,'products')


if __name__ == '__main__':
    TABS = probes()
    check_types()
    clipping()
    typed_steps()
    independence()
