"""Small block certificates and two shared probes in blocks.md."""
from itertools import product

from insertion import codes, observe, scan, tables
from joint import C, W
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import check_row, read
from source import value, word


def y(kind, b):
    def head(f,c):
        if kind == 'D':
            return c(I,f)
        if kind == 'P':
            return c(lam([o],lambda x:c(I,f)), K(b))
        if kind == 'Q':
            return c(K(b),lam([o],lambda x:c(f,I)))
        if kind == 'U':       # c I f, two tracks with the same index 2
            return c(I,f)
        assert kind == 'V'
        return c(f,I)
    return lam([S,C],head)


def probes():
    t = tables()
    for kind in 'PQUV':
        t[kind] = {rho: observe(1,lambda b,p,z,w:y(kind,b)(
            w,lam([S,S],lambda *v:word(rho,v,z)))) for rho in codes(2)}
    assert [t['P'][i] for i in codes(2)] == [
        ((),'I'), ((),'I'), ((),'Z'), ((0,),'I'), ((),'Z')]
    assert [t['Q'][i] for i in codes(2)] == [
        ((),'I'), ((),'Z'), ((),'I'), ((),'Z'), ((0,),'I')]
    return t


def step(tab, positions):
    # Here all input names are selected, 0 and 1, each given its
    # corresponding index. Keep each interval as a formal place.
    stream = [('x',('space',0))]
    for j,i in enumerate(positions):
        stream.extend([('x',(i,0)),('v',i),('x',(i,1)),('x',('space',j+1))])
    return scan(tab,stream,'H')


def permitted(order, track, owner):
    w,_ = track
    if all(role=='w' for role,_ in w):
        return True
    blocks = []
    for role,a in w:
        if role=='w':
            blocks.append(owner)
        elif a[0]=='space':
            blocks.append(a)
        else:
            blocks.append(a[0])
    while blocks and blocks[0]=='outside':
        blocks.pop(0)
    while blocks and blocks[-1]=='outside':
        blocks.pop()
    if not blocks:
        return True
    full = [('space',0)]
    for j,i in enumerate(order):
        full += [i,('space',j+1)]
    # Subsequence after compressing only adjacent equality.
    index = -1
    for j,x in enumerate(blocks):
        if j and x==blocks[j-1]:
            continue
        try:
            index = full.index(x,index+1)
        except ValueError:
            return False
    return True


def eligible(pattern, orders, ts):
    tracks = [step(ts[kind],o) for kind,o in zip(pattern,orders)]
    return {i for i in ('outside',0,1) if all(
        permitted(o,t,i) for o,t in zip(orders,tracks))}


def controls(ts):
    normal_order = ((0,1),(0,1))
    opposite = ((0,1),(1,0))
    assert eligible('AA',normal_order,ts) == {'outside',1}
    assert eligible('UU',opposite,ts) == {1}
    assert eligible('AV',opposite,ts) == set()
    assert eligible('PQ',opposite,ts) == set()
    kinds = 'DALRZEFGPQUV'
    passed = failed = 0
    for a,b in product(kinds,repeat=2):
        for positions in product(codes(2),repeat=2):
            choices = eligible(a+b,positions,ts)
            if all(c in 'ALRZEFG' for c in (a,b)):
                assert choices
            if choices:
                passed += 1
            else:
                failed += 1
    print(passed,'certified placements and',failed,'rejected without extra gates')


def gate_words():
    # All vectors compatible with the restrictions of section 6,
    # including vectors that might not be implementable.
    gamma = tuple((t,s) for t,s in product('IZH',repeat=2)
                  if t!='H' and ('Z' in (t,s) or (t,s)==('I','I')))
    versions = [(t,w) for t in range(2) for w in 'ZIH']
    letters = [[g[i] for i,w in versions] for g in gamma] + [[w for i,w in versions]]
    words = {tuple(value(u,[l[j] for l in letters],'I') for j in range(len(versions)))
             for u in codes(len(letters))}
    assert all('H' not in v[:2] for v in words)
    return gamma,versions,words


def active_tests(ts):
    gamma,versions,words = gate_words()
    count = 0
    for candidate in product(words,repeat=3):
        ok = True
        for j,(it,vw) in enumerate(versions):
            ops = [op[j] for op in candidate]
            for rho in codes(2):
                out,e = ts['PQ'[it]][rho]
                for end in 'ZH':
                    expected = value(out,[vw],end if e=='I' else e)
                    observed = value((0,)+tuple(i+1 for i in rho),ops,end)
                    if expected=='H' and observed!='H':
                        ok = False
        assert not ok
        count += 1
    assert len(words) < 50
    # Both actual readings contain all five letters, in opposite blocks.
    # Reinstating the delayed position X gives the displayed orders.
    readings = ['ABCXD','CDAXB']
    tests = 0
    for choice in product(gamma,repeat=5):
        d = dict(zip('ABCDX',choice))
        results = [next((d[x][i] for x in r if d[x][i]!='I'),'I')
                   for i,r in enumerate(readings)]
        assert 'Z' in results or results==['I','I']
        tests += 1
    print(len(words),'word behaviours,',count,'failed substitutions,',
          tests,'simultaneous stops checked')


def typed():
    counts = 0
    for mode in ('initial','with-operation'):
        x = lam([W,C],lambda y0,e: e(I,I) if mode=='initial' else y0(I,e))
        assert order(x.ty)==5 and order(J.ty)==4
        cases = []
        for kind in 'DPQ':
            def body(b,g,p):
                def supplied(u,v):
                    if kind=='D':
                        return g(lam([o],lambda z:u(v(z))))
                    return u(v(p)) if kind=='P' else v(u(p))
                return x(y(kind,b),lam([S,S],supplied))
            t = read(body,kind!='D')
            check_row(t,True)
            cases.append(t)
            counts += 1
        assert normal(pack(cases))==normal(J)
    print(counts,'typed rows, two packed J tests')


if __name__ == '__main__':
    tt = probes()
    controls(tt)
    active_tests(tt)
    typed()
