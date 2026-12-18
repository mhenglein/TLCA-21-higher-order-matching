"""Cut and single-node costs with several unary slots in one callback.

Direct checks of order-five-j.tex, §40. Python 3.9+ standard library.
"""
from itertools import product

from bounded_returns import (
    BEFORE, INSIDE, D, H, I, K, S, Search, arrow, b, g, lam, o, order,
    require, sufficient)
from gate_order import verify


def shared(m):
    c = arrow(*([S]*m), o)

    def fold(h,z):
        for j in reversed(range(m)):
            z = h(*((I,)*j + (K(z),) + (K(b),)*(m-j-1)))
        return z
    return (lam([c,o], lambda h,z: g(lam([o], lambda v: fold(h,v)))),
            lam([c,o], fold), lam([c,o], lambda h,z: b))


def crossing(m,n):
    a, p, _ = shared(m)
    h, w, _ = shared(n)
    return [a.ty,h.ty,o], [(BEFORE,(a,w,b)), (BEFORE,(p,h,b))]


def alternatives(m,n,node=False):
    # k=m continues at the ground argument. Otherwise stop at k+1.
    yield (max(2*m,n) if node else 2*m+n), m
    for k in range(m):
        yield max(m+k, n+(m-k)*(n+int(not node))), k


def price(m,n,node=False):
    return min(min(alternatives(m,n,node)), min(alternatives(n,m,node)))[0]


def use(xs, end):
    for x in reversed(xs):
        end = x(end)
    return end


def sample(m,n,k):
    """Orient the first call towards the row whose own charge is m."""
    a, w, _ = crossing(m,n)[0]

    def call(y,h,d):
        guard = lam([S]*n, lambda *us: use(us,d))
        if k == m:
            return y(lam([S]*m, lambda *xs: use(xs,d)), h(guard,d))
        return y(lam([S]*m, lambda *xs:
                     use(xs[:k], h(guard, use(xs[k:],d)))), d)
    return lam([a,w,o], call)


def crossing_tests():
    bound = samples = 0
    for m in range(1,5):
        for n in range(1,m+1):
            for a,b0 in {(m,n),(n,m)}:
                data = crossing(a,b0)
                for k in range(a+1):
                    term = sample(a,b0,k)
                    assert order(term.ty) == 5
                    verify(term, data[1])
                    samples += 1
            cut = price(m,n)
            single = price(m,n,node=True)
            for node,cost in ((False,cut),(True,single)):
                require(*crossing(m,n), cost, pure=True, node_only=node,
                        fuel=1_200_000)
            bound += 1
    for m in range(2,51):
        assert price(m,m-1) == 2*m-1
    print('crossings with both thresholds, typed samples and products:', bound, samples)


def ordered(sizes):
    types = tuple(shared(m)[0].ty for m in sizes)+(o,)
    columns = [shared(m) for m in sizes]
    return (types, [(BEFORE, tuple(col[0 if t == j else 1 if t > j else 2]
                                   for j,col in enumerate(columns))+(b,))
                    for t in range(len(sizes))])


def lists():
    cases = [s for q in (2,3) for s in product([1,2],repeat=q)]
    cases.extend([(3,3,3),(3,1,2),(2,2,2,2)])
    for sizes in cases:
        costs = [(len(sizes)-j)*s for j,s in enumerate(sizes)]
        data = ordered(sizes)
        for node,k in ((False,sum(costs)),(True,max(costs))):
            require(*data, k, node_only=node, pure=True, fuel=1_400_000)
    print('ordered lists with both thresholds:', len(cases))


def menu_tests():
    counts = [0,0,0]
    extra = 0
    for m in range(1,4):
        a, y, _ = shared(m)
        for kind,(t,w) in enumerate([(a,BEFORE),(y,BEFORE),(y,INSIDE)]):
            e = Search(2_000_000)
            points, quiet, _, fails, erased = e.tests(t.ty,w)
            value = e.observe(t.ty,t,w,w==BEFORE)
            vetoes = [f for j,f in enumerate(fails) if not value & (1 << j)]
            if kind:
                vetoes.append(quiet)
            feasible = [f for j,f in enumerate(erased) if value & (1 << j)]
            # Before any dominance test on the positions of projections.
            minimal = sufficient(vetoes,quiet,e.tick,feasible)
            probes = [(0,(2,)*j+(H,)+(D,)*(m-1-j)) for j in range(m)]
            for f in feasible:
                k = next((j for j,r in enumerate(probes) if f & (1 << points.index(r))),m)
                seen = False
                for bits in minimal:
                    if f & bits:
                        continue
                    seen = True
                    picked = [r for i,r in enumerate(points) if bits & (1 << i)]
                    stops = [(j,x) for j,x in picked if H not in x]
                    hits = {v.index(H) for j,v in picked if H in v}
                    if not kind:
                        assert not stops and k == m
                    elif k == m:
                        assert stops == [(1,())]
                    else:
                        assert len(stops) == 1 and stops[0][0] == 0
                        xs = stops[0][1]
                        assert xs[:k] == (2,)*k
                        if xs[k:] != (D,)*(m-k):
                            assert w == INSIDE
                            extra += 1
                    if w == BEFORE or k == m:
                        assert hits == set(range(k))
                    counts[kind] += 1
                assert seen
    print('met minimal choices on winning arguments, owner/before/inside:',
          counts, 'extra projections inside:', extra)


if __name__ == '__main__':
    menu_tests()
    crossing_tests()
    lists()
