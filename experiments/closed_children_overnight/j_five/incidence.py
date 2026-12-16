"""Two unary slots, incidence counts. Python 3.9+, no packages."""
from itertools import product

from joint import C, CS, US, Y, higher, observer, restart, val
from one import B, H, T, run
from probes import apply
from replay import J, S, lam, normal, o, order, pack
from rows import check_row, read

II, ZI, ZH, HZ = (T,T), (B,T), (B,H), (H,B)


def local_rules():
    # Test the precise implications on every denotable inside callback.
    good = []
    for v in product((T,B), repeat=2):
        if all(not val(c, *v) or restart(c) for c in CS):
            good.append(v)
    assert ZI in good and all(v[0] == B for v in good)
    for c in CS:
        assert restart(c) == (val(c, *II) and val(c, *ZH))
    for u,v in US:
        if apply(u,H) and apply(v,H):
            assert apply(v,apply(u,H))
        if apply(u,B):
            assert apply(u,apply(v,B))
        if apply(v,B):
            assert apply(v,apply(u,B))
    # The two possible q arguments, classified after the shift, are
    # identity and constant miss. A fresh p demands the former.
    for u,v in product((B,T), repeat=2):
        assert apply(u,apply(v,H)) == (apply(u,H) and apply(v,H))
    print('sufficient L continuations alone', good, 'on', len(CS), 'callbacks')


def basis(n, cover):
    yield ('q', -1), 'D'*n
    for i in range(n):
        yield ('t', i), ''.join('A' if j == i else 'D' for j in range(n))
    for i, subset in enumerate(cover):
        yield ('s', i), ''.join('L' if j in subset else 'D' for j in range(n))


def answer(n, sites):
    def make(*args):
        def descend(j, us, vs):
            if j < len(sites):
                return args[sites[j]](lam([S,S], lambda u,v: descend(j+1, us+[u], vs+[v])))

            def chain(lst):
                def body(z):
                    for a in reversed(lst):
                        z = a(z)
                    return z
                return lam([o], body)
            return args[-1](chain(us), chain(vs))
        return descend(0, [], [])
    return lam([Y]*n+[C], make)


def typed(n, cover, sites, packed):
    t = answer(n, sites)
    assert order(t.ty) == 5 and order(J.ty) == 4
    rows, misses = [], set()
    for (label,i), modes in basis(n, cover):
        def trial(b, g, p):
            ys = [higher(a, b, p) for a in modes]
            return t(*ys, observer(label,b,g,p))
        row = read(trial, label != 'q')
        fail = label == 't' and i not in sites
        check_row(row, not fail)
        if fail:
            misses.add(i)
        rows.append(row)
    assert misses == set(range(n)) - set(sites)
    if packed:
        assert (normal(pack(rows)) == normal(J)) == (not misses)
    return len(rows)


def moves(n, cover):
    # An original has no H. A local row has precisely one H.
    # The row identifier retains its distinct erased tuple.
    meta = dict(basis(n, cover))
    assert set.union(*cover) == set(range(n)) and len(cover) == len(set(map(tuple, map(sorted,cover))))
    assert all(cover)
    erase = {a: (tuple((c == 'D') for c in modes), a[0])
             for a, modes in meta.items()}
    assert len(set(erase.values())) == len(meta)
    rows = {(a, ()) for a in meta}
    peaks = [0,len(rows)]

    def measure(layer):
        peaks[0] = max(peaks[0],sum(H in x for _,x in layer))
        peaks[1] = max(peaks[1],len(layer))

    for j in range(n):
        dest = set()
        for a, x in rows:
            c = meta[a][j]
            if c == 'D':
                dest.add((a,x+II))
            elif c == 'A':
                assert a == ('t',j) and H not in x
                dest.add((a,x+HZ))
            elif H not in x:
                dest.add((a,x+II))
                dest.add((a,x+ZH))
            else:
                dest.add((a,x+ZI))
        assert all(x.count(H) <= 1 for a,x in dest)
        rows = dest
        measure(rows)
    m, edges = len(cover), sum(map(len,cover))
    assert sum(H in x for _,x in rows) == n+edges
    assert len(rows) == n+edges+1+m
    children = [set(),set()]
    for a,x in rows:
        if H not in x:
            assert a[0] in ('q','s') and x == II*n
            for layer in children:
                layer.add((a,x+(H,)))
        else:
            pos = 0 if a[0] == 't' else 1
            assert x.index(H) % 2 == pos
            children[pos].add((a,x+(B,)))
    assert list(map(len, children)) == [n+m+1,edges+m+1]
    for i, layer in enumerate(children):
        assert all(run(range(i,2*n,2),x,x[-1]) for a,x in layer)
        for j in list(range(i,2*n,2)) + [2*n]:
            measure(layer)
            assert all(x[j] != B for _,x in layer)
            layer = {(a,x) for a,x in layer if x[j] == T}
        assert not layer
    if n > m:
        assert peaks == [n+edges,n+edges+1+m]
    return tuple(peaks)


if __name__ == '__main__':
    local_rules()
    trials, packed = 0, 0
    for n in range(1,7):
        sites = list(range(n))
        families = [[set(sites)]]
        if n >= 3:
            families.append([set(sites)-{i} for i in range(n-1)])
        for cover in families:
            print(n, len(cover), sum(map(len,cover)), 'peaks', moves(n,cover))
            for order_of_calls in [sites, sites[::-1], sites+[0]] + [
                    sites[:i]+sites[i+1:] for i in sites]:
                do_pack = order_of_calls == sites or (n <= 3)
                trials += typed(n,cover,order_of_calls,do_pack)
                packed += do_pack
    print(trials, 'typed rows,', packed, 'packed equations')
