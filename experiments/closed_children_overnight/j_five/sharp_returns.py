"""Tests for the sharp number of new returns, with real typed requests.

Run python3 -B sharp_returns.py. Python >= 3.9, no third-party libraries.
"""
from itertools import product

from bounded_returns import BEFORE, Search, Term, arrow, b, domains, g, lam, o, order, require


def slot_type(s):
    return arrow(*([o]*s), o)


def cb_type(arities):
    return arrow(*(slot_type(s) for s in arities), o)


def full(arities):
    total = 0
    for s in sorted(arities):
        total = 1 + s * total
    return total


def bound(ty):
    if order(ty) > 5:
        raise ValueError("requires order <= 5")
    return max((sum(full(len(domains(a)) for a in domains(c)) for c in domains(y))
                for y in domains(ty)), default=0)


def addresses(arities):
    """(slot, earlier slot/arm pairs) at every node, including nullary heads."""
    ranked = sorted(range(len(arities)), key=lambda j: -arities[j])
    def visit(path):
        if len(path) < len(ranked):
            j = ranked[len(path)]
            yield j, path
            for d in range(arities[j]):
                yield from visit(path+((j, d),))
    yield from visit(())


def local(s, value):
    return lam([o]*s, lambda *xs: value if isinstance(value, Term) else xs[value])


def force(blocks):
    """A closed supply except for b,g. Thread the fresh binder through all nodes."""
    def body(*cs):
        def compose(z):
            for c, arities in zip(cs, blocks):
                for j, path in addresses(arities):
                    earlier = dict(path)
                    z = c(*(local(s, z if a == j else earlier.get(a, b))
                            for a, s in enumerate(arities)))
            return z
        return g(lam([o], compose))
    return lam(tuple(map(cb_type, blocks)), body)


def trial(blocks, q):
    y = force(blocks)
    types = y.ty, slot_type(q), o
    rows = [(BEFORE, (y, local(q, i), b)) for i in range(q)]
    assert bound(arrow(*types, o)) == sum(map(full, blocks))
    return types, rows


def maximum(arities):
    """Dynamic maximum over all choices of the next slot, before sorting."""
    values = {(): 0}
    def rec(s):
        if s not in values:
            values[s] = max(1 + a*rec(s[:i]+s[i+1:]) for i, a in enumerate(s))
        return values[s]
    return rec(arities)


def sizes():
    count = 0
    for n in range(6):
        for seq in product(range(5), repeat=n):
            k = full(seq)
            assert k == maximum(seq) == len(list(addresses(seq)))
            assert (2*k+1)**5 <= 32*4**(1+sum(1+s for s in seq))
            count += 1
    # All slot costs <= 100, allowing arbitrary arity and several callbacks.
    # f[n] permits a single callback with n arrows. y[n] includes the
    # callback arrows at the global but not the outer arrow of the unknown.
    f, y = [0], [0]
    for n in range(1, 101):
        f.append(max(1 + s*f[n-1-s] for s in range(n)))
        y.append(max(f[j] + y[n-1-j] for j in range(n)))
        assert (1+y[n])**5 <= 4**(n+1)
        if n >= 2 and n % 5 == 2:
            assert y[n] >= (4**((n-2)//5+1)-1)//3
    print('arities:', count, 'lists and 100 arrow budgets')


def callbacks():
    # Independent least closure under all term constructors, with
    # repetitions. Here the new code removes a slot in each arm instead.
    from rows import tables, at, N
    engine = Search(100_000)
    for w, ref in zip((1, 0), tables()):
        masks = {}
        for (now, later) in engine.callback(cb_type((2,1)), w):
            mask = sum(at(*x) for x in now)
            if not w:
                mask |= sum(at(*x) for x in later) << N
            masks[mask] = 1
        assert set(masks) == set(ref)
    print('tables: 24 inside and 45 before, exact agreement with rows.py')


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    sizes()
    callbacks()
    cases = [
        ((),), ((0,),), ((1,),), ((1,0),), ((0,1),), ((2,1),), ((1,2),),
        ((2,0),), ((1,1,1),), ((2,2),), ((3,1),), ((2,1,0),), ((3,1,0),),
        ((2,1), (1,)), ((1,), (0,), (2,)), ((2,), (), (1,))
    ]
    count = 0
    for blocks in cases:
        for q in (1, 2, 3):
            types, rows = trial(blocks, q)
            k = q*sum(map(full, blocks))
            require(types, rows, k, pure=True, fuel=2_000_000)
            count += 1
    types, rows = trial(((2,2), (2,1)), 2)
    require(types, rows, 12, pure=True, fuel=2_000_000)
    for n in range(1,6):
        types, rows = trial(((1,),)*n, 1)
        require(types, rows, n, pure=True)
        require(types, rows, 1, pure=True, node_only=True)
    print('PASS:', count+1, 'sharp cut cases and five paired node/cut checks')


if __name__ == '__main__':
    main()
