"""Sharp packing capacity (CP1) in §23.3. Python 3.9+.

Use different subtree depths in the same preorder code. Verify open
recovery at all feasible arity multisets for m <= 3. Compute the full
probe table with independent ground replies for the incompatibility test.
"""
from functools import lru_cache
from itertools import product
from math import prod

from both_codes import unused
from bounded_returns import P, Term, arrow, b, lam, normal, o, validate
from prefix_three import L, R
from uniform import const


def count(m):
    return prod((m-j)**(2**j) for j in range(m))


def ty(k):
    return arrow(arrow(*([P]*k), o), o)


def preorder(m, start=()):
    if len(start) < m:
        yield start
        yield from preorder(m, start+(0,))
        yield from preorder(m, start+(1,))


@lru_cache(None)
def trees(m):
    nodes = tuple(preorder(m))

    def go(t):
        if len(t) == len(nodes):
            yield t
        else:
            p = nodes[len(t)]
            for j in unused(m, p, dict(zip(nodes, t))):
                yield from go(t+(j,))
    book = tuple(go(()))
    assert len(set(book)) == len(book) == count(m)
    return book


def allocation(m, arities):
    """Align the stops from large to small, keeping the input order."""
    remaining = trees(m)
    out = [None]*len(arities)
    for i in sorted(range(len(arities)), key=lambda a: -arities[a]):
        k = arities[i]
        if k > m or not remaining:
            return None
        h = 2**m-2**k
        pref = remaining[0][:h]
        nxt = tuple(v for v in remaining if v[:h] != pref)
        assert len(remaining)-len(nxt) == count(k)
        remaining = nxt
        out[i] = pref
    assert len(remaining)+sum(map(count, arities)) == count(m)
    return tuple(out)


def program(m, terminals):
    """A history ends in either a ground reply or a parameter call."""
    nodes = tuple(preorder(m))
    targets = {c[:j] for c in terminals for j in range(len(c))}
    assert targets.isdisjoint(terminals)

    def serve(c):
        def step(hist):
            if hist in terminals:
                u = terminals[hist]
                if u.ty == o:
                    return u
                k = m-len(nodes[len(hist)])
                assert u.ty == ty(k)
            elif hist not in targets:
                return b
            a = nodes[len(hist)]
            labels = dict(zip(nodes, hist))
            path = {labels[a[:h]]: (L, R)[d] for h, d in enumerate(a)}
            allowed = unused(m, a, labels)

            def send(*xs):
                table = {**path, **dict(zip(allowed, xs))}
                return c(*(table[j] for j in range(m)))
            if hist in terminals:
                assert a == (1,)*(m-k)
                return u(lam([P]*k, send))
            return send(*(const(step(hist+(j,))) for j in allowed))
        return step(())
    return lam([ty(m)[0]], serve)


def probe(m, hist, k=0, arg=None):
    labels = dict(zip(preorder(m), hist))

    def body(*fs):
        def read(p):
            if len(p) == m:
                return b
            if p not in labels:
                assert k > 0 and p == (1,)*(m-k)
                return arg(*(fs[j] for j in unused(m, p, labels)))
            return fs[labels[p]](read(p+(0,)), read(p+(1,)))
        return read(())
    return lam([P]*m, body)


def close(t, variables):
    for v in reversed(variables):
        t = Term(arrow(v.ty, t.ty), 'lam', v, t)
    return normal(t)


def table(m):
    book = trees(m)
    letters = [Term(o, 'var') for _ in book]
    u = program(m, dict(zip(book, letters)))
    validate(u, set(letters) | {b})
    for j, hist in enumerate(book):
        idx, rest = close(u(probe(m, hist)), letters+[b])[1]
        assert not rest and idx == j
    print('full tests on free ground replies', m, len(letters))


def verify(m, ks):
    hist = allocation(m, ks)
    assert (hist is not None) == (sum(map(count, ks)) <= count(m))
    if hist is None:
        return False
    names = [Term(ty(k), 'var') for k in ks]
    u = program(m, dict(zip(hist, names)))
    validate(u, set(names) | {b})
    for a, code, k in zip(names, hist, ks):
        callback = Term(a.ty[0], 'var')
        test = u(probe(m, code, k, callback))
        ctx = names+[callback, b]
        assert close(test, ctx) == close(a(callback), ctx)
    return True


def exhaustive(m):
    n = count(m)
    ok = checks = rejected = 0
    bounds = [range(2+n//count(k)) for k in range(1, m+1)]
    for counts in product(*bounds):
        ks = tuple(k for k, r in enumerate(counts, 1) for _ in range(r))
        if not ks:
            continue
        if verify(m, ks):
            ok += 1
            checks += len(ks)
        else:
            rejected += 1
    assert not verify(m, (m+1,))
    print('arity, feasible multisets, recoveries, infeasible controls',
          m, ok, checks, rejected+1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for slots in (1, 2, 3, 4):
        table(slots)
        if slots <= 3:
            exhaustive(slots)
    sample = (1, 2, 3, 1)+(2,)*4+(3,)*46
    assert sum(map(count, sample)) == count(4)
    assert verify(4, sample)
    assert not verify(4, sample+(1,))
    print('mixed four-slot example at capacity, names', len(sample))
