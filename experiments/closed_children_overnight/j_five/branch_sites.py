"""Finite tests for branch_sites.md. Python 3.9+, local typed checker."""
from functools import lru_cache
from itertools import product

from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from support import check_row, exact


# A tree is b, p or a formal parameter with one child per ground argument.
D, H, L, R = range(4)
C_AR = (2, 1)
LINK_AR = (3, 0, 0)


@lru_cache(None)
def trees(arities, used=(), inside=True):
    out = [D, H] if inside else [D]
    for i, a in enumerate(arities):
        if i not in used:
            sub = trees(arities, used+(i,), inside)
            out.extend((i,)+xs for xs in product(sub, repeat=a))
    return tuple(out)


def at(tree, vals, trace=None):
    while isinstance(tree, tuple):
        i = tree[0]
        if vals[i] < L or len(tree) == 1:
            return vals[i]
        if trace is not None:
            trace.append(i)
        tree = tree[vals[i]-1]
    return tree


def prefix(seq):
    t = H
    for s in reversed(seq):
        t = (0, t, D) if s == 0 else (1, t)
    return t


def bracket(d, l, r):
    """d (lambda a b w. d pi2 a b) l r, on bits or free names."""
    if not isinstance(d, tuple) or d[0]:
        return at(d, (D, l, r))
    a, b = (at(e, (D, l, r)) for e in d[1:3])
    return at(d, (R, a, b))


def prune(tree, keep, path=()):
    if path not in keep or not isinstance(tree, tuple):
        return D
    return (tree[0],)+tuple(prune(v, keep, path+(a,)) for a, v in enumerate(tree[1:]))


def compatible(a, b):
    # The dark tree a and the inside tree b never select different heads.
    return a == D or b == D or (b != H and a[0] == b[0] and
                                all(compatible(i, j) for i, j in zip(a[1:], b[1:])))


def scope(a):
    addresses = [(), (0,), (1,), (2,)]
    if bracket(a, L, D) != L:
        return ()
    used = tuple(j for j in addresses if bracket(prune(a, set(addresses)-{j}), L, D) == D)
    assert bracket(prune(a, set(used)), L, D) == L
    return used


def supply(t, c, d):
    r = bracket(d, L, D)
    if t == 0:
        return at(c, (D, bracket(d, at(c, (L, L)), D)))
    return at(c, (at(c, (L, r)), D))


def compare():
    pairs = wins = active = total = partial = 0
    examples = set()
    for t, c, d in product((0, 1), trees(C_AR), trees(LINK_AR)):
        pairs += 1
        if not supply(t, c, d):
            continue
        wins += 1
        # The actual upper supply has a nested c. In its D slots all b become p.
        assert at(c, (L, bracket(d, L, at(c, (H, H)))))
        walk = []
        assert at(c, (L, bracket(d, L, H)), walk)
        # Every success at t=0 has a passing test with the binary slot missed.
        if t == 0:
            assert at(c, (D, H))
        for a in trees(LINK_AR, inside=False):
            if not compatible(a, d):
                continue
            for k in range(len(walk)+1):
                seq = tuple(walk[:k])
                if 1 in seq:
                    visited = scope(a)
                    if not visited:
                        continue
                    active += 1
                    small = prune(a, set(visited))
                    partial += small != a
                    assert prune(d, set(visited)) == small
                    examples.add((a, visited))
                else:
                    small = D
                assert supply(t, prefix(seq), small)
                total += 1
    return pairs, wins, total, active, partial, len(examples)


# Tree expansion at a final argument with slots P,P,o,o.
# Letters a,b,c are the two navigation tests and the last ground slot.
def words(t):
    return ((1, 0), (0, 2, 1))[t]


def track(t):
    steps = [(0, 1, 2), (0, 1, 3), (0, 4)]
    return [j for s in words(t) for j in steps[s]]


def tag_check():
    # Five labels for the five nodes, each a unary that can transmit or stop.
    checked = changed = 0
    for t, vals in product((0, 1), product(range(3), repeat=5)):
        def result(w):
            return next((vals[i] for i in w if vals[i] != L), H)

        w = track(t)
        kept = list(dict.fromkeys(w))
        for parents in (False, True):
            row = read(lambda *args: marked(t, vals, parents, *args), 1)
            check_row(row, bool(result(w)))
        assert result(w) == result(kept)
        ancestors = [(), (0,), (0, 1), (0, 1), (0,)]
        assert result(w) == result([k for j in w for k in ancestors[j]+(j,)])
        changed += result(w) != result(sorted(set(w)))
        checked += 1
    return checked, changed

P3 = arrow(o, o, o, o)
LINK = arrow(P3, o, o, o)
END = arrow(P, P, o, o, o)
TYPES = (arrow(C, o), arrow(C, LINK, o), arrow(END, o), o)
SECOND = lam([o, o, o], lambda a, b, w: b)


def enter(d, l, r):
    return d(lam([o, o, o], lambda a, b, w: d(SECOND, a, b)), l, r)


def globals_at(i, b, g, p):
    db, ds = K(K(b)), K(b)

    def z(c):
        if i == 0:
            return c(left, I)
        if i == 1:
            return c(right, ds)
        if i == 2:
            return c(left, ds)
        return c(db, K(c(left, I)))

    def body(c, d):
        if i == 0:
            return c(left, lam([o], lambda v: enter(d, v, c(db, ds))))
        if i == 1:
            return c(lam([o, o], lambda l, r: enter(d, c(db, ds), r)), ds)
        if i == 2:
            return c(db, K(enter(d, c(left, I), b)))
        return c(K(K(c(left, lam([o], lambda v: enter(d, v, b))))), ds)

    def final(e):
        def x(l, r):
            return e(left, left, l, r)

        def u(v):
            return e(left, right, v, b)

        def h(v):
            return e(right, db, v, b)

        if i == 0:
            return g(lam([o], lambda v: u(h(x(v, b)))))
        if i == 1:
            return g(lam([o], lambda v: x(b, v)))
        if i == 2:
            return u(x(p, b))
        return x(h(u(p)), b)
    return lam([C], z), lam([C, LINK], body), lam([END], final), b


def answer(a, b, w, omit):
    def term(z, y, final, spare):
        def outer(j, h):
            def links(f, l, r):
                args = (j(l, r), l, r, spare)
                return f(args[a], args[b], args[w])

            def inner(x, u):
                def end(f, q, l, r):
                    return f(q(x(l, r), l if omit & 1 else u(l)), l if omit & 2 else h(l))
                return final(lam([P, P, o, o], end))
            return y(lam([P, S], inner), lam([P3, o, o], links))
        return z(lam([P, S], outer))
    return lam(TYPES, term)


def typed():
    assert list(map(order, TYPES)) == [4, 4, 4, 1]
    count = 0
    wins = set()
    for a, b, w, mask in product(range(4), repeat=4):
        x = answer(a, b, w, mask)
        assert x.ty == arrow(*TYPES, o) and order(x.ty) == 5
        success = True
        for i in range(4):
            row = read(lambda *args: x(*globals_at(i, *args)), int(i >= 2))
            ok = exact(row)
            check_row(row, ok)
            count += 1
            success &= ok
        if success:
            wins.add((a, b, w, mask))
    return count, wins

def marked(t, vals, add_parents, b, g, p):
    def e(f, q, l, r):
        def tag(i, value):
            if add_parents:
                path = [(0,), (0, 1), (0, 1, 2), (0, 1, 3), (0, 4)][i]
            else:
                path = (i,)
            for j in reversed(path):
                value = (b, p, value)[vals[j]]
            return value
        return tag(0, f(tag(1, q(tag(2, l), tag(3, l))), tag(4, l)))
    return globals_at(2+t, b, g, p)[2](lam([P, P, o, o], e))


if __name__ == "__main__":
    c = compare()
    assert c == (3264, 737, 8831, 81, 36, 4)
    print("pairs, hits, prefix checks, link uses, nontrivial cuts, distinct footprints", c)
    t = tag_check()
    assert t == (486, 8)
    print("tag assignments, sorting errors", t)
    n, ok = typed()
    assert n == 1024 and ok == {(a, b, w, 0) for a, b in ((0, 0), (1, 0), (0, 1))
                               for w in range(4)}
    print("typed tag and variant rows, successful variants", t[0]*2, n, len(ok))
