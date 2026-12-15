"""Two-request compression in two.md. Small independent closures and typed examples."""
from itertools import combinations, product
from cuts import branches
from rows import G, K, I, S, J, lam, o, arrow, order, check_row, normal
from replay import pack


def proxy(arities, originals, returns, i):
    # u original is optional. v is always the last original.
    if originals[-1][i] or any(not r[i] for r in returns):
        return False
    if len(originals) == 2 and originals[0][i] < 2:
        return False
    for a in range(arities[i]):
        children = [r + (0,) for r in returns if r[i] == a+2]
        if len(originals) == 2 and originals[0][i] == a+2:
            # Only this one variable of the z block can supply a pin.
            children.append(originals[0] + (1,))
        if branches(children) is None:
            return False
    return True


def closure(arities, originals, returns, switch):
    # h:S is identity on u. At v it is constant green (switch)
    # or identity. d:G is g on u-original and on v when not switch.
    # At a return d is constantly b. d I thus gives all possible
    # successes of d at once. Close ground answers without compression.
    rows = originals + returns
    v = 1 << (len(originals) - 1)
    source = (1 if len(originals) == 2 else 0) | (0 if switch else v)
    tables = {0, source}
    goal = (1 << len(rows)) - 1
    masks = []
    for j, ar in enumerate(arities):
        masks.append(tuple(sum(1 << i for i, r in enumerate(rows) if r[j] == a+1)
                           for a in range(ar+1)))
    while True:
        prev = list(tables)
        if switch:
            tables.update(v | x for x in prev)
        for hit, *ps in masks:
            parts = [{m & x for x in prev} for m in ps]
            tables.update(hit | sum(q) for q in product(*parts))
        if goal in tables:
            return True
        if len(tables) == len(prev):
            return False


def small():
    arities = (2, 1, 1)
    options = [(1, 2, 0), (1, 0, 2), (2, 1, 0), (2, 2, 1), (3, 0, 1),
               (3, 1, 2), (0, 1, 2), (0, 2, 1)]
    yes = no = trials = 0
    v = (0, 0, 0)
    for u in [None, (2, 2, 2), (3, 2, 0), (0, 2, 2), (2, 0, 0)]:
        originals = [v] if u is None else [u, v]
        for rs in combinations(options, 4 if u is None else 3):
            for switch in (True, False):
                real = closure(arities, originals, list(rs), switch)
                reduced = False
                for i in range(3):
                    if not proxy(arities, originals, rs, i):
                        continue
                    new = [r + (r[i],) for r in originals]
                    reduced |= closure(arities + (arities[i],), new, [v + (1,)], switch)
                    trials += 1
                assert reduced == real, (rs, originals, switch)
                yes += real
                no += not real
    assert yes and no
    print(trials, 'admitted proxies,', yes, 'yes,', no, 'no at mixed cuts')
    return yes + no


def chain(functions, x):
    for f in reversed(functions):
        x = f(x)
    return x


def pair(k):
    c = arrow(*([S]*k), o)
    a = arrow(c, o)
    x = arrow(a, S, G, o)
    assert [order(t) for t in (c, a, x, J.ty)] == [3, 4, 5, 4]

    def solve(y, h, d):
        def use(*fs):
            slots = list(fs)
            if reverse:
                slots.reverse()
            return h(chain(slots, d(I)))
        return y(lam([S]*k, use))

    def given(b, g):
        z = K(b)
        def more(m):
            ans = m(*([I]*k))
            for j in reversed(range(k)):
                ans = m(*([I]*j + [K(ans)] + [z]*(k-j-1)))
            return ans
        if which == 0:
            return w(lam([c], more), I, g)
        return w(lam([c], lambda m: m(*([z]*k))), K(g(I)), lam([S], lambda f: b))

    for reverse in (False, True):
        w = lam([a, S, G], solve)
        assert w.ty == x
        tests = []
        for which in (0, 1):
            tests.append(lam([o, G], given))
            check_row(tests[-1], bool(which) or not reverse)
        assert (normal(pack(tests)) == normal(J)) == (not reverse)

    # Compare the open proxy on each of its rows by instantiating it.
    def check(b, g):
        z = K(b)
        def body(p):
            if index == -1:
                slots = [I]*k
            elif index == -2:
                slots = [z]*k
            else:
                slots = [I]*index + [K(p)] + [z]*(k-index-1)
            return chain(slots, p if index < 0 else b)
        return g(lam([o], body))

    for index in range(-2, k):
        check_row(lam([o, G], check), index != -2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    count = small()
    sizes = (2, 3, 5, 8)
    for k in sizes:
        pair(k)
    print('PASS:', count, 'mixed cuts, 16 typed rows, 8 products and 26 proxy tests')
