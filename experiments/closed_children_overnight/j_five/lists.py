"""Small typed and geometric checks for lists.md. Python 3.9+."""
from itertools import product, permutations

from insertion import observe, scan
from joint import C
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word

Y = arrow(S, S, C, o)


def supply(t, b, f, h, c):
    if t == 'q':
        return c(I, lam([o], lambda x: f(h(x))))
    if t == 't':
        return c(I, K(f(h(b))))
    assert t == 's'
    return c(f, h)


def tables():
    checked = 0
    emit = [set(), set()]
    for t in 'qts':
        tab = {}
        for rho in codes(2):
            obs = observe(2, lambda b, p, z, f, h: supply(
                t, b, f, h, lam([S, S], lambda *v: word(rho, v, z))))
            tab[rho] = obs
            if t == 's':
                assert obs == (rho, 'I')
            elif 1 in rho:
                assert obs == ((0, 1), 'Z' if t == 't' else 'I')
            else:
                assert obs == ((), 'I')
            assert scan(tab, [('v', j) for j in rho], 'I') == (
                tuple(('w', j) for j in obs[0]), obs[1])
            if rho:
                emit[rho[-1]].add(tuple(x for x in obs[0]
                                        if x not in tab[rho[:-1]][0]))
            checked += 1
    assert emit == [{(),(0,)}, {(0,1),(1,)}]
    print(checked, "open tables and first lists at each index")


def comp(fs):
    return lam([o], lambda z: word(range(len(fs)), fs, z))


def witness(bound, adjust=None):
    # Each right slot takes the next mark. At block j, place
    # all auxiliary left slots before the permanent left slots.
    n = len(bound)

    def root(y, e, *values):
        def lower(i, right, first, extras):
            j = i-1
            prefix = []
            if adjust is not None:
                prefix = [extras[k] for k in range(j+1, n) if adjust[k] == i]
            old = [first[k] for k in range(j+1, n) if bound[k] == i]
            marker = comp(prefix+old+[right])
            if not i:
                return e(marker)

            def body(u, v):
                if adjust is None:
                    return lower(j, v, {**first, j:u}, extras)
                return y(values[j], I, lam([S, S], lambda x, _:
                         lower(j, v, {**first, j:u}, {**extras, j:x})))
            return y(values[j], marker, lam([S,S], body))

        return lower(n, values[-1], {}, {})
    return lam([Y, arrow(S,o)]+[S]*(n+1), root)


def inside(x, t, b, z, values):
    y = lam([S,S,C], lambda f, h, c: supply(t, b, f, h, c))
    return x(y, lam([S], lambda a: a(z)), *values)


def reading(x, n, t):
    return observe(n+1, lambda b, p, z, *v: inside(x, t, b, z, v))


def syntax_tests():
    tested = shifted = packed = rows_checked = 0
    assert order(Y) == 4 and order(J.ty) == 4
    for n in range(1,5):
        base = tuple(range(n+1))
        for bnd in product(*(range(i+1) for i in range(n))):
            for adj in [None] + list(product(*(range(i+1) for i in bnd))):
                x = witness(bnd, adj)
                assert order(x.ty) == 5
                assert reading(x,n,'t') == (base,'Z')
                key = (adj or bnd).__getitem__
                pi = tuple(sorted(range(n), key=key)) + (n,)
                assert reading(x,n,'s') == (pi,'I')
                tested += 1
                if adj is not None and adj != bnd:
                    shifted += 1
                if adj is not None and adj != tuple(0 for _ in bnd):
                    continue
                family = []
                for t in 'qts':
                    def row(b,g,p):
                        if t == 'q':
                            y = lam([S,S,C], lambda f,h,c: supply('q', b,f,h,c))
                            return x(y, lam([S],lambda a:g(a)), *([I]*(n+1)))
                        # Set all prefix letters before the final h to I.
                        # The last one must still be used at the stop.
                        return inside(x, t, b, b, [I]*n+[K(p)])
                    entry = read(row, t!='q')
                    check_row(entry, True)
                    rows_checked += 1
                    family.append(entry)
                assert normal(pack(family)) == normal(J)
                packed += 1
    # An additional later copy cannot postpone the existing one.
    bnd, adj = (0,1,0), (0,1,1)
    x = witness(bnd, adj)
    assert reading(x,3,'s') == ((0,2,1,3),'I')
    assert reading(witness(adj),3,'s') == ((0,1,2,3),'I')
    print(tested, "two-reader terms,", shifted, "strict adjustments,",
          rows_checked, "rows by two evaluators,", packed, "packed J tests")


# Two old centres read on all three tracks. On track 0 or 1 the
# corresponding centre comes last and stops. Track 2 passes.
PATHS = ((1,2,0), (0,2,1), (2,0,1))
# Common order at each local position. Name 2 may occur on either
# side of each chosen mark (0 at 0, 1 at 1) in the different tests.
ABSENT = 99


def options(t, orders):
    for origin in product((-1,0,1,2), repeat=3):
        if t < 2 and origin[t] != t:
            continue
        lists = {j: tuple(a for a in orders[j] if origin[a] == j) for j in PATHS[t]}
        if t < 2:
            through = lists[t].index(t)+1
            lists[t] = lists[t][:through]
        yield lists


def response(t, lists, shown):
    # Position 4i for a new block, 4i+1 for the right number.
    result = [ABSENT]*3
    for i, j in enumerate(PATHS[t]):
        if j == t and t < 2 and j not in shown:
            break
        for name in lists[j]:
            result[name] = 4*i+int(j < 2 and j not in shown)
    return tuple(result)


def check_lists(layout, orders, stable):
    hidden = [response(t,x,()) for t,x in enumerate(layout)]
    revealed = [response(t,x,(0,1)) for t,x in enumerate(layout)]
    seeds = []
    for e in (0,1):
        alone = [response(t,x,(e,)) for t,x in enumerate(layout)]
        names = orders[e] if not stable else orders[e][:orders[e].index(e)+1]
        for v in names:
            tracks = {t for t,x in enumerate(layout) if v in x[e]}
            if not tracks:
                continue
            # The additional coordinates of an isolated block have
            # the same earlier witness as the fully hidden comparison.
            for t in range(3):
                if t in tracks:
                    assert alone[t][v] == revealed[t][v]
                    assert hidden[t][v] == (ABSENT if t == e else alone[t][v]+1)
                else:
                    assert alone[t][v] == hidden[t][v]
            seeds.append((e, v, tracks, [row[v] for row in alone]))
    # Show the two, one, or neither mark. Earlier blocks of a retained
    # centre always stay. All blocks at a change are shown.
    for bits in product(range(3), repeat=2) if stable else [(2,2)]:
        recovered = list(map(list, hidden))
        for e, v, tracks, numbers in seeds:
            if not bits[e] or v == e and bits[e] == 1:
                continue
            for t, p in enumerate(numbers):
                recovered[t][v] = min(recovered[t][v], p)
        for t,x in enumerate(layout):
            for v in range(3):
                visible = hidden[t][v]
                for e in (0,1):
                    if v not in x[e]:
                        continue
                    keep = (not stable or bits[e] and
                            (orders[e].index(v) < orders[e].index(e) or
                             v == e and bits[e] == 2))
                    if keep:
                        visible = revealed[t][v]
                assert recovered[t][v] == visible
    return len(seeds)


def comparisons():
    n = stable = several = 0
    orders = tuple(permutations(range(3)))
    for l,r in [(orders[0], orders[2]), (orders[4], orders[5]), (orders[5], orders[1])]:
        order = (l,r,(0,1,2))
        rows = [list(options(t,order)) for t in range(3)]
        for layout in product(*rows):
            same = all(e in x[e] for x in layout for e in (0,1))
            several += check_lists(layout, order, same) > 2
            stable += same
            n += 1
    assert several and stable and stable < n
    print(n,"three-track list comparisons,",stable,"stable,",several,"with extra blocks")


if __name__ == "__main__":
    tables()
    syntax_tests()
    comparisons()
