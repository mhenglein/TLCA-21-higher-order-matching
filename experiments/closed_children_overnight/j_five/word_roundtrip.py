"""One fifth-order example in both directions of Proposition 14.1.

Start with two pure before requests for one X. Read their shared packed
prefix, make the common restart, traverse one nested join, pay a split,
run the probes, then print a single X with full slots. Also test one
equation with repeated X. No search or decision procedure.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from choice_words import paired
from first_child import C, TYPES, LEFT as L, RIGHT as R
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P
from support import check_row

C2 = arrow(P, P, o)
U2 = arrow(C2, o)
C3 = arrow(P, P, P, o)
U3 = arrow(C3, o)
X = arrow(U2, o, o)
DIR = L, R
SITES = ("a", "before", "mark", "after")  # unary gap, then a guarded split


def k2(z):
    return K(K(z))


def supply(i, g):
    d = DIR[i]
    return lam([C2], lambda c: c(d, k2(g(lam([o], lambda v: c(k2(v), d))))))


def bad(g):
    return g(K(g(I)))  # pure second argument, a miss before and on shift


def packed(a, z):
    """Section 4 with two globals. The two encoders are eta expansions."""
    return lam([C3], lambda c: c(L, k2(a(lam([P, P], lambda r, s: c(R, r, s)))), k2(z)))


def dark(i, b):
    return packed(supply(i, lam([S], lambda _: b)), b)


def arms(r, s, b, damage=False):
    v = r(b, b)
    return s(v, b), s(v, b) if damage else s(b, v)


def initial(a, b, damage=False):
    return a(lam([P, P], lambda x, y:
                 a(lam([P, P], lambda r, s: x(*arms(r, s, b, damage))))))


def prefix(Y, b, damage=False):
    return Y(lam([P]*3, lambda d, x, y:
                 Y(lam([P]*3, lambda e, r, s:
                       d(x(b, b), e(r(b, b), x(*arms(r, s, b, damage))))))))


def edited(Y, b):
    """Keep right at the mode slot. Its left restart is x b b."""
    def run(n):
        return Y(lam([P]*3, lambda d, x, y: n(x, y, lam([o], lambda z: d(x(b, b), z)))))
    return lam([C], run)


def main(Y, b, damage=False):
    return lam(TYPES, lambda x, y, u:
               Y(lam([P]*3, lambda e, r, s:
                     u(e(r(b, b), x(*arms(r, s, b, damage)))))))


def side(b):
    return lam(TYPES, lambda x, y, u: u(x(b, b)))


def first(xs):
    return tuple(dict.fromkeys(xs))


def peel(code):
    """Read free unary sites with levels 2..5. The outer names are b and g or p."""
    word = []
    while 2 <= code[0] < 2 + len(SITES):
        word.append(SITES[code[0]-2])
        code, = code[1]
    return tuple(word), code


def child(i, b, e, r, s, a, front, mark, back, damage=False):
    # One lowering of the same syntax at every occurrence of the hole.
    return a(e(r(b, b), front(mark(back(arms(r, s, b, damage)[i])))))


def reading(i, values, damage=False):
    def body(b, p, *names):
        actual = {"L": L, "R": R, "H": k2(p), "D": k2(b)}
        return child(i, b, *(actual[v] for v in values), *names, damage=damage)
    word, end = peel(normal(lam([o, o]+[S]*4, body))[1])
    assert end in ((0, ()), (1, ()))
    return first(word), end[0]


def join(i):
    """Read C L (K2(C R d_i D)) D, then check the three success tests."""
    inclusions = []
    words = []

    def choose(q, slot):
        bword, miss = reading(i, q)
        raised = q[:slot] + "H" + q[slot+1:]
        vword, hit = reading(i, raised)
        assert not miss and hit and set(vword) <= set(bword)
        inclusions.append((vword, bword))
        return bword

    # The mode is queried at both calls. At L the second input is constant
    # at the result of the inner call. At R it suffices to finish at b.
    words.extend(choose("DDD", 0))
    words.extend(choose("LDD", 1))
    words.extend(choose("DDD", 0))
    last, hit = reading(i, "RDD")
    assert not hit
    words.extend(last)
    d = "LR"[i]
    menu = "LHD", "R" + d + "H", "RH" + d
    inner = set()
    for q in menu:
        test, hit = reading(i, q)
        assert hit
        inner.update(test)
    assert (first(words), inner) == (SITES, set(SITES))
    assert bool(reading(i, menu[-1], damage=True)[1]) == (i == 0)
    # Independently normalize the entire joined call with the four sites free.
    def actual(b, g, *sites):
        return packed(supply(i, g), bad(g))(lam([P]*3, lambda e, r, s:
                                                child(i, b, e, r, s, *sites)))
    w, answer = peel(normal(lam([o, G]+[S]*4, actual))[1])
    assert answer[0] == 1
    v, end = peel(answer[1][0])
    assert end == (6, ()) and first(w) == first(words) and set(v) == inner
    return first(words), inner, inclusions


@dataclass(frozen=True)
class Payment:
    # Slots in the edited block are x,y,u. One filling for each written site.
    gaps: tuple
    payer: int
    directions: tuple

    def check(self, displays):
        a, front, back = self.gaps
        sites = dict(zip(SITES, (a, front, (), back)))
        outputs = []
        assert len(displays) == len(self.directions)
        for i, (word, inner, inclusions) in enumerate(displays):
            assert self.payer in (0, 1) and self.directions[i][self.payer] == i
            def placements(seq):
                return tuple(j for site in seq for j in sites[site])
            # Strictly earlier on each reading. Membership and each cost
            # are covered even without counting the paid mark.
            assert self.payer in placements(word[:word.index("mark")])
            for support in (inner, *(s for both in inclusions for s in both)):
                if "mark" in support:
                    assert self.payer in placements(support)
            for left, right in inclusions:
                assert set(placements(left)) <= set(placements(right))
            outputs.append((first(placements(word)), set(placements(inner))))
        return outputs

    def written(self, Y, b, damage=False):
        """Print the actual variables at the placements. No test index is an input."""
        def callback(*slots):
            def diagonal(gap, rest):
                for j in reversed(gap):
                    rest = slots[j](*([rest] * (1 if j == 2 else 2)))
                return rest

            def leaf(e, r, s):
                a, front, back = self.gaps
                body = slots[self.payer](*(diagonal(back, z) for z in arms(r, s, b, damage)))
                return diagonal(a, e(r(b, b), diagonal(front, body)))
            return Y(lam([P]*3, leaf))
        return lam(TYPES, callback)


PLAN = Payment(((2,), (0,), ()), 0, ((0, 0, 0), (1, 0, 0)))


@lru_cache(None)
def probes(i, h, outer, test=None):
    """The whole list of first indices belongs in the test under g."""
    def run(b, g, z):
        def callback(x, y, u):
            def at(j, t):
                if j == 2:
                    return u(t)
                vs = [b, b]
                vs[h[j]] = t
                return (x, y)[j](*vs)
            v = z if test is None else g(lam([o], lambda t: at(test, t)))
            for j in reversed(outer):
                v = at(j, v)
            return v
        return paired(edited(dark(i, b), b), lam(TYPES, callback), side(b), b,
                      tuple(j+2 for j in h))
    return normal(lam([o, G, o], run))[1]


def menu_controls():
    """Remove one of the three requests on C. Each omission can give a miss."""
    for i, omitted in product(range(2), range(3)):
        def weaker(b):
            def callback(e, r, s):
                v = r(b, b)
                branches = s(v, v), v, s(b, b)
                return e(b if omitted == 0 else v, branches[omitted])
            return lam([P]*3, callback)

        for j in range(3):
            def test(b, p):
                high, dead, d = k2(p), k2(b), DIR[i]
                inputs = ((L, high, dead), (R, d, high), (R, high, d))
                return weaker(b)(*inputs[j])
            assert normal(lam([o, o], test))[1] == (int(j != omitted), ())
        check_row(lam([o, G], lambda b, g: packed(supply(i, g), bad(g))(weaker(b))), False)
    print("six failures after omitting one menu test")


def calculate():
    displays = [join(i) for i in range(2)]
    for i, (word, inner) in enumerate(PLAN.check(displays)):
        assert (word, inner) == ((2, 0), {2, 0})
        h = PLAN.directions[i]
        for n in range(len(word)+1):
            assert probes(i, h, word[:n]) == (2, ())  # z
        for j in inner:
            assert probes(i, h, word, j) == (1, ((3, ()),))  # g I, no emission
            assert probes(i, h, (), j) != (1, ((3, ()),))
        assert probes(i, PLAN.directions[1-i], word) == (0, ())
    print("two traversals, six support checks, six menu tests, one paid split")
    print("six outer passes and four inner passes, six negative probe controls")


def routes():
    """The unreduced callback and its tagged, path-reduced representative."""
    for i in range(2):
        def reduced(b, g, d, x, tags):
            a, c, l, r = tags
            def leaf(j):
                return g(lam([o], lambda v: DIR[i](v, b) if j == 0 else DIR[i](b, v)))
            return d(a(x(b, b)), c(x(l(leaf(0)), r(leaf(1)))))

        for e, j, k, inside in product(range(4), range(4), range(4), (False, True)):
            def run(b, g, p, full):
                source = lam([S], lambda _: b) if inside else g
                values = k2(b), k2(p if inside else g(I)), L, R
                d, x, y = (values[q] for q in (e, j, k))
                if not full:
                    return reduced(b, source, d, x, [I]*4)
                Y = packed(supply(i, source), bad(source))
                return Y(lam([P]*3, lambda m, r, s:
                             d(x(b, b), m(r(b, b), x(*arms(r, s, b))))))
            assert normal(lam([o, G, o], lambda *args: run(*args, False))) == normal(
                lam([o, G, o], lambda *args: run(*args, True)))

        def tagged(b, g, *tags):
            return dark(i, b)(lam([P]*3, lambda d, x, y: reduced(b, g, d, x, tags)))
        def expected(b, g, *tags):
            # Mode left is visited first. The source comes from mode right.
            return tags[0](tags[1](tags[2+i](g(I))))
        assert normal(lam([o, G]+[S]*4, tagged)) == normal(lam([o, G]+[S]*4, expected))
    print("256 callback comparisons at both levels and two tagged paths")


def coverage():
    for i in range(2):
        def check_restart(b, n):
            return edited(dark(i, b), b)(n)
        def reference(b, n):
            z = n(DIR[i], k2(b), I)
            return n(k2(z), k2(b), K(z))
        assert normal(lam([o, C], check_restart)) == normal(lam([o, C], reference))

        def shadow(b, x, y, u):
            return main(dark(i, b), b)(x, y, u)
        for r, s, v in product(range(4), range(4), range(3)):
            def both(b, p, original):
                z = (k2(b), k2(p), L, R)
                fun = shadow if original else lambda b, *args: side(b)(*args)
                return fun(b, z[r], z[s], (K(b), K(p), I)[v])
            assert normal(lam([o, o], lambda b, p: both(b, p, True))) == normal(
                lam([o, o], lambda b, p: both(b, p, False)))
    print("two open restart identities and 96 full side assignments")


def equation(x):
    return pack([lam([o, G], lambda spare, g: x(supply(j, g), bad(g))) for j in range(2)])


def solve_by(plan):
    """Use one directed split. All side and branch occurrences of x stay bound."""
    def candidate(a, b):
        y = packed(a, b)
        return paired(edited(y, b), plan.written(y, b), side(b), b, None)
    return lam([U2, o], candidate)


def variations():
    # Search just this finite box of schedules, independent of the input term.
    # Both directions at y are arbitrary until a placement tries to use y.
    raw = ("", "0", "1", "2", "02", "20", "00")
    gaps = [tuple(map(int, w)) for w in raw]
    displays = [join(i) for i in range(2)]
    tried = realized = without_front = alternate = 0
    for (a, front, back), j in product(product(gaps, repeat=3), (0, 1)):
        if j not in a + front:
            continue
        tried += 1
        plan = Payment((a, front, back), j, ((0, 0, 0), (1, 1, 0)))
        def allowed(i, word, inner):
            h = plan.directions[i]
            return (all(probes(i, h, word[:k]) == (2, ()) for k in range(len(word)+1))
                    and all(probes(i, h, word, r) == (1, ((3, ()),)) for r in inner))
        if not all(allowed(i, *pair) for i, pair in enumerate(plan.check(displays))):
            continue
        ans = solve_by(plan)
        assert ans.ty == X
        for i in range(2):
            check_row(lam([o, G], lambda spare, g: ans(supply(i, g), bad(g))), True)
        assert normal(equation(ans)) == normal(J)
        realized += 1
        without_front += int(not front)
        alternate += int((a, front, back) != PLAN.gaps)
    assert 0 < without_front < realized < tried and alternate > 0
    print(tried, "eligible payment choices,", realized, "accepted and printed,",
          without_front, "with empty front guard")


def terms():
    # Closing the unknown is only a device for substitution and quoting.
    t = lam([X], equation)
    assert t.ty == arrow(X, J.ty)
    def uses(node, depth=0):
        h, children = node
        if h == 0:
            yield depth
        for child in children:
            yield from uses(child, depth + int(h == 0))
    assert list(uses(normal(t)[1])) == [0, 1, 1, 2, 2]
    for stage, damage in product(("original", "prefix", "edited", "printed"), (False, True)):
        def candidate(a, b):
            y = packed(a, b)
            if stage == "original":
                return initial(a, b, damage)
            if stage == "prefix":
                return prefix(y, b, damage)
            if stage == "edited":
                return edited(y, b)(main(y, b, damage))
            return paired(edited(y, b), PLAN.written(y, b, damage), side(b), b, None)
        term = lam([U2, o], candidate)
        assert term.ty == X
        for i in range(2):
            row = lam([o, G], lambda spare, g: term(supply(i, g), bad(g)))
            check_row(row, not (damage and i == 1))
        assert (normal(t(term)) == normal(J)) == (not damage)
    print("16 pure applications in three evaluators and 8 products at J")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert tuple(map(order, (o, P, C2, C3, U2, U3, X, J.ty))) == (1, 2, 3, 3, 4, 4, 5, 4)
    routes()
    coverage()
    menu_controls()
    calculate()
    terms()
    variations()
