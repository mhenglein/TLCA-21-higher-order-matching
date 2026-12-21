"""Arithmetic of the three-slot input classes in §23.3 (IP).
Use Python 3.9+ without optimization. No enumeration of three-slot lists.
"""
from functools import lru_cache
from itertools import permutations, product
from math import comb, perm


def e(n):
    return sum(perm(n, l) for l in range(n+1))


class Tables:
    def __init__(self, allow):
        self.allow = allow

    def N(self, n, r=0):
        return 1+r+self.allow*2**n+(n*self.H(n, r) if n else 0)

    def H(self, n, r=0):
        assert n >= 1
        return self.N(n-1, r+2)+2*e(n-1)

    def K(self, n, r=0):
        assert n >= 2
        return self.H(n-1, r+2)+2*e(n-2)

    def L(self, n, r=0, extra=0):
        x = self.N(n+2, r)+e(n+2)*extra
        y = 2*sum(perm(n, l)*(self.H(n+2-l, r+2*l)+e(n+1-l)*extra)
                  for l in range(n+1))
        return x*x+2*x*y+(2*e(n))**2

    def M(self, n, r=0, extra=0):
        guards = 1+self.allow*(2**n+(1+2**(n+2))**2-1)
        return guards+r+extra+self.L(n, r, extra)+(n*self.J(n, r, extra) if n else 0)

    def J(self, n, r=0, extra=0):
        assert n > 0
        return self.M(n-1, r+2, extra+2)

    def missing(self, outer, protected):
        # One inactive B arm in a B-headed field. When outer=True,
        # the opposite field is literal, so we see it through a C head.
        empty = self.H(4) if outer else self.N(4)
        head = self.K if outer else self.H
        return empty if protected else empty+2*sum(
            perm(2-int(outer), l)*head(4-l, 2*l) for l in range(3-int(outer)))

    def options(self):
        # None=no projection, int=literal, tuple=B headed.
        # Each B arm is None or (direction of return, word on D).
        a = (None,)+tuple((d, w) for d in range(2) for l in range(3)
                          for w in permutations(range(2), l))
        return (None, 0, 1)+tuple(t for t in product(a, repeat=2) if any(t))

    @lru_cache(None)
    def row(self, f, other):
        if f is None:
            return self.M(2)
        if isinstance(f, int):
            return self.J(2) if other is None else 1
        a = 1
        nonempty = 0
        for j, elem in enumerate(f):
            if elem is None:
                continue
            l = len(elem[1])
            nonempty += int(l > 0)
            if other is None or isinstance(other, tuple) and other[j] is None:
                a *= self.H(4-l, 2*l)
        if None not in f:
            return a*(1+nonempty)

        def one(protected):
            count = self.missing(False, protected)
            if isinstance(other, int):
                count *= self.missing(True, protected)
            return count
        return a*(one(False)+nonempty*one(True))

    def tally(self, flags=0):
        choices = self.options()
        options = [(i % 2,) if i < flags else choices for i in range(2)]
        return sum(self.row(f, g)*self.row(g, f) for f, g in product(*options))

    def two(self):
        h, h1, h2 = (self.tally(k) for k in range(3))
        guards = 1+self.allow*(2*(4+17**2)**2-17**4-1)
        return guards+2*h, h, h1, h2

    def total(self):
        g, h, h1, h2 = self.two()
        return g**3+6*h*g**2+12*h1**2*g+8*h2**3


def by_words(n, r, fixed, allow):
    """Count reduced one-slot chains directly by their endings."""
    end = 0
    for l in range(fixed, n+1):
        # A miss, a free name, a guard, or one of four kinds of saved
        # end per position (two directions, protected or not).
        end += perm(n-fixed, l-fixed)*(1+r+allow*2**(n-l)+4*l)
    return end


def by_length(allow, n, r):
    # Check all the unary-head factors independently of N,H,K.
    tab = Tables(allow)
    for fixed, method in enumerate((tab.N, tab.H, tab.K)):
        if fixed <= n:
            assert by_words(n, r, fixed, allow) == method(n, r)


def group(allow, fixed):
    """Sum over the lengths -2 (zero), -1 (absent), 0..2, or a literal.
    The positions within a letter pair are ordered throughout.
    """
    t = Tables(allow)
    base = by_words(4, 0, 0, allow)
    at = [by_words(4-i, 2*i, 1, allow) for i in range(3)]
    both = [by_words(4-i, 2*i, 2, allow) for i in range(2)]
    free = base + 2*(at[0]+2*at[1]+2*at[2])
    outside = at[0]+2*(both[0]+both[1])
    literal = (3, 3)
    zero = (-2, -2)
    kinds = {literal: 2, zero: 1}
    choices = {-1: 1, 0: 2, 1: 4, 2: 4}
    for l, d in product(choices, repeat=2):
        if (l, d) != (-1, -1):
            kinds[l, d] = choices[l]*choices[d]

    def count(f, g):
        if f == zero:
            return t.M(2)
        if f == literal:
            return t.J(2) if g == zero else 1
        out = 1
        for l, d in zip(f, g):
            if l >= 0 and d < 0:
                out *= at[l]
        marks = sum(l > 0 for l in f)
        if -1 not in f:
            return out*(1+marks)
        if g == literal:
            return out*(free*outside+marks*base*at[0])
        return out*(free+marks*base)

    opts = [{literal: 1} if i < fixed else kinds for i in range(2)]
    return sum(a*b*count(f, g)*count(g, f)
               for f, a in opts[0].items() for g, b in opts[1].items())


def check_counts():
    for allow in (True, False):
        for n in range(9):
            for r in range(11):
                by_length(allow, n, r)
        a = Tables(allow)
        for k in range(3):
            assert group(allow, k) == a.tally(k)
        assert a.L(0) == (4177 if allow else 2469)
        assert a.total() == (5636963795330108410669779130688315408131337 if allow
                             else 764037514587820570860510400611888806933001)
    print("counts agree")


if __name__ == '__main__':
    check_counts()
    for allow in (True, False):
        t = Tables(allow)
        print('all' if allow else 'impossible singleton')
        for n in range(1, 5):
            print(n, t.N(n), t.H(n), t.K(n) if n > 1 else None)
        print('L0 tests', t.L(0))
        print('M2, J2', t.M(2), t.J(2))
        print('V', t.missing(False, False), t.missing(True, False))
        print('G,R0,R1,R2', *t.two())
        print('total', t.total())
    print('solvable singleton', Tables(True).total()-Tables(False).total())
