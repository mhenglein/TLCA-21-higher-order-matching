"""Two-slot extension with saved arguments, §23.3. Python 3.9+.

Use the four-block compiler from both_five.py. Supply literal lambda
terms, including captures across several nested calls. Hit checks use
typed normalization. These examples do not establish the general bound.
"""
from itertools import product

from both_five import WORDS, matrix_tree, plans, tree
from bounded_returns import I, P, arrow, b, g, lam, o, order, validate
from lists_prepare import check
from prefix_three import L, R, witness
from uniform import const


def complete(plan):
    codes = matrix_tree(plan)
    j = plan[0]
    required = (j, 1-j, 4+1-j, 4+j)

    def go(p, used):
        if p not in codes:
            remaining = [x for x in required if x not in used]
            if not remaining:
                return
            codes[p] = remaining[0]
        k = codes[p]
        if k in (1-j, 4+j):
            assert k ^ 1 in used
        go(2*p, used | {k})
        go(2*p+1, used | {k})
    go(1, set())
    return witness(2, 4, tree(codes, 4))


def saved(first, hit_word, word, depth, side):
    """The selected variable is bound at 'depth' in the saved chain."""
    assert first in (0, 1) and 0 <= depth < len(word)

    def supply(c):
        def chain(j, letters, i, value):
            if not letters:
                assert value is not None
                return value
            projection = L if letters[0] == 'l' else R

            def child(*ab):
                z = ab[side] if j == first and i == depth else value
                return chain(j, letters[1:], i+1, z)
            field = lam([o, o], child)
            return c(field, projection) if j else c(projection, field)

        fields = [None, None]
        fields[first] = const(chain(first, word, 0, None))
        fields[1-first] = const(chain(1-first, hit_word, 0, g(I)))
        return c(*fields)
    term = lam([arrow(P, P, o)], supply)
    validate(term, {b, g})
    assert order(term.ty) == 4
    return term


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    sample = [complete(plans()[j]) for j in (0, 1730, 3000, -1)]
    n = 0
    for letters in ('l', 'rl', 'llr', 'rllrr'):
        for settings in product(range(2), WORDS, range(len(letters)), range(2)):
            j, hit, i, arm = settings
            u = saved(j, hit, letters, i, arm)
            for answer in sample:
                check(answer(u, b), 0, True)
                n += 1
    print('normalizations with a saved argument', n)
    assert n == 880


if __name__ == '__main__':
    main()
