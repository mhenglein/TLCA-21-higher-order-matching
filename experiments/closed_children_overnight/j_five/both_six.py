"""Exact six-call minimum for (B6), section 23.3. Python 3.9+.

Type-check the literal rows and witnesses, including the pure equation.
For the lower bound evaluate open trees using the normal forms of these
same rows. Use no block-order symmetry or discarded-pin shortcut.
"""
from collections import defaultdict

from both_five import positive, request
from bounded_returns import G, b, g, lam, normal, o
from lists_prepare import replace
from prefix_four import ask

SIX = '!r,- r!l,- l!,- l!r,rl- lr-,!l lr-,l!r lr-,r!'.split()
B6 = {1: 0, 2: 2, 3: 1, 4: 4, 5: 1, 8: 5, 9: 7, 18: 6, 19: 9,
      38: 6, 39: 11, 78: 5, 79: 10}
# Same heap addresses and slot codes as in both_five.py.
DROP6 = (
    {1: 0, 2: 1, 3: 2, 6: 5, 7: 1, 12: 4, 13: 7, 26: 4, 27: 9, 54: 1, 55: 8},
    {1: 0, 2: 2, 3: 1, 4: 3, 5: 5, 10: 4, 11: 7, 22: 4, 23: 9, 46: 3, 47: 8},
    {1: 0, 2: 2, 3: 1, 4: 5, 5: 4, 8: 4, 9: 7, 10: 7, 11: 1, 18: 4, 19: 3, 20: 3, 21: 6},
    {1: 0, 2: 2, 3: 1, 4: 4, 5: 1, 8: 5, 9: 7, 18: 6, 19: 6},
    {1: 0, 2: 2, 3: 1, 4: 4, 5: 1, 8: 5, 9: 7, 18: 9, 19: 6, 36: 6, 37: 5},
    {1: 0, 2: 2, 3: 1, 4: 4, 5: 1, 8: 5, 9: 7, 18: 6, 19: 9, 38: 5, 39: 8},
    {1: 0, 2: 2, 3: 1, 4: 4, 5: 1, 8: 5, 9: 7, 18: 6, 19: 9, 38: 6, 39: 5},
)


def fields(name):
    """Read the long form lambda b g c. body using binder levels.

    A binary field is a projection 0 or 1 or a constant body independent
    of its two arguments. Reject captures from any older field. An
    observer binds its own token. The input has no nested guards.
    """
    u = request(name)
    _, root = normal(lam([o, G], lambda z, h: replace(u, {b: z, g: h})))

    def read(term, depth, token=None):
        head, args = term
        if head == 0:
            assert not args
            return 'b'
        if head == 1:
            assert token is None and len(args) == 1
            return 'g', read(args[0], depth+1, depth)
        if head == 2:
            assert len(args) == 2
            return tuple(f[0]-depth if f in ((depth, ()), (depth+1, ()))
                         else read(f, depth+2, token) for f in args)
        assert head == token and not args
        return 'p'

    assert root[0] == 2
    return read(root, 3)


def start(name, d):
    initial = fields(name)*d
    return 1, initial, False, initial


def resume(filled, state):
    """Resume just before the first previously missing slot application.

    A pair of fields denotes an application of c. The closure for c keeps
    the preceding blocks and rebuilds the suffix, including the terminal
    tree. The only possible ground results are b, the unique token or a
    new observer call. There is no reference to any older ground argument.
    """
    pos, env, inside, original = state
    while pos in filled:
        k = filled[pos]
        value = env[k]
        if isinstance(value, int):
            pos = 2*pos+value
            continue
        if value[0] == 'g':
            if inside:
                return False
            value = value[1]
            inside = True
        if value == 'b':
            return False
        if value == 'p':
            assert inside
            return True
        assert isinstance(value, tuple)
        # The original assignments for later blocks come from this row.
        r = k - k % 2
        env = env[:r] + value + original[r+2:]
        pos = 1
    return pos, env, inside, original


def path(p):
    return tuple(int(x) for x in bin(p)[3:])


def exhaust(d, rows=SIX, crosscheck=False):
    tree = {}
    count = 0
    checks = 0

    def literal(row, expected):
        nonlocal checks
        filled = {path(pos): divmod(k, 2) for pos, k in tree.items()}
        result = ask(d, filled, request(row))
        if expected is False:
            assert result is False
        else:
            assert result == path(expected)
        checks += 1

    def solve(waiting):
        nonlocal count
        count += 1
        demands = defaultdict(dict)
        for row, prev in waiting.items():
            value = resume(tree, prev)
            if value is False:
                if crosscheck:
                    literal(row, False)
                return
            if value is not True:
                demands[value[0]][row] = value
        if not demands:
            raise AssertionError(('unexpected solution', d, tree))
        # All demanded holes must be filled. Inspect each hole one step
        # ahead and branch on the one with fewest viable choices.
        best = None
        for pos, group in demands.items():
            unused = set(range(2*d))
            a = pos//2
            while a:
                unused.remove(tree[a])
                a //= 2
            choices = []
            losses = {}
            for k in sorted(unused):
                tree[pos] = k
                for row, state in group.items():
                    if resume(tree, state) is False:
                        losses[k] = row
                        break
                else:
                    choices.append(k)
                del tree[pos]
            if best is None or len(choices) < len(best):
                which, best, excluded = pos, choices, losses
                if not best:
                    break
        if crosscheck:
            # An independent certificate of this entire split. One typed
            # row forces the hole. For each excluded unused slot a typed
            # row gives a permanent miss with that single slot filled.
            literal(next(iter(demands[which])), which)
            for k, row in excluded.items():
                tree[which] = k
                literal(row, False)
                del tree[which]
        pending = {row: state for group in demands.values() for row, state in group.items()}
        for k in best:
            tree[which] = k
            solve(pending)
            del tree[which]

    solve({row: start(row, d) for row in rows})
    return count, checks


def main():
    import argparse

    if not __debug__:
        raise RuntimeError('run without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit', action='store_true',
                        help='also replay every split at depth five on literal terms')
    audit = parser.parse_args().audit
    sources = positive(6, SIX, B6, equation=True)
    assert sources == (0, 0, 2, 2, 3, 3, 5)
    print('B6 zero-based sources', sources)
    assert len(DROP6) == len(SIX)
    for k, codes in enumerate(DROP6):
        keep = SIX[:k]+SIX[k+1:]
        assert all(r is not None for r in positive(5, keep, codes))
    print('single deletions verified at five', len(DROP6))
    for d, expected in enumerate((1, 3, 7, 30, 542, 112363)):
        count, checks = exhaust(d, crosscheck=audit or d < 5)
        assert count == expected
        assert checks == ((1, 5, 21, 114, 2433, 603283)[d] if audit or d < 5 else 0)
        print('depth', d, 'partial trees', count, 'literal checks', checks, flush=True)
    # A transcription change that matters. Replacing the bare dash on row
    # three by the fourth row's rl- lets the third deletion tree work.
    weaker = SIX.copy()
    weaker[2] = 'l!,rl-'
    assert positive(4, weaker, DROP6[2]) == (0, 0, 1, 1, 2, 2, 3)
    assert [exhaust(d, weaker, True)[0] for d in range(4)] == [1, 3, 7, 43]
    print('row three with rl- instead of a dash has minimum four')


if __name__ == '__main__':
    main()
