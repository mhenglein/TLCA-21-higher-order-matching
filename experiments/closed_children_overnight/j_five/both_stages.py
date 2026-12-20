"""Section 23.3. Local checks for the four stages. Python 3.9+.

Enumerate test arms and use typed terms throughout. The cost bound and
the induction on arbitrary witnesses are separate proofs in the paper.
"""
from collections import Counter
from itertools import product

from both_chains import DIRS, NAMES, first, gate
from both_projection import HIT, PROJ, arms, observe, residual
from bounded_returns import P, b, g, lam, o, p
from uniform import const


def action(word):
    """The third-stage operation, before erasing the guard."""
    if word[0] == '@' or len(word) == 5 and word[3] == word[0]:
        return 'through'
    if len(word) == 5:
        return 'twice'
    if '+' in word:
        return 'direct' if word[-2] == first(word) else 'project'
    return {'-': 'miss', '!': 'hit', '!l': 'guard', '!r': 'guard',
            'r-': 'end', 'l-': 'end', 'r!': 'win', 'l!': 'win'}[word[1:]]


def formula(act, i, f, z):
    if act == 'direct':
        return z[i]
    if act == 'through':
        return f(const(z[i]))
    if act == 'project':
        return f(PROJ[i])
    if act == 'twice':
        return f(const(f(PROJ[i])))
    if act == 'guard':
        return g(lam([o], lambda w: f(const(w))))
    if act == 'hit':
        return HIT
    if act == 'miss':
        return b
    return f(const(HIT if act == 'win' else b))


def test(level):
    sample = list(arms(level))
    ground = b, p if level else HIT
    counts = Counter()

    def obs(t):
        return observe(t, level)

    for word in NAMES:
        if first(word) not in DIRS:
            continue
        h = gate(word)
        d = DIRS.index(first(word))
        act = action(word)
        i = DIRS.index(word[-1]) if act in ('direct', 'through', 'twice', 'project') else None

        def v(f, z):
            return residual(h, d, f, *z)

        for a, f in product(sample, repeat=2):
            old = obs(h(f, a) if d else h(a, f))
            new = obs(a(lam([o, o], lambda *z: v(f, z))))
            assert old <= new
            if old != new:
                assert '+' in word and len(word) > 3 and word[-2] == word[0]
                counts['strict'] += 1
            counts['expand'] += 1

        for f, l, r in product(sample, ground, ground):
            z = l, r
            old = obs(v(f, z))
            assert old == obs(formula(act, i, f, z))
            counts['action'] += 1
            if act in ('direct', 'through'):
                # T(B'(K_2 r_i), r_i), in ground child i.
                w = v(lam([P], lambda _: f(const(z[i]))), (z[i], z[i]))
                assert old == obs(w)
                counts['ground'] += 1
            if act in ('end', 'win', 'project', 'through', 'twice') or (level and act == 'guard'):
                # B'(lambda a_l a_r. T(a_l,a_r,r_l,r_r)), in child N.
                arg = lam([o, o], lambda x, y: v(lam([P], lambda t: t(x, y)), z))
                new = obs(f(arg))
                assert old <= new and (new == old or act in ('guard', 'twice'))
                counts['child'] += 1

        for x, y, l, r in product(ground, repeat=4):
            # Every projection or constant actually used at stage four.
            if act in ('direct', 'through'):
                assert obs(v(lam([P], lambda _: x), (y, y))) == obs(y if act == 'direct' else x)
                counts['T2'] += 1
            if act in ('end', 'win', 'project', 'through', 'twice') or (level and act == 'guard'):
                actual = v(lam([P], lambda t: t(x, y)), (l, r))
                if act in ('project', 'twice'):
                    expected = (x, y)[i]
                elif act == 'through':
                    expected = (l, r)[i]
                else:
                    expected = HIT if act == 'win' else b
                assert obs(actual) == obs(expected)
                counts['T4'] += 1
    print('level', level, dict(sorted(counts.items())))
    return counts


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    counts = test(0)+test(1)
    assert counts['expand'] == 34*(9*9+6*6)
    assert counts['action'] == 34*(9+6)*4


if __name__ == '__main__':
    main()
