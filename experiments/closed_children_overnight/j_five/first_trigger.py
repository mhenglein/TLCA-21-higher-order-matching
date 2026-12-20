"""A binder-sensitive test of Proposition 24.1. Run python3 -B first_trigger.py.

Use the actual simply typed supplies and beta-eta normalization with three
older unary names still free. Compare their first readings and the endpoint
with a separate traversal of the *unreduced* paths. Small examples only.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

from bounded_returns import S, lam, normal, o, validate
from sharp import supplies


OLDER = 3
B, PIN, END = range(3)


def trace(path, arms, pi):
    # int = introduce a block at d, (binder,slot) = read a unary.
    # Negative binder is one older unary, independent of these d's.
    events = list(path)
    if arms:
        events.extend(a for i in pi for a in arms[i])
    return [x for x in events if isinstance(x, tuple)]


def rule(events, pi, erased, end):
    prefix = []
    for i, (owner, slot) in enumerate(events):
        if owner < 0:
            prefix.append(-1-owner)
        elif slot == len(pi)-1:
            seen = tuple(dict.fromkeys(j for v, j in events[:i+1] if v == owner))
            end = PIN if owner not in erased and seen == pi else B
            break
    return tuple(dict.fromkeys(prefix)), end


def actual(path, arms, pi, erased):
    k = len(pi)

    def body(b, p, z, *older):
        live, y = supplies(k, p, b, None, pi)
        dark, _ = supplies(k, b, b, None, pi)

        def read(xs, env, done):
            if not xs:
                return done(env)
            x = xs[0]
            if isinstance(x, int):
                assert x not in env
                call = dark if x in erased else live
                return call(lam([S]*k, lambda *fs: read(
                    xs[1:], {**env, x: fs}, done)))
            owner, j = x
            f = older[-1-owner] if owner < 0 else env[owner][j]
            return f(read(xs[1:], env, done))

        def main(env):
            if not arms:
                return z
            return y(*(lam([o], lambda a: read(arm, env, lambda _: a)) for arm in arms))
        return read(path, {}, main)

    term = lam([o, o, o]+[S]*OLDER, body)
    validate(term, set())
    _, code = normal(term)
    raw = []
    while code[1]:
        assert 3 <= code[0] < 3+OLDER and len(code[1]) == 1
        raw.append(code[0]-3)
        code, = code[1]
    assert code[0] in (B, PIN, END)
    return tuple(dict.fromkeys(raw)), code[0], raw


def check(path, arms, pi, erased, counts):
    events = trace(path, arms, pi)
    word, end, raw = actual(path, arms, pi, erased)
    result = rule(events, pi, erased, B if arms else END)
    assert (word, end) == result, (path, arms, pi, erased, raw, end, result)
    counts["normalized"] += 1
    counts["with free readings"] += bool(word)
    counts["duplicated"] += len(raw) > len(word)
    counts["erased"] += bool(erased)
    counts["endpoint pin"] += end == PIN
    return end


def examples(counts):
    for k in (4, 5):
        orders = tuple(p + tuple(range(3, k)) for p in permutations(range(3)))
        for pi in orders:
            # Force the trigger successively at an inner or outer binder.
            # Older names are read on the way. A later k must not win.
            for winner in (0, 1):
                path = [0, (-1, 0), 1]
                for i in pi:
                    path.extend([(-2, 0), (winner, i)])
                path.extend([(-3, 0), (1-winner, k-1)])
                for er in ((), (0,), (1,), (0, 1)):
                    assert check(path, (), pi, er, counts) == (B if winner in er else PIN)

            # All orders succeed through the same outer binder. Every arm
            # introduces another d. The first three arms have different
            # concrete inputs but no internal trigger on these paths.
            arms = [[i+2, (i+2, 0), (0, i), (-1-i % OLDER, 0)] for i in range(k)]
            arms[-1].append((k+1, k-1))
            assert check([0, 1], arms, pi, (), counts) == PIN
            assert check([0, 1], arms, pi, (0,), counts) == B
        # A syntactic trigger before y can succeed for at most one order.
        path = [0] + [(0, i) for i in range(k)]
        assert sum(check(path, [[]]*k, pi, (), counts) == PIN for pi in orders) == 1
        # The same obstruction inside each first arm, including a nested d.
        for i in range(3):
            pair = [pi for pi in orders if pi[0] == i]
            arms = [[] for _ in range(k)]
            arms[i] = [1] + [(1, j) for j in pair[0]]
            assert [check([0], arms, pi, (), counts) for pi in pair] == [PIN, B]


def adversarial(counts):
    rand = Random(210241)
    for k in (4, 5):
        def letters(allowed):
            return [(rand.choice(allowed), rand.randrange(k))
                    for _ in range(rand.randrange(6))]
        outer = list(range(-OLDER, 0))
        for j in range(105):
            path = [0] + letters(outer+[0]) + [1] + letters(outer+[0, 1])
            arms = []
            if j % 2:
                for i in range(k):
                    env = outer+[0, 1]
                    arms.append(letters(env)+[2+i]+letters(env+[2+i]))
            else:
                path += [2]+letters(outer+[0, 1, 2])
            for p in permutations(range(3)):
                pi = p+tuple(range(3, k))
                for er in ((), (0,), tuple(i for i in range(k+2) if i % 2)):
                    check(path, arms, pi, er, counts)

    # Exhaust every word of length at most four with one older name, two
    # nested binary-size blocks, and a fixed last coordinate. These are
    # local word tests only, outside the h >= 3 lower-bound family.
    alphabet = [(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)]
    for n in range(5):
        for word in product(alphabet, repeat=n):
            for er in ((), (0,), (1,), (0, 1)):
                check([0, 1, *word], (), (0, 1), er, counts)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    counts = Counter()
    examples(counts)
    adversarial(counts)
    assert min(counts.values()) > 0
    print(dict(counts))


if __name__ == "__main__":
    main()
