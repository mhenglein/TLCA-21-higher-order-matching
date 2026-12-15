"""Small checks of the three-request argument in triple.md."""
from collections import Counter
from itertools import permutations, product

from one import B, H, T, covers, first, run
from orders import records
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read


def change(words, partial):
    # Each partial letter is private to a word, and all partial letters
    # belonging to a given word project on the same before rows.
    a, b = words
    u, v = set(a), set(b)
    assert (not a or not b or a[0] != b[0]) and not (u & v & partial)
    if not a or not b:
        w = a or b
        if not w:
            return 'empty', {}
        return 'single', {next((x for x in w if x in partial), w[0]): w}
    if u - v and v - u:
        def select(seq, rest):
            return next((x for x in seq if x in partial), next(x for x in seq if x not in rest))
        return 'private', {select(a, v): a, select(b, u): b}
    if not v <= u:
        a, b, u, v = b, a, v, u
    assert v <= u
    # b occurs wholly within a as a set, but may have another order.
    j = max(i for i, x in enumerate(a) if x in v)
    k = next((i for i, x in enumerate(a) if x in partial), len(a))
    if k < j:
        return 'early partial', {a[k]: a, a[j]: b}
    assert j < k
    extra = next((x for x in a[:j] if x not in v), None)
    if extra is not None:
        rule = 'early full'
        ans = {extra: a[:k], a[j]: b}
        if k < len(a):
            ans[a[k]] = a
    else:
        rule = 'same support'
        assert set(a[:j+1]) == v
        ans = {a[0]: a[:j+1], b[0]: b}
        if j+1 < len(a):
            ans[a[k if k < len(a) else j+1]] = a
    return rule, ans


def check(words, partial, stats):
    rule, mapping = change(words, partial)
    stats[rule] += 1
    assert len(mapping) <= 3
    # alpha is covered by word 0, beta by word 1. The uncovered row
    # has every projection. Dropped letters become identity.
    for i in (0, 1):
        before = {s: B if s in partial and s not in words[i] else T
                  for s in set(words[0] + words[1])}
        for s, v in mapping.items():
            assert before[s] == B or first(v, before) == T
    total = 0
    for w in words:
        reduced = tuple(list(mapping).index(x) for x in w if x in mapping)
        words_out = tuple(mapping.values())
        expanded = (s for j in reduced for s in words_out[j])
        assert tuple(dict.fromkeys(expanded)) == w
        req = list(records(reduced, True, len(mapping)))
        total += len(req)
        for i, entry in enumerate(req):
            assert run(reduced, entry[:-1], entry[-1]) == H
            if i+1 < len(req):
                assert run(reduced, entry[:-1], B) == H
        for v in product((B, H, T), repeat=len(w)):
            if run(w, dict(zip(w, v)), H) != H:
                continue
            # Variables absent on this track are made maximally hostile.
            # A test dominated even then is dominated for any larger values.
            old = dict.fromkeys(words[0]+words[1], B)
            old.update(zip(w, v))
            lifted = tuple(first(seq, old) for seq in mapping.values()) + (H,)
            assert any(covers(lifted, r) for r in req), (words, partial, v)
            assert run(reduced, lifted[:-1], H) == H
            if run(w, old, B) == H:
                assert any(covers(lifted, r) for r in req[:-1]), (words, partial, v)
                assert run(reduced, lifted[:-1], B) == H
                stats['bad end'] += 1
            stats['good end'] += 1
    assert total <= 7
    stats['peak'] = max(stats['peak'], total)


def combinatorics():
    checks = Counter()
    # Rename gates by first encounter in the first, then the second word.
    for n in range(6):
        for k in range(n+1):
            a = tuple(range(k))
            for j in range(k+1):
                for b0 in permutations(range(n), n-k+j):
                    if a and b0 and a[0] == b0[0]:
                        continue
                    if tuple(x for x in b0 if x >= k) != tuple(range(k, n)):
                        continue
                    alone = sorted(set(a) ^ set(b0))
                    for mask in product((0, 1), repeat=len(alone)):
                        partial = {x for x, b in zip(alone, mask) if b}
                        check((a, b0), partial, checks)
    print('word cases', dict(checks))



def example():
    # Three original before rows with globals y,z. The cut also has
    # four unary locals and e. Only y has order four.
    words = (0, 1, 2, 3), (1, 2, 0)
    _, table = change(words, {3})
    assert table == {0: (0, 1, 2), 1: (1, 2, 0), 3: (0, 1, 2, 3)}
    C = arrow(S, o)
    Y = arrow(C, C, o)

    def apply(seq, ops, z):
        for i in reversed(seq):
            z = ops[i](z)
        return z

    def mw(y, z, *args):
        fs, end = args[:-1], args[-1]
        return y(*(lam([S], lambda s: s(apply(w, fs, end(z)))) for w in words))

    m = lam([Y, o]+[S]*5, mw)
    assert [order(c) for c in (C, Y, m.ty, J.ty)] == [3, 4, 5, 4]
    before = [(T, T, T, T, T), (T, T, T, B, T), (T, T, T, T, B)]

    def test(group, level, data, mode, altered=False):
        def body(b, g, pin):
            y = lam([C, C], lambda a, c: (a, c)[group](I) if group < 2 else
                    g(I if not altered else K(b)))
            z = b if level else g(I)
            ops = [[K(b), K(pin), I][d] for d in data]
            if mode == 'source':
                return m(y, z, *ops)
            if mode == 'small':
                return m(y, z, ops[0], ops[1], I, ops[2], ops[3])
            end = ops[-1]
            def probe(v):
                return y(*(lam([S], lambda _: apply(w, ops, end(v))) for w in words))
            if mode == 'end':
                return probe(b) if level else g(lam([o], probe))
            assert mode == 'expanded'
            replacements = {
                i: lam([o], lambda v: apply(seq[::-1] if altered and i == 0 else seq, ops, v))
                for i, seq in table.items()}
            return m(y, z, replacements[0], replacements[1], I,
                     replacements[3], lam([o], probe))
        return read(body, level)

    good = []
    checks = 0
    for group, old in enumerate(before):
        short = tuple(old[x] for x in table)+(old[-1],)
        for mode in ('source', 'small', 'expanded', 'end'):
            term = test(group, 0, short if mode == 'small' else old, mode)
            want = mode != 'end' or group < 2
            check_row(term, want)
            checks += 1
            if want:
                good.append(term)
    for group, w in enumerate(words):
        oldrows = list(records(w, True, 4))
        for data in oldrows:
            for mode in ('source', 'expanded', 'end'):
                case = test(group, 1, data, mode)
                check_row(case, True)
                good.append(case)
                checks += 1
        sub = tuple(list(table).index(x) for x in w if x in table)
        for data in records(sub, True, len(table)):
            # e is supplied on every reduced test.
            case = test(group, 1, data[:-1]+(H,), 'small')
            check_row(case, True)
            good.append(case)
            checks += 1
    for data in list(records(words[0], True, 4))[:2]:
        check_row(test(0, 1, data, 'expanded', altered=True), False)
        checks += 1
    check_row(test(2, 0, before[2], 'source', altered=True), False)
    checks += 1
    products = 0
    for i in range(0, len(good), 4):
        assert normal(pack(good[i:i+4])) == normal(J)
        products += 1
    print('typed cases', checks, 'products', products)



if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    combinatorics()
    example()
