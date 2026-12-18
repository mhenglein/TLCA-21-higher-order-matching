"""Finite word checks of payment_tracks.md. Standard library Python 3.9+."""
from itertools import permutations, product


def first(word):
    return ''.join(dict.fromkeys(word))


def gaps(text):
    return first(text.replace('#', '').replace('@', ''))


def prefix(text):
    return gaps(text.split('#', 1)[0])


def comparable(x, y):
    return y.startswith(x) or x.startswith(y)


def scan(word, placements, outputs, stop, shadow=False):
    out, seen = '', ''
    for g in word:
        index = placements.get(g)
        if index is None:
            out += g
            continue
        if index in seen:
            continue
        seen += index
        block = outputs[seen[-1]]
        if shadow and '@' in block:
            out += block.split('@')[0]
            break
        out += block
        if index == stop:
            break
    return first(out.replace('@', '#'))


def step_cases():
    # Old debt #, new debt @, new gaps x and y, real W and a
    # separately clipped first-debt track. No auxiliary memberships.
    total = longer = lost = 0
    for pos in range(4):
        base = 'abc'[:pos] + '#' + 'abc'[pos:]
        for full in (base, 'abc'):
            for retained in range(len(full)+1):
                old = full[:retained]
                for size in range(len(prefix(full))+1):
                    track = prefix(full)[:size]
                    for choices in product('.01', repeat=3):
                        at = {g: v for g, v in zip('abc', choices) if v != '.'}
                        for stop, lists in product(('.','0','1'),
                                                    (('@x','y'), ('x','y@'),
                                                     ('y@x',''), ('x','y'),
                                                     ('','@xy'))):
                            out = dict(zip('01',lists))
                            w = scan(old, at, out, stop)
                            p = scan(track, at, out, stop, True)
                            word = gaps(w)
                            assert comparable(word, p)
                            if '#' in w:
                                assert prefix(w).startswith(p)
                            longer += len(word) < len(p)
                            for name in 'abcxy':
                                if name in p and name in word:
                                    assert name in prefix(w)
                            if set(word) <= set(p):
                                assert word == prefix(w)
                                lost += '#' in w
                            total += 1
    print(total, "updates,", longer, "with the copy longer,",
          lost, "can cut remaining debts without losing a gap")


def interfaces():
    total = 0
    for letters in permutations('abc#'):
        for alias in product('.xy', repeat=3):
            image = dict(zip('abc', alias))
            image['#'] = '#'
            for cut in range(5):
                def project(w):
                    return first(''.join(image[c] for c in w).replace('.', ''))
                w = project(letters[:cut])
                p = project(letters[:min(cut, letters.index('#'))])
                assert prefix(w) == p
                for u in ('#x', 'y#x', 'yx#', 'x', 'y'):
                    for left, right in ((u,w), (w,u)):
                        possible = (prefix(left) if '#' in left
                                    else first(left + prefix(right)))
                        assert possible == prefix(left + right)
                        total += 1
    print(total, "alias, cut and concatenation checks")


def simultaneous():
    rows = sorted(set(map(''.join, permutations('xy##@@'))))
    tests = wins = conflict = 0
    for x, y in product(('.', 's', 't'), repeat=2):
        charge = dict(x=x, y=y)
        for a, b in product(rows, repeat=2):
            tested = True
            direct = True
            for w in (a, b):
                loaded = ''
                for c in w:
                    if c in charge:
                        loaded += charge[c]
                    elif (c == '#' and 's' not in loaded) or (
                            c == '@' and 't' not in loaded):
                        direct = False
                for tag, want in (('#', 's'), ('@', 't')):
                    eligible = w.split(tag)[0]
                    if not any(charge.get(g) == want for g in eligible):
                        tested = False
            assert direct == tested
            tests += 1
            wins += tested
            conflict += tested and gaps(a) != gaps(b)
    print(tests, "two-label choices,", wins, "simultaneous payments,",
          conflict, "with opposite slot orders")


def boundary_filter():
    # P contributed after an empty W can create a false early x at a join.
    left_w, left_p, right = '', 'x', '#x'
    assert 'x' not in prefix(left_w + right)
    assert 'x' in first(left_p + prefix(right))
    assert not set(left_p) <= set(left_w)
    # Dropping a flag when W has a later gap y would also be wrong.
    assert not set(gaps('x#y')) <= set(prefix('x#y'))
    print("two boundary controls rejected by the filters")


if __name__ == '__main__':
    step_cases()
    interfaces()
    simultaneous()
    boundary_filter()
