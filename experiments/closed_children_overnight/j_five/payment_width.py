"""Small first-reading controls for payment_width.md, Python 3.9+."""
from itertools import combinations, product


def orders(n):
    t = ['X1', 'G0', 'Z', 'K0']
    u = []
    for i in range(1, n+1):
        t.extend([f'X{i+1}', f'Y{i}'])
        u.extend([f'Y{i}', f'X{i}'])
    u.append(f'X{n+1}')
    for k in range(n):
        u.extend([f'V{k}', f'W{k}'])
    u.extend(['G0', 'Z', 'K0'])
    return t, u


def script(n):
    words = orders(n)

    def call(i, serial, debt):
        last = i == n+1
        assignments = {f'G{i-1}': 'x', f'X{i}': 'z'}
        if not last:
            assignments.update({f'Y{i}': 'y', f'V{n-i}': 'v',
                                f'W{n-i}': 'w'})
        new = [f'{a}{serial}' for a in 'GmK']
        for w, expected, trigger in zip(words, ('zxy', 'yzvwx'), 'yv'):
            got = ''.join(dict.fromkeys(assignments[p] for p in w
                                        if p in assignments))
            assert got == ('zx' if last else expected)
            assert w.index(f'G{i-1}') < w.index(debt)
            if not last:
                # Use the remaining piece after the entire new emission.
                pos = w.index(next(p for p in w if assignments.get(p) == trigger))
                w[pos:pos] = new
        return new[1]

    # The direct run simultaneously constructs the old display.
    original = ['Z']
    for i in range(1, n+1):
        original.append(call(i, i, original[-1]))
    call(n+1, n+1, original[-1])
    # Defer all old payments instead and run separate trees.
    # Their x positions always use old G's in the display.
    # In the concrete lists G and every trigger are subdividable.
    steps = 0
    for d, current in enumerate(original):
        for i in range(d+1, n+2):
            current = call(i, f'_{d}_{i}', current)
            steps += 1
    assert steps == (n+1)*(n+2)//2
    return steps


def nonempty(xs):
    return [s for size in range(1, len(xs)+1) for s in combinations(xs, size)]


def possibilities(n):
    # Optimistically admit an x just before the debt at each displayed
    # pair. More than one x can be used on either side of the others.
    # Relax all choices within one level, retaining W and X separators.
    # xi and yj are shared inputs in both orders. The extra selected names
    # test repetitions at different levels with the same slot.
    t, u = orders(n)
    ti = {p: i for i, p in enumerate(t)}
    ui = {p: i for i, p in enumerate(u)}
    xy = nonempty(range(1, n+1))
    vw = nonempty(range(n))
    # Use the inequality d+h <= n only on prospective x positions.
    # Just two constituent gaps suffice to give any two minima.
    old = {(d, h) for d in range(n+1) for h in range(n+1-d)}
    mins = {tuple(map(min, zip(a, b))) for a, b in product(old, repeat=2)}
    assert mins == old
    end = {(a, b) for a, b in mins
           if ti[f'X{n+1}'] < ti[f'Y{a}' if a else 'G0']}
    assert end == {(n, 0)}
    ok = 0
    nexts = {q: set() for q in old}
    for (a, b), zs, ys in product(mins, xy, xy):
        tx = ti[f'Y{a}' if a else 'G0']
        if min(ti[f'X{i}'] for i in zs) >= tx:
            continue
        if min(ui[f'Y{j}'] for j in ys) >= min(ui[f'X{i}'] for i in zs):
            continue
        j = min(ys, key=lambda j: ti[f'Y{j}'])
        if tx > ti[f'Y{j}']:
            continue
        for vs, ws in product(vw, repeat=2):
            k = min(vs, key=lambda k: ui[f'V{k}'])
            ux = ui[f'V{b}' if b < n else 'G0']
            if not ui[f'V{k}'] < min(ui[f'W{h}'] for h in ws) < ux:
                continue
            assert j <= a+1 and k < b and (j, k) in old
            ok += 1
            nexts[a, b].add((j, k))
    # Compute successful suffixes by first admission stage, allowing
    # optimistic componentwise comparisons to each debt.
    def covers(x, d):
        return all(i <= h for i, h in zip(x, d))
    stages = {}
    for r in range(n+2):
        pay = end | {x for x in old if nexts[x] & stages.keys()}
        more = {d: r for d in old - stages.keys()
                if any(covers(x, d) for x in pay)}
        if not more:
            break
        stages.update(more)
    assert stages == {(d, n-d): n-d for d in range(n+1)}
    for x in pay:
        assert sum(covers(x, d) for d in stages) == 1
    return ok


if __name__ == '__main__':
    print(sum(script(i) for i in range(1, 26)), 'tree steps for 25 pairs of words')
    print(sum(possibilities(i) for i in range(1, 6)),
          'passing A comparisons including repeated placements')
