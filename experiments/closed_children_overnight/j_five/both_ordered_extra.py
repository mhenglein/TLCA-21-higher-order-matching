"""Two independent checks for §23.3 (MC1, MC6). Python 3.9+, without -O.

Recheck the strict containment witness by typed normalization. Then search
the three very small unstarred obstructions directly, without calling the
typed normalizer, schedule generator or general bounded search in that test.
"""
from both_chains import P, b, lam, p, request
from both_input_probes import hit
from both_monotone import ranks
from both_serial import observe


def containment():
    rows = [('+ll', '!'), ('+lr', '!')]
    assert list(map(ranks, rows)) == [(3, 0), (3, 0)]
    probes = [lam([P, P], lambda x, y: x(y(p, b), b)),
              lam([P, P], lambda x, y: x(y(b, p), b))]
    matrix = [[hit(request(*row)(c), 1) for c in probes] for row in rows]
    assert matrix == [[True, False], [False, True]]
    assert [observe(2, request(*row), {'': 1, '1': 0}, flat=False)
            for row in rows] == ['a', 'a']
    print('strict containment, inside tests', matrix, 'common before hit Z0')


# Only unstarred words w- and w!v occur below. The three ground values
# are miss, successful guard and pin. Arms take two delayed expressions
# and a flag saying whether evaluation is already below a guard.
MISS, YES, PIN = range(3)


class Demand(Exception):
    """The first unspecified slot on one actual evaluation path."""


def value(row, blocks, tree, prune):
    def read(w, j, callback, inside):
        if not w:
            return PIN  # final bound variable after !
        if w == '-':
            return MISS
        if w[0] == '!':
            # A second guard cannot return the pin required by the first.
            if inside and prune:
                return MISS
            return YES if read(w[1:], j, callback, True) == PIN else MISS
        assert w[0] in 'lr'

        def project(l, r, flag):
            return (l if w[0] == 'l' else r)(flag)

        def rest(l, r, flag):
            return read(w[1:], j, callback, flag)

        fields = (project, rest) if j == 0 else (rest, project)
        return callback(fields, inside)

    def visit(path, slots, inside):
        if path not in tree:
            raise Demand(path)
        return slots[tree[path]](lambda flag: visit(path+'0', slots, flag),
                                 lambda flag: visit(path+'1', slots, flag),
                                 inside)

    def build(slots, inside):
        if len(slots) == 2*blocks:
            return visit('', slots, inside)

        def callback(fields, flag):
            return build(slots + fields, flag)

        def arm(j):
            return lambda l, r, flag: read(row[j], j, callback, flag)

        # The unstarred supply first calls its callback on two constants.
        return callback((arm(0), arm(1)), inside)

    return build((), False)


def bounded(rows, blocks, prune):
    def search(tree):
        first = None
        for row in rows:
            try:
                if value(row, blocks, tree, prune) != YES:
                    return 1, 0
            except Demand as exc:
                if first is None:
                    first, = exc.args
        if first is None:
            return 1, 1
        used = {tree[first[:i]] for i in range(len(first))}
        # A demanded ground b loses. Try each slot unused on this path.
        calls, wins = 1, 0
        for slot in range(2*blocks):
            if slot not in used:
                count, successes = search({**tree, first: slot})
                calls += count
                wins += successes
        return calls, wins

    return search({})


def obstructions():
    example = [('!r', '-'), ('l!', '-'), ('lr-', '!r'),
               ('lr-', 'l!'), ('lr!', 'lr-')]
    for rows, d, small, full in [([example[0], example[2]], 1, 5, 5),
                                 (example[:3], 2, 25, 29),
                                 (example, 3, 358, 400)]:
        assert bounded(rows, d, True) == (small, 0)
        assert bounded(rows, d, False) == (full, 0)
        print('rows, blocks, pruned calls, full calls, successes',
              len(rows), d, small, full, 0)


if __name__ == '__main__':
    containment()
    obstructions()
