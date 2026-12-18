"""Two-track payment games for separate_payments.md. No matching oracle."""

from collections import deque
from itertools import combinations, permutations, product


# A list of rows, each a tuple of (label, name) occurrences.
# X,Y are gaps; P,Q,S,T are marks. Both rows have every name.
GAPS = "XY"
MARKS = "PQST"
GOAL = "G"  # singleton Y required


def renumber(rows):
    ids = {x: i for i, x in enumerate(rows[0])}
    assert len(ids) == len(rows[0]) == len(rows[1]) and set(rows[1]) == set(ids)
    return tuple(tuple((x[0], ids[x]) for x in row) for row in rows)


def questions(size, goals):
    """All one-question layouts on size gaps, up to common renaming."""
    for word in product(GAPS, repeat=size):
        top = tuple((a, i) for i, a in enumerate(word))
        for bot in permutations(top):
            if GOAL in goals:
                yield GOAL, (top, bot)
            for q in goals:
                if q == GOAL:
                    continue
                for i, j in product(range(size + 1), repeat=2):
                    m = ((q, size),)
                    yield q, (top[:i] + m + top[i:], bot[:j] + m + bot[j:])


def covers(rows, basis):
    """Embedding by deleting unneeded names. Use a single injection."""
    for pattern in basis:
        for xs in combinations(rows[0], len(pattern[0])):
            if tuple(x[0] for x in xs) != tuple(x[0] for x in pattern[0]):
                continue
            ys = tuple(y for y in rows[1] if y in xs)
            if renumber((xs, ys)) == pattern:
                return True
    return False


def tables(cyclic):
    # label of selected gap, old mark paid, fresh lists, in reading order
    yield "X", "P", ("YXS", "XYS")
    yield "X", "Q", ("XYS", "YXS")
    yield "Y", "S", ("T", "T")
    yield "Y", "T", ("S", "S") if cyclic else ("", "")
    for gap in GAPS:
        yield gap, "-", ("", "")  # free split


def step(rows, gap, rule, pay):
    # Always retain the two old pieces. Supply payment set explicitly.
    label, _, emit = rule
    assert label == gap[0]
    i = 1 + max(x[1] for x in rows[0])
    names = {a: (a, i + j) for j, a in enumerate(emit[0])}
    assert len(names) == len(emit[0])
    new = []
    for row, word in zip(rows, emit):
        mid = (gap,) + tuple(names[a] for a in word) + ((label, i + len(names)),)
        new.append(tuple(y for x in row if x not in pay for y in (mid if x == gap else (x,))))
    return renumber(new)


def projections(rows, q):
    for m in rows[0]:
        if m[0] in MARKS:
            yield m[0], tuple(tuple(x for x in row if x == m or x[0] in GAPS) for row in rows)
    if q == GOAL:
        yield GOAL, tuple(tuple(x for x in row if x[0] in GAPS) for row in rows)


def predecessor(rows, q, basis, rules):
    for x in rows[0]:
        for rule in rules:
            if x[0] != rule[0]:
                continue
            pays = {m for m in rows[0] if m[0] == rule[1]
                    and all(row.index(x) < row.index(m) for row in rows)}
            suc = step(rows, x, rule, pays)
            if all(covers(r, basis[z]) for z, r in projections(suc, q)):
                return True
    return False


def minimize(entries):
    result = []
    for r in sorted(entries, key=lambda a: len(a[0])):
        if not covers(r, result):
            result.append(renumber(r))
    return result


def saturation(cyclic):
    rules = list(tables(cyclic))
    basis = {q: [] for q in MARKS + GOAL}
    basis[GOAL] = [((("Y", 0),),) * 2]
    count = stages = 0
    while True:
        b = max(len(r[0]) - (q != GOAL) for q in basis for r in basis[q])
        more = {q: list(v) for q, v in basis.items()}
        for size in range(1 + 2 * b + 1):  # k = c = 1
            for q, r in questions(size, basis):
                count += 1
                if not covers(r, more[q]) and predecessor(r, q, basis, rules):
                    more[q].append(renumber(r))
        more = {q: minimize(v) for q, v in more.items()}
        if all(all(covers(r, basis[q]) for r in more[q]) for q in basis):
            break
        basis = more
        stages += 1
    print("cyclic", cyclic, "strict stages", stages, "layouts", count,
          "basis sizes", {q: len(v) for q, v in basis.items()})
    return basis, stages

def direct(rows, goal, cyclic, depth):
    # Forward search with all debts together. No basis tests.
    # Paying every eligible old mark cannot hurt. In this particular
    # library a free split adds nothing. The one selected piece in a
    # later step can equally be the whole gap until first used.
    seen = {renumber(rows)}
    todo = deque([(renumber(rows), ())])
    rules = [rule for rule in tables(cyclic) if rule[1] != "-"]
    while todo:
        r, path = todo.popleft()
        if not any(a in MARKS for a, _ in r[0]) and (
                not goal or any(a == "Y" for a, _ in r[0])):
            return path
        if len(path) == depth:
            continue
        for x in r[0]:
            for rule in rules:
                if x[0] != rule[0]:
                    continue
                pay = {m for m in r[0] if m[0] == rule[1]}
                for row in r:
                    pay -= set(row[:row.index(x)])
                nxt = step(r, x, rule, pay)
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append((nxt, path + ((rule[1], x[1]),)))
    return None


def small():
    for cyclic in [False, True]:
        basis, stages = saturation(cyclic)
        assert stages == (0 if cyclic else 3)
        count = yes = 0
        for n in range(3):
            for q, rows in questions(n, basis):
                count += 1
                win = covers(rows, basis[q])
                yes += int(win)
                found = direct(rows, q == GOAL, cyclic, 3)
                assert win == (found is not None), (q, rows, found)
        print("one question", count, "positive", yes)

        def together(rows):
            return all(covers(r, basis[z]) for z, r in projections(rows, GOAL))

        r = (("X", 0), ("P", 1), ("Q", 2))
        count = yes = 0
        for top, bot in product(permutations(r), repeat=2):
            win = together((top, bot))
            found = direct((top, bot), True, cyclic, 4)
            assert win == (found is not None)
            if win:
                assert len(found) == 4
            count += 1
            yes += int(win)
        print("P,Q and final Y", count, "positive", yes,
              "joint run", direct((r, r), True, cyclic, 4))

        # Both tracks see some X before P, but no X works on both.
        a, b, m = ("X", 0), ("X", 1), ("P", 2)
        trap = ((a, m, b), (b, m, a))
        assert not together(trap)
        assert direct(trap, True, cyclic, 3) is None


if __name__ == "__main__":
    small()
