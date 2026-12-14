"""Finite controls for the cycle argument. No claims about unbounded arity.

A ground value is a suffix with its terminal, or None. A unary value is
a table. Reset actions are included throughout. For the path test we
compare every chain cut against an independent case analysis.
"""
from itertools import combinations, product

WORDS = ("ababab", "abbaba")
LETTERS = "ab"


def cells(words):
    return [None] + sorted({w[i:] + end for w in words for i in range(len(w) + 1)
                            for end in "01"})


def model(words):
    values = cells(words)
    resets = [tuple([j] * len(values)) for j in range(len(values))]
    factors = sorted({w[i:j] for w in words for i in range(len(w) + 1)
                      for j in range(i, len(w) + 1)})
    index = {v: i for i, v in enumerate(values)}
    prefixes = {w: tuple(index.get(w + v, 0) if v else 0 for v in values)
                for w in factors}
    return values, resets, prefixes


def binary_check(values, actions):
    """Backtrack over all functions satisfying the two-position test."""
    n = len(values)
    pairs = {(i, j): {(f[i], f[j]) for f in actions}
             for i in range(n) for j in range(i + 1, n)}
    # Try the two terminals first, then visit each pair of twins together.
    order = [values.index(v) for v in [None] + sorted(values[1:], key=lambda s: (len(s), s))]
    table = [None] * n

    def visit(k):
        if k == n:
            yield tuple(table)
            return
        i = order[k]
        for v in range(n):
            if all((table[j], v) in pairs[j, i] if j < i else (v, table[j]) in pairs[i, j]
                   for j in order[:k]):
                table[i] = v
                yield from visit(k + 1)

    assert set(visit(0)) == set(actions)


def cut_word(n, cut):
    path = [(cut + i + 1) % n for i in range(n)]
    return (list(range(n)) + path[:1] +
            [j for left, right in zip(path, path[1:]) for j in [right, left]] + path[-1:])


def apply_word(word, actions, end):
    for x in reversed(word):
        end = actions[x][end]
    return end


def check_cuts(values, resets, prefixes, n, full=False):
    first = values.index("0")
    identity = prefixes[""]
    cuts = [cut_word(n, c) for c in range(n)]
    tables = list(prefixes.values()) + resets
    assert len(set(tables)) == len(tables)
    factors = {v: k for k, v in prefixes.items()}
    reset_set = set(resets)

    def rows():
        if full:
            yield from product(tables, repeat=n)
            return
        # Longer cycles: all supports of size at most two, including resets.
        yield (identity,) * n
        assert tables[0] == identity
        for i, x in product(range(n), tables[1:]):
            row = [identity] * n
            row[i] = x
            yield tuple(row)
        for i, j in combinations(range(n), 2):
            for x, y in product(tables[1:], repeat=2):
                row = [identity] * n
                row[i], row[j] = x, y
                yield tuple(row)

    total = 0
    divergent = [0] * n
    for row in rows():
        total += 1
        actual = [apply_word(cut, row, first) for cut in cuts]
        if any(v in reset_set for v in row):
            assert actual == [apply_word(range(n), row, first)] * n
            continue
        parts = [(i, factors[v]) for i, v in enumerate(row) if v != identity]
        if not parts:
            assert actual == [first] * n
        elif len(parts) == 1:
            result = parts[0][1] * 3 + "0"
            assert actual == [values.index(result) if result in values else 0] * n
        else:
            wanted = [0] * n
            if [s for _, s in parts] == ["a", "b"]:
                i, j = [k for k, _ in parts]
                if j == i + 1 or (i, j) == (0, n - 1):
                    edge = i if j == i + 1 else j
                    wanted = [values.index(WORDS[edge == n - 1] + "0")] * n
                    wanted[edge] = 0
                    divergent[edge] += 1
            assert actual == wanted
    assert divergent == [1] * n
    print(n, "positions,", total, "assignments,", sum(divergent), "split rows")


def enlarged_check():
    values, _, p = model(["".join(w) for w in product(LETTERS, repeat=6)])
    row = [p["a"], p["b"], p[""]]
    answers = [values[apply_word(cut_word(3, k), row, values.index("0"))] for k in range(3)]
    assert answers == ["abbbaa0", "ababab0", "ababab0"]
    print("all words through length six, cuts at 1, 2 and 3", answers)


def higher_check(limit):
    """Smaller complete pools. Close h(f) under a, b and f at each argument."""
    values, resets, prefixes = model(["".join(w) for w in product(LETTERS, repeat=limit)])
    actions = resets + list(prefixes.values())
    first, last = values.index("0"), values.index("1")
    todo = [tuple([end] * len(actions)) for end in (0, first, last)]
    higher = set(todo)
    while todo:
        h = todo.pop()
        for letter in "abf":
            new = tuple((v if letter == "f" else prefixes[letter])[h[j]]
                        for j, v in enumerate(actions))
            if new not in higher:
                higher.add(new)
                todo.append(new)

    for h in higher:
        x = h[:len(resets)]
        assert x in actions
        observed = {}
        for j, v in enumerate(actions):
            for u in actions:
                triple = u[x[v[first]]], u[x[v[last]]], u[x[v[v[first]]]]
                answer = u[h[j]]
                assert observed.setdefault(triple, answer) == answer
                if triple[0] == triple[1]:
                    assert answer == triple[0]
    print("complete pool through length", limit, "higher tables", len(higher),
          "tests", len(higher) * len(actions) ** 2)


if __name__ == "__main__":
    ground, const, unary = model(WORDS)
    assert (len(ground), len(const), len(unary)) == (27, 27, 20)
    binary_check(ground, const + list(unary.values()))
    print("27 ground values and exactly 47 unary tables passing the two-row tests")
    check_cuts(ground, const, unary, 3, full=True)
    for size in [4, 6]:
        check_cuts(ground, const, unary, size)
    enlarged_check()
    for limit in [2, 3]:
        higher_check(limit)
