"""Independent finite audit of the unary-callback replacement.

Run with Python 3.10 or later. A ground value is a unary word ending
in one leaf. Lowercase g is an older formal label, G is fresh.
The ordinary rigid f is unlabelled. The scan sees a caller only via
its ground gates. The checker tries probe subsets directly.
"""

from collections import Counter, defaultdict
from itertools import product


def callback(word):
    def apply(q):
        v = "a"
        for op in reversed(word):
            v = q(v) if op == "q" else op + v
        return v

    return apply


def caller(word, end):
    def invoke(row):
        def go(k, env):
            if k < len(word):
                return row[word[k]](lambda x: go(k + 1, env + [x]))
            if end is None:
                return "b"
            if end == -1:
                return "f" + env[0]
            return env[end]

        return go(0, [])

    return invoke


def gate(call, seen, args):
    return call([(lambda q, x=x: q(x)) if j in seen else (lambda _, x=x: x)
                 for j, x in enumerate(args)])


def scan(call, row, child):
    def walk(seen, saved):
        def choose(p):
            if p in seen:
                return saved if p == child else row[p](lambda x: x)
            return row[p](lambda x: walk(seen | {p}, x if p == child else saved))

        return gate(call, seen, [choose(p) for p in range(len(row))])

    return walk(set(), "a")


def score(v):
    n = len(v) - 1
    return 2 * n * n + n - len(set(v) & {"g", "G"})


def audit(m, depth, words):
    choices = [callback(w) for w in words]
    probes = [lambda _: "x", lambda x: x, lambda x: "G" + x]
    keys = [(), (0,), (1,), (0, 1), (2,)]
    values = {c: [c(f) for f in probes] for c in choices}
    cases = Counter()
    for n in range(1, depth + 1):
        for word in product(range(m), repeat=n):
            for end in [None, -1, *range(n)]:
                y = caller(word, end)
                for j in range(m):
                    for rest in product(choices, repeat=m - 1):
                        answers = {}
                        table = defaultdict(set)
                        for c in choices:
                            row = (*rest[:j], c, *rest[j:])
                            out = y(row)
                            diff = out != scan(y, row, j)
                            answers[c] = out, diff
                            for key in keys:
                                table[key, tuple(values[c][i] for i in key)].add(out)
                        for c, (out, diff) in answers.items():
                            costs = []
                            for key in keys:
                                obs = tuple(values[c][i] for i in key)
                                if len(table[key, obs]) == 1:
                                    costs.append(sum(map(score, obs)))
                            cost = min(costs)
                            assert cost + diff <= score(out), (word, end, j, values[c], out)
                            cases["changed" if diff else "equal"] += 1
                            if cost + diff == score(out) and diff:
                                cases["tight"] += 1
    return cases


if __name__ == "__main__":
    both = ("", "f", "g", "q", "qq", "qf", "fq", "qg", "gq", "qqq", "qgq", "gfq", "fqq")
    rows = audit(2, 4, both) + audit(3, 2, both[:7])
    assert rows["changed"] and rows["equal"] and rows["tight"]
    print("Trials", rows["changed"] + rows["equal"], dict(rows))
