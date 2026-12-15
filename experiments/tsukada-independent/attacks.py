"""Try to fool all the equations with a single closed term. See follow-up.md."""
from displays import (A, D, R, U, a, allocator, app, base, bind, c, channels, column,
                      examples, manuscript, patterns, pi, reader, resolve, unary)
from finite import evaluate, infer


tables = dict(zip(("empty", "equal", "unequal", "length"), examples))
systems = {k: manuscript(t) for k, t in tables.items()}


def candidate(case, labels, paths, states=None):
    """Physical allocation chain, independent slot sequences and state sources."""
    m = 3 + 2 * sum(len(u) + len(v) for u, v in tables[case])
    n = len(labels)
    if states is None:
        states = list(range(n + 1))
    assert len(paths) == 4 and len(states) == n + 1
    assert all(0 <= source <= i for i, source in enumerate(states))
    args = [("s0", D)] + [(f"a{j}", A) for j in range(m)] + [("read", R)]
    words = []
    for ch, path in zip(channels, paths):
        term = "z"
        for x in reversed(path):
            term = app(f"{ch}{x}", term)
        words.append(unary("z", term))
    term = app("read", f"s{states[n]}", *words)
    for j in reversed(range(n)):
        callback = [(f"s{j+1}", D)] + [(f"{ch}{j}", U) for ch in channels]
        term = app(f"a{labels[j]}", f"s{states[j]}", bind(callback, term))
    return resolve(bind(args, term))


def failures(case, term):
    unknown, rows = systems[case]
    assert infer(term, ()) == unknown
    env = (lambda: evaluate(term, ()),)
    bad = {}
    for i, (name, lhs, rhs) in enumerate(rows, 1):
        got = evaluate(lhs, env)
        if got != evaluate(rhs, ()):
            bad[i] = (name, got)
    return bad


length_labels = [2, 0, 3, 4, 5, 6, 7, 8]
length_order = list(range(8))
length_visit = [0, 2, 4, 1, 3, 5, 6, 7]
skew = [0, 2, 4, 6, 1, 3, 5, 7]
short_labels = length_labels[:6]
short_order = length_order[:6]
short_visit = length_visit[:6]


def stream(t):
    if isinstance(t, int):
        yield t + 1
    else:
        yield 0
        yield from stream(t[0])
        yield from stream(t[1])


def beta(term):
    """Normal order, without sharing. Closed ground outputs are just c^n(a)."""
    env, stack, tally = (), [], 0
    while True:
        if term == 1:
            assert not stack
            return tally
        if term == 2:
            assert len(stack) == 1
            tally += 1
            term, env = stack.pop()
            continue
        tag, fields = term
        if tag == 0:
            term, env = env[fields]
        elif tag == 3:
            term, x = fields
            stack.append((x, env))
        else:
            assert tag == 4
            env = (stack.pop(),) + env
            term = fields[1]


def emit(file, case, name, term, expected):
    unknown, rows = systems[case]
    got = failures(case, term)
    for i, (kind, left, right) in enumerate(rows, 1):
        closed = app((4, (unknown, left)), term)
        actual = beta(closed)
        assert actual == got.get(i, (kind, beta(right)))[1], (name, i, actual)
    assert list(got) == expected, (name, got)
    print(case, name, "failed rows", got)
    code = ",".join(map(str, got)) or "pass"
    print(name, case, code, *stream(term), file=file)


def one_site():
    # The term only uses one allocator. Try every column for that label.
    # Among admissible flags, only First(false) and paid reject.
    term = resolve(bind([("d", D), ("A", A), ("r", R)], app("A", "d", bind(
        [("s", D)] + [(x, U) for x in channels], app("r", "d", *channels)))))
    bad = []
    cases = list(base()) + [(flags, *column(*flags)) for flags in patterns() if flags]
    for key, root, slot, rd, target in cases:
        applied = app(term, resolve(root), resolve(slot), resolve(rd))
        assert infer(applied, ()) == 0
        result = beta(applied)
        if result != beta(target):
            bad.append((key, result))
    assert bad == [("paid", 2), (("first", 0), 0)]
    print(len(cases), "one-label tests", bad)


def examples_to_check(f):
    # One allocator call. Substitute the root d for the supplied state s.
    for case in tables:
        cheat = candidate(case, [0], [[0]] * 4, [0, 0])
        assert failures(case, cheat) == {27: ("paid", 2)}
        emit(f, case, "ignore-state", cheat, [27])

    p, v = length_order, length_visit
    for name, x, y, bad in [
            ("honest-order", v, v, [45]), ("move-separator", v, skew, [32]),
            ("swap-channels", skew, v, [31, 42, 45]),
            ("omit-both", short_visit, short_visit, [8, 31, 32, 42]),
            ("omit-second", v, short_visit, [9, 32, 45])]:
        emit(f, "length", name, candidate("length", length_labels, [p, x, y, p]), bad)
    p, v = short_order, short_visit
    for case in ("equal", "unequal"):
        term = candidate(case, short_labels, [p, v, v, p])
        emit(f, case, "one-tile", term, [] if case == "equal" else [43])
    repeated = candidate("equal", short_labels, [p * 2, v * 2, v * 2, p * 2])
    emit(f, "equal", "repeated", repeated, [])
    # One unused physical site. The next site takes the original state.
    paths = [[i + 1 for i in w] for w in (p, v, v, p)]
    extra = candidate("equal", [1] + short_labels, paths, [0, 0, 2, 3, 4, 5, 6, 7])
    emit(f, "equal", "inactive", extra, [])
    # Successor by itself is outside the two-valued query language.
    count = [resolve(pi[0])] + [resolve(allocator(slots={"O": c}))] * 7 + [
        resolve(reader(app("O", a)))]
    ordinary = candidate("equal", short_labels, [p, v, v, p])
    query = [app(t, *count) for t in [ordinary, repeated, extra]]
    assert all(infer(t, ()) == 0 for t in query)
    results = [beta(t) for t in query]
    assert results == [6, 12, 6]
    print("outside the two-valued language", results)


if __name__ == "__main__":
    import sys
    one_site()
    with open(sys.argv[1], "w") as file:
        examples_to_check(file)
