"""Examples for cut_bound.md. Tracks, prefix copies and end selections."""
from collections import Counter
from random import Random


def first(seq):
    return list(dict.fromkeys(seq))


def flat(parts):
    return [x for p in parts for x in p]


def trial(rng, totals):
    n = rng.randint(4, 8)
    rounds = 6
    # The first two words pass. Each of the others has its own
    # terminal region. It may be read earlier on another word.
    words = []
    ends = {}
    prefixes = {}
    for t in range(5):
        end = None if t < 2 else t-2
        other = [x for x in range(n) if x != end]
        a = rng.sample(other, rng.randint(1, len(other)))
        b = rng.sample(other, rng.randint(1, len(other)))
        if end is not None:
            b.append(end)
        ends[t] = end
        words.append([a, b])
        prefixes[t] = rng.randint(0, len(a)+len(b))

    copies = {g: [g] + rng.sample([x for x in range(n) if x != g], n-1)
              for g in range(n)}
    plans = []
    for i in range(rounds+1):
        pool = list(range(n+2*i))
        sel = rng.sample(pool, rng.randint(3, len(pool)))
        slots = {d: rng.randrange(4) for d in sel}
        if i:
            slots[n+2*(i-1)] = 4  # payment in the old guard
        if i == 0:
            for t in range(3):
                slots[t] = 5+t
        emit = {}
        for t in range(len(words)):
            bill = rng.choice(sorted(set(slots.values())))
            if i == 0 and t >= 2:
                bill = 5+t-2
            if i < rounds:
                emit[t] = (bill, rng.choice(sorted(set(slots.values()))))
        plans.append((slots, emit))
    stops = {}

    def run(expanded):
        def entry(t):
            out = []
            p = 0
            for part in words[t]:
                seg = []
                for g in part:
                    order = (copies[g] if g != ends[t] else [g]) if expanded else [-1]
                    seg.extend((p, g, c, g) for c in order)
                    p += 1
                out.append(seg)
            return out
        rows = [entry(t) for t in range(len(words))]
        log = {}
        for c in range(n) if expanded else [-1]:
            for i, (sel, emit) in enumerate(plans):
                for t, parts in enumerate(rows):
                    prefix = [(g, d) for _, g, j, d in flat(parts)
                              if j == c and d in sel]
                    full = first(sel[d] for g, d in prefix)
                    if not expanded:
                        # Fix the stopping response of the table on the
                        # original. All copies must use the same response.
                        triggers = {x: next(g for g, d in prefix if sel[d] == x)
                                    for x in full}
                        at_end = [x for x in full if triggers[x] == ends[t]]
                        stops[i, t] = (at_end[0] if at_end and
                                       (i == 0 or rng.randrange(2)) else None)
                    log[c, i, t] = full
                    if i:
                        local = [d for _, _, j, d in flat(parts) if j == c]
                        if -i in local:
                            assert local.index(n+2*(i-1)) < local.index(-i)
                            totals["direct comparisons"] += 1
                    seen = set()
                    cut = False
                    for k, part in enumerate(parts):
                        res = []
                        for token in part:
                            if cut:
                                break
                            p, g, j, d = token
                            if j == c and d in sel:
                                x = sel[d]
                                if x not in seen:
                                    seen.add(x)
                                    if i < rounds:
                                        m, v = emit[t]
                                        if m == x:
                                            res.extend([(p, g, c, n+2*i),
                                                        (p, g, c, -1-i)])
                                        if v == x:
                                            res.append((p, g, c, n+2*i+1))
                                    if stops[i, t] == x:
                                        assert g == ends[t]
                                        cut = True
                                        totals["stops"] += int(expanded)
                                        break
                                # One unused reservation per placement
                                # before the residual for another use.
                                res.append((p, g, c, (i, x, d)))
                            res.append(token)
                        parts[k] = res
        return rows, log

    base, orig = run(False)
    actual, log = run(True)
    for t, (old, new) in enumerate(zip(base, actual)):
        for k, (a, b) in enumerate(zip(old, new)):
            for p in (prefixes[t], n*3):
                assert first(x for pos, _, _, x in a if pos < p) == first(
                    x for pos, _, _, x in b if pos < p)
                totals["piece orders"] += 1
        seq = flat(new)
        other = flat(old)
        for label in (0, 1):
            def before_mark(row):
                for j, (_, _, _, x) in enumerate(row):
                    if isinstance(x, int) and x < 0 and x % 2 == label:
                        return first(v for _, _, _, v in row[:j])
                return first(v for _, _, _, v in row)
            assert before_mark(seq) == before_mark(other)
            totals["new prefixes"] += 1
        # For each event form one family of end selections.
        # Keep the first index positions of the union on this word.
        def end(i, owner):
            out = {}
            for j, (_, _, c, tok) in enumerate(seq):
                if (owner is None or c == owner) and isinstance(tok, tuple):
                    h, x, _ = tok
                    if h == i:
                        out.setdefault(x, j)
            return out
        for i in range(rounds+1):
            chosen = end(i, None)
            for c in range(n):
                raw = log[c, i, t]
                projected = list(end(i, c))
                assert raw == orig[-1, i, t][:len(raw)]
                assert projected == raw[:len(projected)]
                assert projected == list(chosen)[:len(projected)]
                totals["shorter"] += int(len(projected) < len(chosen))
                totals["members"] += 1
            if i:
                for j, (_, _, _, x) in enumerate(seq):
                    if x == -i:
                        assert chosen[4] < j
                        totals["first payments"] += 1
            if i < rounds:
                bill = plans[i][1][t][0]
                if bill in chosen:
                    trigger = chosen[bill]
                    winner = seq[trigger][2]
                    earlier = [j for j, (_, _, c, x) in enumerate(seq)
                               if c == winner and x == -1-i]
                    assert len(earlier) == 1 and earlier[0] < trigger
                    assert end(i+1, None)[4] < earlier[0]
                    totals["next references"] += 1

    # At a bounded join, select a later cutoff at an old name.
    # Every surviving position of a passive mark must still have
    # a prior paying reservation, even in a repeated list.
    for _ in range(4):
        use = rng.choices(range(len(words)), k=3)
        cutoff = rng.randrange(n)
        def joined(rows):
            parts = []
            done = False
            for t in use:
                for piece in rows[t]:
                    seen = []
                    for _, _, _, d in piece:
                        if done or d == cutoff:
                            done = True
                            break
                        seen.append(d)
                    parts.append(seen)
            return parts
        left, right = joined(base), joined(actual)
        assert [first(a) for a in left] == [first(a) for a in right]
        paid = set()
        for token in flat(right):
            if isinstance(token, tuple):
                i, x, _ = token
                if x == 4:
                    paid.add(i)
            elif token < 0:
                assert -token in paid
                totals["joined comparisons"] += 1
        totals["joins"] += 1


if __name__ == "__main__":
    stats = Counter()
    random = Random(210069)
    for _ in range(500):
        trial(random, stats)
    print(dict(sorted(stats.items())))
