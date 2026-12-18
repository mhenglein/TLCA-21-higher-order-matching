"""Bounded comparisons for word_joins.md. No matching or general order oracle."""

from itertools import chain, permutations, product


def lists(names):
    return list(chain.from_iterable(permutations(names, n) for n in range(len(names) + 1)))


def minimum(rows, recipe):
    # Read each new name at its first item and its old rank there.
    names = set(chain.from_iterable(rows))
    return tuple(sorted(names, key=lambda name: min(
        (i, rows[t].index(name)) for i, t in enumerate(recipe) if name in rows[t])))


def direct(rows, recipe):
    return tuple(dict.fromkeys(chain.from_iterable(rows[t] for t in recipe)))


def moves(row):
    yield row
    if "m" in row:
        j = row.index("m")
        old = row[:j] + row[j+1:]
        yield old
        for i in range(j+1, len(row)):
            yield old[:i] + ("m",) + old[i:]


def first_check():
    joins = weak = 0
    for rows in product(lists("xym"), repeat=2):
        for recipe in ((0, 1), (1, 0), (1, 0, 1, 0), (0, 0, 1)):
            actual = direct(rows, recipe)
            assert minimum(rows, recipe) == actual
            joins += 1
            for new in product(*map(moves, rows)):
                dest = direct(new, recipe)
                assert dest in moves(actual)
                weak += 1
    print(joins, "first-item comparisons,", weak, "mark weakenings")


# Two inputs contributing tracks to one output in different orders.
# G requires the selected A. Each m of the first child must see this
# same A on both tracks and the other gap together with B on track one or C on track two.
# On the tracks the order within a child is retained.
def earlier(row, gap, m):
    return gap in row and row.index(gap) < row.index(m)


def joined(left, right):
    top = right[0] + left[0]
    bot = right[1] + left[1]
    opts = []
    for m in "pq":
        opts.append({a for a in "XY" if earlier(top, a, m)
                     and earlier(bot, a, m)
                     and ((earlier(top, "B", m) and earlier(top, "Y" if a == "X" else "X", m))
                          or (earlier(bot, "C", m) and earlier(bot, "Y" if a == "X" else "X", m)))})
    return bool(opts[0] & opts[1]), all(opts)


def factored(left, right):
    top, bot = left
    for a in "XY":
        # H names the same a in both tests. Pass a subset of
        # alternatives for B,C to the other child.
        for b, c in product((False, True), repeat=2):
            good_right = (not b or "B" in right[0]) and (not c or "C" in right[1])
            other = "XY".replace(a, "")
            good_left = all(earlier(top, a, m) and earlier(bot, a, m)
                            and ((b and earlier(top, other, m)) or (c and earlier(bot, other, m)))
                            for m in "pq")
            if good_left and good_right:
                return True
    return False


def clauses():
    count = positive = error = 0
    for left in product(permutations("XYpq"), repeat=2):
        for right in product(lists("BC"), repeat=2):
            win, independent = joined(left, right)
            assert win == factored(left, right)
            error += independent and not win
            count += 1
            positive += win
    print(count, "clause checks,", positive, "positive,", error, "independent errors")
    assert error > 0


def bits(xs, keep):
    v = [0, 0]
    for i in keep:
        s, mask = xs[i]
        v[s] |= mask
    return v


def first(xs, tracks, keep):
    return [list(dict.fromkeys(xs[i][0] for i in row if i in keep)) for row in tracks]


def thin(xs, tracks):
    chosen = set()
    for s in range(2):
        for row in tracks:
            for i in row:
                if xs[i][0] == s:
                    chosen.add(i)
                    break
    by_order = chosen.copy()
    for s in range(2):
        for bit in (1, 2, 4, 8):
            for i, pair in enumerate(xs):
                if pair[0] == s and pair[1] & bit:
                    chosen.add(i)
                    break
    return by_order, chosen


def accepts(masks):
    return all(not (v & a) or (v & b) for v in masks for a, b in ((1, 2), (4, 8)))


def payments():
    count = lost = false_yes = false_no = 0
    for xs in product(product((0, 1), (0, 1, 2, 4, 8, 5, 10)), repeat=4):
        all_ids = range(len(xs))
        exact = bits(xs, all_ids)
        for tracks in [((0, 2), (1, 0)), ((0, 3, 1), (1, 2, 3))]:
            ordered, kept = thin(xs, tracks)
            assert bits(xs, kept) == exact
            assert first(xs, tracks, all_ids) == first(xs, tracks, kept)
            test = bits(xs, ordered)
            lost += test != exact
            false_yes += bool(accepts(test) and not accepts(exact))
            false_no += bool(not accepts(test) and accepts(exact))
            count += 1
    assert false_yes and false_no
    print(count, "support cases,", lost, "changed masks without label copies,",
          false_yes, "false acceptances,", false_no, "false rejections")


def inner():
    from random import Random
    from paired import build, normalize, reduced, reentry, scan, tables

    rng = Random(91671)
    n = agree = both = 0
    for k in (2, 3):
        examples = [build(rng, k, d) for d in (0, 1, 2) for _ in range(5)]
        if k == 2:
            examples.append(reentry())
        for ctx in examples:
            outer, inside = tables(ctx, k)
            for _ in range(75):
                left, right = [tuple(rng.choices(range(k+2), k=rng.randrange(9)))
                               for _ in range(2)]
                rho = reduced(i for i in left if i < k)
                stream = [('v', i) if i < k else ('x', i-k) for i in left]
                first, end = scan(outer, stream, 'H')
                result = None
                if end == "H":
                    prefix = tuple(i if tag == 'w' else i+2 for tag, i in first)
                    letters = {j+2-k for j in set(right) if j >= k}
                    for j in set(right).intersection(range(k)):
                        answer = inside[rho, j]
                        if answer is None:
                            break
                        letters.update(answer)
                    else:
                        # Keep unselected memberships. Ignore overlap only
                        # when comparing with the normalized pair.
                        result = prefix, letters - set(prefix)
                        both += bool(letters & set(prefix))
                for order in (right, tuple(reversed(right))):
                    actual = normalize(ctx, k, 2, left, order)
                    assert result == (actual and (actual[0], set(actual[1])))
                    n += 1
                    agree += int(result is not None)
    print(n, "typed inner comparisons,", agree, "successes,", both,
          "pairs of tests with memberships on both sides")


if __name__ == "__main__":
    first_check()
    clauses()
    payments()
    inner()
