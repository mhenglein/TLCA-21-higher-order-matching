"""Finite tests of the transfer of earlier comparisons in successive.md."""
from collections import Counter
from random import Random


def first(seq):
    return list(dict.fromkeys(seq))


def plain(parts):
    return [x for p in parts for x in p]


def generate(rng, stats):
    copies, size = rng.randint(2, 5), rng.randint(7, 12)
    # Four words of two pieces. An initial point can occur on both.
    pieces = []
    for _ in range(4):
        order = [rng.sample(range(size), rng.randint(3, size)) for _ in range(2)]
        cut = rng.randrange(1+sum(map(len, order)))
        prefix = set()
        for p, part in enumerate(order):
            for j, d in enumerate(part):
                if j + sum(map(len, order[:p])) < cut:
                    prefix.add((p, d))
        pieces.append((order, prefix))

    # (input gap, copy, site). Site 0 is its original reserved position.
    block = {d: rng.sample(range(copies), copies) for d in range(size)}

    def start(count):
        return [[[(d, a, 0) for d in line for a in
                  ([0] if count == 1 else block[d])] for line in parts]
                for parts, _ in pieces]

    def drop(token):
        d, a, x = token
        return d if not x else size+x-1 if x > 0 else x

    # Every site is put at a first index on its own piece. Old reserved
    # positions stay unconsumed after the insertion. Negative sites are
    # marks, positive sites are fresh gaps read at later steps.
    ops = []
    for i in range(7):
        chosen = rng.sample(range(size+2*i), rng.randint(3, 6))
        slots = {d: rng.randrange(3) for d in chosen}
        orders = []
        for _ in pieces:
            orders.append([(rng.randrange(3), x) for x in
                           rng.sample([2*i+1, 2*i+2, -1-i], 3)])
        ops.append((slots, orders))

    def run(count):
        words = start(count)
        log = {}
        for a in range(count):
            for i, (slots, output) in enumerate(ops):
                for t, parts in enumerate(words):
                    seen, trace = set(), []
                    for p, piece in enumerate(parts):
                        out = []
                        for tok in piece:
                            d, k, x = tok
                            name = drop(tok)
                            if a == k and name in slots:
                                slot = slots[name]
                                if slot not in seen:
                                    trace.append((p, slot, name))
                                    seen.add(slot)
                                    out.extend((d, a, site) for pos, site in output[t]
                                               if pos == slot)
                            out.append(tok)
                        parts[p] = out
                    if a:
                        assert log[i, t] == trace
                        stats["passing lists"] += 1
                    else:
                        log[i, t] = trace
        return words

    original, lifted = run(1), run(copies)

    def project(piece):
        return first(drop(x) for x in piece)

    def before(piece, predicate):
        j = next((i for i, x in enumerate(piece) if predicate(drop(x))), len(piece))
        return piece[:j]

    for t, (p0, p1) in enumerate(zip(original, lifted)):
        original_lists, incoming = pieces[t]
        for j, (a, b) in enumerate(zip(p0, p1)):
            assert project(a) == project(b)
            # Frozen input track and incoming P after the interval.
            assert project(x for x in b if not x[2]) == original_lists[j]
            def earlier(p):
                return [x for x in p if (j, x[0]) in incoming]
            assert project(earlier(a)) == project(earlier(b))
            stats["saved pieces"] += 1
        for label in (0, 1):
            def prefix(p):
                return project(before(plain(p), lambda x: x < 0 and x % 2 == label))
            assert prefix(p0) == prefix(p1)
            stats["new prefixes"] += 1
        incoming_order = plain(original_lists)
        stats["input repeats"] += len(incoming_order)-len(set(incoming_order))

    # A bounded join can reuse any list. Cut before one selected real
    # gap, follow every saved piece and compare to a paying position.
    for _ in range(6):
        ids = [rng.randrange(len(pieces)) for _ in range(4)]
        stop, pay = rng.sample(range(size), 2)

        def join(words):
            result = []
            end = False
            for t in ids:
                for line in words[t]:
                    keep = [] if end else before(line, lambda x: x == stop)
                    if len(keep) < len(line):
                        end = True
                    result.append(project(keep))
            return result

        old, new = join(original), join(lifted)
        assert old == new
        stats["joins"] += 1

        def requirements(parts, ref):
            word = plain(parts)
            k = word.index(pay) if pay in word else len(word)
            return [(i, k < sum(map(len, parts[:i]))+row.index(ref))
                    for i, row in enumerate(parts) if ref in row]

        for ref in range(size):
            left, right = requirements(old, ref), requirements(new, ref)
            assert left == right
            stats["reference appearances"] += len(right)


def controls():
    rng, stats = Random(210065), Counter()
    for _ in range(750):
        generate(rng, stats)
    print(dict(stats))


if __name__ == '__main__':
    controls()
