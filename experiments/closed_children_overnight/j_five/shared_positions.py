"""Finite checks of the copy argument in shared_positions.md."""

from itertools import permutations, product


# Two oppositely ordered lists of old gaps. Each old P_i needs the
# selection very near it. The old Q_i are left for a final upward test.
# D is a distinguished gap. Track 3 starts empty. Name case separates
# debts (lower) from gaps (upper), including the new name s read from
# different blocks. The only clipped tracks are specified by "cuts".
def start(order, mask):
    def pair(i, t):
        return (f"X{i}", f"p{i}", f"q{i}") if mask[i] & (1 << t) else (f"X{i}",)

    def line(t, strand):
        return sum((pair(i, t) for i in strand), ()) + ("D",)

    return (line(0, range(len(order))), line(1, order), ("D", "K"), ())


def before(r, a, b):
    return a in r and b in r and r.index(a) < r.index(b)


def poset(row, gaps, witness):
    return {x for x in gaps if before(row, x, witness)}


def mark(label, serial):
    return f"{label}@{serial}"


def apply(rows, aux, serial, last, cuts, pays, reversed_side=False):
    # Select D and one X. Use the first piece as the future image,
    # which retains its old name. Make the last copy at D except
    # in the deliberate negative control.
    def names(word):
        return tuple(mark(a, serial) for a in word)

    out = []
    for t, row in enumerate(rows):
        s = list(names("VrJ" if t != 3 else "VrsJ"))
        for name in row:
            if name == "D":
                body = names(("AMsLu", "LMuA", "AMuL", "")[t])
                if reversed_side and not last:
                    s.extend((mark("F", serial), *body, "D"))
                else:
                    s.extend(("D", *body, mark("F", serial)))
            elif name == aux:
                body = names(("BvC", "CBvs", "", "")[t])
                s.extend((name, *body, mark("E", serial)))
            elif name not in pays:
                s.append(name)
        if t in cuts:
            if t == 3 and not last:
                s = []
            else:
                end = mark("J", serial) if t == 3 else mark("A", serial) if last else "D"
                s = s[:s.index(end) + 1]
        assert len(s) == len(set(s))
        out.append(tuple(s))
    return tuple(out)


def check_target(rows, anchor):
    if not all(mark('A', anchor) in r for r in rows[:3]) or not all(mark('V', anchor) in r for r in rows):
        return False
    # G names A,V of the last copy. P uses them in two tests and
    # asks for an earlier B in a third. Debts s deliberately impose
    # different tests on different tracks.
    for t, row in enumerate(rows):
        for m in row:
            if m[0] == "p":
                return False
            if m[0] in "qv" or (m[0] == "s" and t == 1):
                if not any(a[0] == "B" for a in row[:row.index(m)]):
                    return False
            if m[0] == "r" or (m[0] == "s" and t == 3):
                if not before(row, mark("V", anchor), m):
                    return False
            if (m[0] == "u" and t in (0, 2)) or (m[0] == "s" and t == 0):
                if not before(row, mark("A", anchor), m):
                    return False
    return True


def emb(witness, output, serial, anchor, old):
    # Compute the proposed injection without using check_target.
    # V,J,D-block gaps go to the last copy, B,C,E to this repetition.
    def image(gap):
        if "@" not in gap:
            return gap
        return mark(gap[0], serial if gap[0] in "BCE" else anchor)

    compared = delayed = lost = 0
    for r, big in zip(witness, output):
        available = {x for x in big if x[0].isupper()}
        small = [x for x in r if x[0].isupper()]
        sub = tuple(map(image, small))
        assert tuple(x for x in big if x in sub) == sub
        # Check supports including clipped and invisible pieces.
        for a in "VJAMLFBCED":
            x = mark(a, serial)
            assert (x in small) == (image(x) in available)
        assert all((name in small) == (name in big) for name in old)
        for m in [mark(a, serial) for a in "rsuv"]:
            if m not in big:
                lost += m in r
                continue
            assert m in r
            needed = {image(x) for x in poset(r, small, m)}
            got = poset(big, sub, m)
            assert needed <= got
            compared += 1
            delayed += needed != got
        for m in [x for x in r if x.startswith("q")]:
            assert {image(x) for x in poset(r, small, m)} == poset(big, sub, m)
    return compared, delayed, lost

def cases():
    count = no_single = payments = later = clipped = wrong_order = 0
    for n in [1, 2, 3]:
        groups = range(n)
        names = ["D", "K", *(f"X{i}" for i in groups)]
        for order, mask in product(permutations(groups), product((1, 2, 3), repeat=n)):
            base = start(order, mask)
            for flags in product((False, True), repeat=3):
                cuts = {t for t, bit in zip((0, 1, 3), flags) if bit}
                trials = []
                # A p is paid when the selected X precedes it everywhere read.
                for i in groups:
                    x = f"X{i}"
                    pay = {f"p{j}" for j in groups
                           if all(f"p{j}" not in r or before(r, x, f"p{j}") for r in base)}
                    assert f"p{i}" in pay
                    trial = apply(base, x, i, True, cuts, pay)
                    trials.append(check_target(trial, i))
                    # Single P_i,Q_i question. Leave other gaps in place.
                    sub = tuple(tuple(a for a in r if a[0] not in "pq" or a[1:] == str(i))
                                for r in base)
                    assert check_target(apply(sub, x, i, True, cuts, pay), i)
                for sequence in permutations(groups):
                    count += 1
                    no_single += not any(trials)
                    rows = bad = base
                    for i in sequence:
                        x, pay = f"X{i}", {f"p{i}"}
                        assert all(f"p{i}" not in r or before(r, x, f"p{i}") for r in rows)
                        rows = apply(rows, x, i, False, cuts, pay)
                        bad = apply(bad, x, i, False, cuts, pay, True)
                    out = apply(rows, "X0", n, True, cuts, set())
                    assert check_target(out, n)
                    assert not check_target(apply(bad, "X0", n, True, cuts, set()), n)
                    wrong_order += 1
                    for i in groups:
                        wit = apply(base, f"X{i}", i, True, cuts, {f"p{i}"})
                        c, d, l = emb(wit, out, i, n, names)
                        payments += c
                        later += d
                        clipped += l
    print(count, "runs,", no_single, "without a sufficient single move")
    print(payments, "retained readings,", later, "later,", clipped, "dropped")
    print(wrong_order, "wrong-order runs failed")


if __name__ == "__main__":
    cases()
