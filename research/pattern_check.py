"""Finite checks for the pattern readings and the renaming in §§197–200.

At one type use two labels and two coordinates per pattern. A star reads
the shared tape entry, either 0 or 1. A singleton prescribes 2. Each
coordinate has a variable. The test checks row maps and variable readings.
It makes no claim about which tables matching instances can realize.
"""
from itertools import product

LABELS = range(2)
PATTERNS = list(product((None, 2), repeat=2))
COORDS = list(product(PATTERNS, range(2)))
TAPES = list(product(range(2), repeat=len(COORDS)))


def read(tape, coord, label):
    fixed = coord[0][label]
    return tape[coord] if fixed is None else fixed


def check():
    rows = need_renaming = need_reservation = 0
    for rho in product(LABELS, repeat=2):
        pulled = {u: tuple(u[0][g] for g in rho) for u in COORDS}
        for mark in [None] + COORDS:
            # Allocate index 1 only for the marked entry, index 0 for the rest.
            dest = {u: (pulled[u], int(u == mark)) for u in COORDS}
            reps = {dest[u]: u for u in COORDS}
            if mark is not None:
                assert reps[dest[mark]] == mark
                naive = [u for u in COORDS if pulled[u] == pulled[mark]][-1]
            for label in LABELS:
                old_label = rho[label]
                for tape in TAPES:
                    old = dict(zip(COORDS, tape))
                    new = {k: old[reps[k]] for k in reps}
                    mapped = {u: new[dest[u]] for u in COORDS}
                    if mark is not None:
                        assert mapped[mark] == old[mark]
                        need_reservation += old[naive] != old[mark]
                    changed = False
                    for u in COORDS:
                        value = read(new, dest[u], label)
                        assert value == read(mapped, u, old_label)
                        assert value == read(old, reps[dest[u]], old_label)
                        changed |= value != read(old, u, old_label)
                        if u[0][0] == u[0][1]:
                            assert read(old, u, 0) == read(old, u, 1)
                    rows += 1
                    need_renaming += changed

    # Two different tapes may disagree even when both labels use a star.
    star = ((None, None), 0)
    assert read({star: 0}, star, 0) != read({star: 1}, star, 1)
    assert (rows, need_renaming, need_reservation) == (18432, 13440, 5120)
    print(f"Checked {rows} rows. Omitting the renaming changes readings in "
          f"{need_renaming}. Ignoring the mark changes it in {need_reservation}.")


if __name__ == "__main__":
    check()
