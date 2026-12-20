"""Section 25. Independence of every (leaf address, ancestor) test.

Python 3.9+, standard library and ../check.py. Run without -O.
Cases with seven marks or fewer exhaust the subsets on each tested tree.
"""
from collections import Counter

from bounded_returns import G, domains, lam, normal, o, order, validate
from closed_paths import Shape, fork, paths, product, tests, tower, verdict
from crossing import iterative
from support import exact


def check_product(outputs, failures, counts):
    t = product(outputs)
    row = lam([o, G], lambda _, h: t(h))
    assert exact(row) == (failures == 0)
    counts['head products'] += 1
    # A failed conjunction can have an exponentially deep normal form.
    # Check the entire chain only up to 128 occurrences of the observer.
    if failures <= 7:
        assert iterative(row) == (failures == 0)
        code = normal(t)[1]
        for _ in range(2**failures):
            assert code[0] == 0 and len(code[1]) == 1
            code = code[1][0]
        assert code == (1, ())
        counts['full product chains'] += 1


def marked_candidate(tree, omitted):
    """Use the syntax of the target only, never the generated tests."""
    def build(node, path, older):
        def body(*vs):
            h = vs[node.head]
            if node.children:
                return h(*(build(c, path+(j,), older+(h,))
                           for j, c in enumerate(node.children)))
            assert h.ty == o
            e = h
            for i, f in enumerate(older):
                if (path, i) in omitted:
                    # Only the selected child needs a copy of the preceding body.
                    e = f(*(lam(domains(ty), lambda *xs: e if j == path[i] else h)
                            for j, ty in enumerate(domains(f.ty))))
            return e
        return lam(node.spine(), body)
    return build(tree, (), ())


def subsets(n):
    if n <= 7:
        return range(1 << n)
    all_bits = (1 << n) - 1
    return sorted({0, all_bits, all_bits//3, all_bits*2//3}
                  | {1 << i for i in range(n)}
                  | {all_bits ^ (1 << i) for i in range(n)})


def exercise(tree, counts):
    target = tree.term()
    validate(target, set())
    tests_by_address = {(tuple(j for _, j in path[:-1]), i): t
                        for (path, i), t in tests(target).items()}
    assert all(i is not None for _, i in tests_by_address)
    leafs = [x for x in tree.addresses() if not any(
             y[:-1] == x for y in tree.addresses() if y)]
    assert set(tests_by_address) == {(a, i) for a in leafs for i in range(len(a))}
    m = len(tests_by_address)
    counts['targets'] += 1
    counts['marks'] += m
    counts['exhaustive'] += m <= 7
    seen = set()
    for mask in subsets(m):
        chosen = {key for j, key in enumerate(tests_by_address) if mask >> j & 1}
        candidate = marked_candidate(tree, chosen)
        validate(candidate, set())
        code = normal(candidate)
        assert candidate.ty == target.ty and (normal(target) == code) == (not chosen)
        assert code not in seen
        seen.add(code)
        if chosen:
            try:
                paths(candidate)
            except ValueError:
                pass
            else:
                raise AssertionError("older binder absent from the modified leaf")
        outputs = {k: t(candidate) for k, t in tests_by_address.items()}
        observed = {k for k, t in outputs.items() if not verdict(t, True, counts)}
        assert observed == chosen
        # Check the whole product and the complementary conjunction.
        check_product(list(outputs.values()), len(chosen), counts)
        keep = [t for k, t in outputs.items() if k not in chosen]
        if keep:
            check_product(keep, 0, counts)
        counts['patterns'] += 1
        counts['individual bits'] += m


def main():
    a, b = Shape((), (o,)), Shape((), (o,), 1)
    same = Shape((a, a))
    t = tower(1)
    cases = (t, tower(6), same, fork(a, b), fork(t, t, b), fork(same, b),
             fork(tower(2), fork(a, b)), fork(fork(t, a), same),
             fork(same, same, fork(b, t)))
    counts = Counter()
    for tree in cases:
        exercise(tree, counts)
    print('orders', sorted(set(order(tree.ty) for tree in cases)))
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
