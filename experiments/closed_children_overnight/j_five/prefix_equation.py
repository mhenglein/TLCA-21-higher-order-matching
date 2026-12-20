"""Transfer the prefix examples to one pure equation (§23.4). Python 3.9+.

Count occurrences in the written left side, not its expanded normal form.
The cost of a solution counts the occurrences of its parameter Y on a
branch after it has been put in long form.
"""
from itertools import permutations
from math import factorial

from bounded_returns import G, Term, arrow, b, lam, normal, o, order, validate
from equation_roundtrip import equal, equation
from left_landmarks import family
from lists_prepare import replace
from prefix_four import NAMES, planted, request
from prefix_orders import chain
from prefix_three import witness
from replay import J
from support import exact


def occurrences(t, x):
    return int(t is x) + sum(occurrences(u, x) for u in t.args)


def cost(t):
    # For a closed solution the first binder has level zero.
    def read(node):
        head, kids = node
        return int(head == 0) + max((read(k) for k in kids), default=0)
    return read(normal(t)[1])


def transfer(ys, answer, d, wrong):
    x = Term(arrow(ys[0].ty, o, o), 'var')
    assert order(x.ty) == 5 and order(J.ty) == 4
    assert answer.ty == wrong.ty == x.ty
    validate(answer, set())
    validate(wrong, set())
    assert cost(answer) == d
    left = equation(x, [(0, (y, b)) for y in ys])
    validate(left, {x})
    assert occurrences(left, x) == len(ys)
    # Apply a single closed abstraction, suspension intact. The
    # iterative checker distinguishes J by its two fresh head tests.
    abstracted = Term(arrow(x.ty, J.ty), 'lam', x, left)
    validate(abstracted, set())
    for solution, expected in ((answer, True), (wrong, False)):
        row = lam([o, G], lambda spare, h: abstracted(solution)(h))
        assert exact(row) == expected
    if d > 12:
        print('one X, occurrences', len(ys), 'Y depth', d, 'closed hit and failed control')
        return
    assert equal(replace(left, {x: answer}), J, ())
    # An ambient function at a second atom supplies an unused spare.
    a = Term('alpha', 'var')
    h = Term(arrow('alpha', o), 'var')
    opened = lam([ys[0].ty, o], lambda y, z: answer(y, h(a)))
    validate(opened, {a, h})
    assert equal(replace(left, {x: opened}), J, (a, h))
    # A free rigid head cannot answer the observer by capture.
    bad = lam([ys[0].ty, o], lambda y, z: h(a))
    assert not equal(replace(left, {x: bad}), J, (a, h))
    assert not equal(replace(left, {x: wrong}), J, ())
    print('one X, occurrences', len(ys), 'Y depth', d, 'closed and open hits, two controls')


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    for m in (2, 3, 4):
        tags = tuple(permutations(range(m), m-2))
        d = 2*factorial(m)
        names = 'ACVW' if m == 2 else NAMES
        ys = [request(m, tag, name) for tag in tags for name in names]
        answer = witness(m, d, planted(m, tags))
        wrong = lam([ys[0].ty, o], lambda y, z: z)
        transfer(ys, answer, d, wrong)
    for m, n in ((3, 1), (3, 2), (3, 3), (4, 12)):
        path, ys = family(m, n)
        d = factorial(m)+n
        answer = chain(m, d, path)
        wrong = chain(m, d, [(1-i if i < 2 else i, j) for i, j in path])
        transfer(ys, answer, d, wrong)


if __name__ == '__main__':
    main()
