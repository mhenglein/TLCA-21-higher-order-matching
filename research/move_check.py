"""Run the deterministic cases of LMCS Figure 3 used by audit §§21–22.

Indices of histories start at one. A closure stores an expression or address
and the position of its saved table. Ground right terms are f^k a.
This is a check on explicit inputs, not a general game interpreter.
"""
from typing import NamedTuple


class Expr(NamedTuple):
    head: str
    args: tuple = ()
    bind: tuple = ()


class State(NamedTuple):
    node: int
    left: object
    right: int
    theta: dict
    xi: dict


def play(tree, arg, depth, cap):
    # A string labels a lambda (empty for a dummy).
    # A pair labels a head and gives the addresses of its children.
    trace = [None, State(1, (arg,), depth, {}, {})]
    for pos in range(1, cap):
        node, left, right, theta, xi = trace[pos]
        label = tree[node]
        if isinstance(label, str):                    # A
            assert type(left) is tuple and len(left) == bool(label)
            if label:
                theta = {**theta, label: (left[0], pos)}
            node += 1
            head, _ = tree[node]
            if head in ('a', 'b'):                    # A1
                assert head == 'a' and right == 0
                trace.append(State(node, 'win', right, theta, xi))
                return trace
            if head == 'f':                           # A2
                assert right > 0
                left = '-'
            else:                                     # A3
                left, saved = theta[head]
                xi = trace[saved].xi
        elif label[0] == 'f':                         # B1
            assert left == '-' and right > 0
            node, = label[1]
            right -= 1
            left = ()
        else:                                         # C4
            assert isinstance(left, Expr) and len(label[1]) == len(left.bind)
            if left.bind:
                xi = {**xi, **{z: (child, pos) for z, child in zip(left.bind, label[1])}}
            node, saved = xi[left.head]
            theta = trace[saved].theta
            left = left.args
        trace.append(State(node, left, right, theta, xi))
    raise AssertionError("Position cap exceeded")


def example():
    # LMCS Example 4.1, Figure 1. Addressing is independent of play position.
    tree = [None, 'z', ('z', (3, 11)), 'x', ('f', (5,)), '', ('z', (7, 9)),
            'u', ('x', ()), '', ('b', ()), '', ('z', (13, 19)), 'y',
            ('z', (15, 17)), 's', ('s', ()), '', ('y', ()), '', ('a', ())]
    y2, y4 = Expr('y2'), Expr('y4')
    pair = Expr('y3', (y4,))
    v = Expr('y1', (y2,), ('y1', 'y2'))
    w = Expr('y3', (pair,), ('y3', 'y4'))
    first = play(tree, v, 1, 18)
    second = play(tree, w, 2, 34)
    expected = list(range(1, 9)) + list(range(11, 21))
    assert [s.node for s in first[1:]] == expected
    assert [s.node for s in second[1:]] == (
        list(range(1, 9)) + list(range(3, 9)) + [11, 12] +
        [13, 14, 15, 16, 15, 16, 17, 18] * 2 + [19, 20])
    for t, ends in [(first, [4]), (second, [4, 10])]:
        assert [p for p, s in enumerate(t) if s and s.left == '-'] == ends
        assert t[-1].left == 'win'
    t = second
    for p in (8, 14):
        assert t[p].theta['u'] == (pair, p-1)
    # A3 writes u, then reads x at address 8 in Figure 1.
    assert t[8].left == pair and t[8].theta['x'] == (pair, 3)
    assert t[14].left == y4 and t[14].theta['x'] == (y4, 9)
    assert t[15].node == 11
    assert t[26].theta['y'] == (y4, 25)
    for p in (21, 29):
        assert t[p-1].left == pair and t[p].left == (y4,)
        assert t[p].xi is t[p-2].xi and t[p].theta is t[p-3].theta
        assert t[p+1].theta == {**t[p-3].theta, 's': (y4, p)}
        assert t[p+2].theta is t[p+3].theta is t[p-3].theta
        assert t[p+2].xi is t[p].xi and t[p+3].xi is t[17].xi
    assert t[33].theta is t[2].theta
    assert t[19][:3] == t[27][:3] and t[19].theta['y'] != t[27].theta['y']
    assert (t[24].left, t[32].left) == (pair, y4)
    print("LMCS Figures 5 and 8. Successful paths with 18 and 34 positions.")


def repeated(n):
    # z (lambda s.s) (lambda h.h^n a), with a dummy on each ground argument.
    tree = [None, 'z', ('z', (3, 5)), 's', ('s', ()), 'h']
    for k in range(n):
        tree.extend([('h', (7+2*k,)), ''])
    tree.append(('a', ()))
    u = Expr('u')
    arg = Expr('g', (Expr('d', (u,), ('u',)),), ('d', 'g'))
    run = play(tree, arg, 0, 6*n+6)
    saved = []
    for pos, s in enumerate(run):
        if s and s.node == 4:
            assert (s.left, s.right) == (u, 0)
            child, origin = s.xi['u']
            assert run[origin].node + 1 == child
            assert run[pos+1].node == child
            saved.append(child)
    assert saved == [7+2*k for k in range(n)]
    assert run[-1].left == 'win'


if __name__ == '__main__':
    example()
    for n in range(1, 33):
        repeated(n)
    print("One fixed equation. Distinct live returns at the same leaf for n = 1 to 32.")
