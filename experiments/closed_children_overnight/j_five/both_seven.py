"""Rows (B7), Section 23.3. Python 3.9+, without -O.

Build the 15 supplies from their two readings, including both stars.
Check the seven-block upper witness and the 15 six-block witnesses
when one row is removed. The lower proof is mathematical.
"""
from both_fixed import x, y, wx, wz
from both_merge import argument, body, verify_rows, xx, yy
from bounded_returns import lam, o
from prefix_equation import transfer
from prefix_three import witness


ROWS = tuple(tuple(r.split(',')) for r in (
    '!l,r- !r,r+rl l!r,rl+ll r!,lr- r!,rl- '
    'r!l,rl+ll r-,!r r-,l! rl-,rl! +ll,!r '
    'r+rl,l!r r+rl,r!l !r,*l+ll *l-,!l @lr,l!r'
).split())


def seven():
    a, b = y(1, x(2)), x(2, y(1))
    p = xx(0, x(2), y(0))
    v = yy(3, yy(0, x(3, y(1)), y(1)), wx(4, x(3)))
    w = xx(3, b, xx(4, wz(5, y(4)), y(4, x(2))))
    return xx(1, yy(2, p, a), yy(2, yy(6, v, w), b))


# Preorder. x0 and y0 have codes 0 and 1 through x5 and y5 at a and b.
# Each dot means a leaf. Entry i skips ROWS[i].
DROP = (
    '20468ba1...a.....1..571983...a.b8....8ba9...a..94...43...',
    '2504..1..34..4..571983...a.b8...3..8ba9...a..94...63..4..',
    '2504..1..34..4..571983...a.b8...3..8ba9...a..94...43...',
    '2504..1..34..4..59b143...3..87...6a3..8..74...43...',
    '2504..1..34..4..57163...3..83..b96...43...43...',
    '2504..1..34..4..571983...a.b8...3..843...94...43...',
    '2504..1..34..4..59b143...3..87...6a3..8..74...718.94....43...',
    '254..34..4..59b34...87...6a3..8..74...43...',
    '2504..1..34..4..571983...a.b8...3..8a3..9..94...43...',
    '032..52..1..3541...681..ba7...a..78.9b4..2....21...',
    '2504..1..34..4..59b183...3..87...6a3..8..74...43...',
    '2504..1..34..4..79183...4a3..65...5..a3..1b8...8..63..3..',
    '254..34..4..5683..ba7...a..8.b10..30...74...43...',
    '0123456789b.a...........3541...684..ba7...a..78.9b4..2....21...',
    '032..12...3541...681..ba7...a..78.9b4..2....21...',
)


def parse(code):
    seq = iter(code)

    def build():
        k = next(seq)
        return None if k == '.' else (int(k, 12), build(), build())

    t = build()
    assert next(seq, None) is None
    return t


def verify():
    assert len(ROWS) == len(set(ROWS)) == len(DROP) == 15
    t = seven()
    total = verify_rows(t, ROWS, 7)
    print('seven blocks, typed hits', total)
    ys = [argument(row) for row in ROWS]
    transfer(ys, witness(2, 7, body(t, 7)), 7, lam([ys[0].ty, o], lambda u, z: z))
    count = 0
    for i, code in enumerate(DROP):
        count += verify_rows(parse(code), ROWS[:i]+ROWS[i+1:])
    assert count == 210
    print('six blocks, single deletions, typed hits', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    verify()
