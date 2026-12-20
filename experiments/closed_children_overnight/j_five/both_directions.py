"""Two initial directions, Section 23.3. Python 3.9+.

Check the eight maximal sets in each cell, the three- and five-call
witnesses and one pure equation. At depth four check a finite obstruction
using the joint trace lemma and separate literal rows."""
from collections import defaultdict
from functools import lru_cache
from itertools import product

from both_chains import DIRS, GUARDS, cases, first, request
from both_projection import via
from bounded_returns import G, P, arrow, b, g, lam, normal, o, order, validate
from lists_prepare import check, replace
from prefix_equation import cost, transfer
from prefix_four import ask

C = arrow(P, P, o)
Y = arrow(C, o)
PAIRS = tuple(product(range(2), repeat=2))


def cell(d, e):
    a, z = DIRS[d], DIRS[e]
    r, w = DIRS[1-d], DIRS[1-e]
    swap = d != e
    if swap:
        a, z, r, w = z, a, w, r
    # The third ordinary row also determines which final mate can be read.
    rows = [(a+'!', z+'-'), (a+r+'-', z+'!'), (a+r+'!', z+w+'-')]
    for i in DIRS:
        rows.extend([(a+'!'+r, z+'+'+z+i),
                     (a+'+'+a+i, z+'!'+w),
                     (a+r+'+'+r+i, z+'!'+w)])
    return tuple((y, x) if swap else (x, y) for x, y in rows)


def kind(word):
    s = word.lstrip('*')
    d = first(s)
    e = DIRS[1-DIRS.index(d)]
    exact = {d+'-': '0', d+'!': 'h', d+'!'+e: 'c', d+e+'-': 'd', d+e+'!': 'e'}
    if s in exact:
        return exact[s]
    if s[0] == '+' or s.startswith(d+'+'+d):
        return 's'
    if s.startswith(d+'+'+e):
        return 'p'
    assert s.startswith(d+e+'+') or s[0] == '@'
    return 't'


def accepts(j, a, z):
    """The four sets when X has the first mate. The input has a guard."""
    if a == '0':
        return False
    if a in 'hs':
        return True
    if j == 0:
        return a != 'd'
    if z in '0h':
        return z == 'h' and a != 'c'
    if z == 's':
        return True
    if a == z == 'c':
        return False
    if j == 1:
        return z != 'd' and not (a == 'c' and z == 'e')
    if a == 'd':
        return False
    if j == 2:
        return not (z == 'c' and a in 'et')
    assert j == 3
    return a != 'c' and not (a == 'e' and z == 'c')


def base(t):
    return t(b, b)


def term(y, j, swap, d, e):
    def v(side, arm, ground):
        l = lam([P], lambda u: u(ground(), ground()))
        r = lam([P], arm)
        a, c = (r, l) if (d, e)[side ^ swap] else (l, r)
        return via(y, side ^ swap, a, c)

    def other():
        return v(1, base, lambda: b)

    def child(t):
        if j == 0:
            return t(other(), other())

        def finish(u):
            if j == 1:
                return u(base(t), base(t))
            if j == 2:
                return t(base(u), base(u))
            return v(0, lambda s: s(base(u), base(u)), lambda: base(u))

        return v(1, finish, lambda: base(t))
    return v(0, child, other)


@lru_cache(None)
def template(j, swap, d, e):
    return lam([Y, o], lambda y, z: replace(term(y, j, swap, d, e), {b: z}))


def switch(y):
    def select(side, k):
        return via(y, side, lam([P], lambda t: k(0)), lam([P], lambda t: k(1)))
    return select(0, lambda d: select(1, lambda e: term(y, 3, d ^ e, d, e)))


def classes():
    total = 0
    for d, e in PAIRS:
        rows = [(x, z) for x, z in cases()
                if first(x.lstrip('*')) == DIRS[d] and first(z.lstrip('*')) == DIRS[e]
                and any(s.lstrip('*') in GUARDS for s in (x, z))]
        assert len(rows) == 279
        tables = []
        inputs = {pair: request(*pair) for pair in rows}
        for swap, j in product(range(2), range(4)):
            answer = template(j, swap, d, e)
            validate(answer, set())
            assert order(answer.ty) == 5 and cost(answer) == (2, 2, 2, 3)[j]
            hits = set()
            for pair in rows:
                a, z = [kind(w) for w in pair]
                expected = accepts(j, z, a) if swap else accepts(j, a, z)
                check(answer(inputs[pair], b), 0, expected)
                if expected:
                    hits.add(pair)
                total += 1
            tables.append(hits)
        assert [len(s) for s in tables] == [261, 249, 231, 219]*2
        assert all(a-b for i, a in enumerate(tables) for b in tables[i+1:])
        assert all(b-a for i, a in enumerate(tables) for b in tables[i+1:])
        assert set(cell(d, e)) <= tables[4*(d ^ e)+3]
    print('four cells, eight incomparable sets per cell, typed checks', total)


@lru_cache(None)
def raw(pair):
    """Read the initial two fields from the literal term. Only for the
    36 unstarred rows of the minimum example. They never save an input.
    A tuple represents a new call. A projection is an integer.
    """
    u = request(*pair)
    _, root = normal(lam([o, G], lambda z, h: replace(u, {b: z, g: h})))

    def node(t, depth, pin=None):
        head, args = t
        if head == 0:
            assert not args
            return 'b'
        if head == 1:
            assert pin is None and len(args) == 1
            return 'g', node(args[0], depth+1, depth)
        if head == 2:
            assert len(args) == 2
            return tuple(f[0]-depth if f in ((depth, ()), (depth+1, ()))
                         else node(f, depth+2, pin) for f in args)
        assert head == pin and not args
        return 'p'

    assert root[0] == 2
    return node(root, 3)


def machine(size):
    """Return two transition functions. True means no further demand
    from this test. False rules out this branch. The other results give
    the next child (2 for a restart) and the new state.
    """
    @lru_cache(None)
    def single(state, slot):
        row, fields, inside = state
        value = fields[slot]
        if type(value) == int:
            return value, state
        if value[0] == 'g':
            if inside:
                return False
            value = value[1]
            inside = True
        if value == 'b':
            return False
        if value == 'p':
            assert inside
            return True
        r = slot-slot % 2
        assert isinstance(value, tuple)
        return 2, (row, fields[:r]+value+row[r+2:], inside)

    @lru_cache(None)
    def joint(state, slot):
        row, records, k = state
        d, e, first = row
        # A record is 0 if fresh, 1/2 if x/y was first, 3/4 after
        # its change. k is initially -1, then the first change i,
        # then the second change k. It is the index with a protected pin
        # on one of the rows being compared.
        q, side = divmod(slot, 2)
        a = records[q]
        if a == 0:
            if q <= k:
                return False
            r = records[:q]+(side+1,)+records[q+1:]
            return row[side], (row, r, k)
        f = (a-1) % 2
        if side == f:
            return row[side] ^ int(a > 2), state
        if q <= k:
            return False
        if a > 2:
            # First final mate. It must be from an X change above k.
            return k >= 0 and first == f and records[k] == 4-first
        if k < 0:
            if f != first or q >= size-2:
                return False
            k = q
        elif records[k] == 3+first:
            if f == first or q >= size-1:
                return False
            k = q
        elif f != first:
            return False
        r = records[:q]+(a+2,)+(0,)*(size-q-1)
        return 2, (row, r, k)
    return single, joint


def reject(root, size=4):
    slots = tuple(range(size*2))
    tree = {1: root}
    single, joint = machine(size)
    todo = []
    for d, e in PAIRS:
        todo.append((1, joint, ((d, e, d ^ e), (0,)*size, -1)))
    for d, e in PAIRS:
        for pair in cell(d, e)[3:]:
            row = raw(pair)*size
            todo.append((1, single, (row, row, False)))

    def walk(pos, rule, state):
        while pos in tree:
            value = rule(state, tree[pos])
            if type(value) == bool:
                return value
            d, state = value
            pos = 1 if d == 2 else 2*pos+d
        return pos, rule, state

    count = 0

    def search(waiting):
        nonlocal count
        count += 1
        demands = defaultdict(list)
        for args in waiting:
            z = walk(*args)
            if z is False:
                return
            if z is not True:
                demands[z[0]].append(z)
        if not demands:
            raise AssertionError(('unrefuted assignment', tree))

        best = None
        pending = []
        for pos, group in demands.items():
            pending.extend(group)
            urgent = any(r[1] is joint for r in group)
            if best and best[0] == 0 and not urgent:
                continue
            a, used = pos, set()
            while a > 1:
                a //= 2
                used.add(tree[a])
            choices = []
            for k in slots:
                if k in used:
                    continue
                tree[pos] = k
                if all(walk(*row) is not False for row in group):
                    choices.append(k)
                del tree[pos]
            if not choices:
                return
            # Prefer joint traces, then fewer choices, then more demands.
            key = (int(not urgent), len(choices), -len(group), pos, choices)
            if best is None or key < best:
                best = key
        _, _, _, pos, choices = best
        for k in choices:
            tree[pos] = k
            search(pending)
            del tree[pos]

    search(todo)
    return count


def check_short():
    # At two blocks we can also check a single cell by independent
    # normalization of trees with one distinct free name per hole.
    candidates = [request(*q) for q in cell(0, 0)]
    tree = {}
    count = 0

    def visit():
        nonlocal count
        count += 1
        for u in candidates:
            a = ask(2, tree, u)
            if a is False:
                return
            if a is not True:
                used = {tree[a[:j]] for j in range(len(a))}
                for key in PAIRS:
                    if key not in used:
                        tree[a] = key
                        visit()
                        del tree[a]
                return
        raise AssertionError(('two-block solution', tree))

    visit()
    assert count == 162
    print('single cell, two blocks, literal partial trees', count)


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    classes()
    answer = lam([Y, o], lambda y, z: replace(switch(y), {b: z}))
    inputs = [request(*pair) for d, e in PAIRS for pair in cell(d, e)]
    transfer(inputs, answer, 5, lam([Y, o], lambda y, z: z))
    check_short()
    result = [reject(k) for k in range(8)]
    assert result == [36155, 35187, 62733, 74641, 18100, 22135, 5157, 3863]
    print('four blocks, partial trees per root', result, 'total', sum(result))


if __name__ == '__main__':
    main()
