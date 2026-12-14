"""Finite controls for Sections 9–13 of paper/audit.tex. Python 3, no packages.

Check reduced lookup trees and the two numerical comparisons.
The script does not construct the large equations or prove the lower bound.
"""
from itertools import product


def require(test):
    if not test:
        raise AssertionError("table check failed")


def strings(n):
    return list(product((0, 1), repeat=n))


def query(op, left, right):
    # 0,1 are projections. 2,3 return constants even on equal inputs.
    return (left, right, 0, 1)[op]


def tree(ops, leaves):
    """Evaluate a complete binary tree. The root uses ops[0]."""
    require(len(leaves) == 1 << len(ops))
    for op in reversed(ops):
        leaves = [query(op, leaves[j], leaves[j+1])
                  for j in range(0, len(leaves), 2)]
    return leaves[0]


def table(ops, bits, left, right):
    return tree(ops, [query(bit, left, right) for bit in bits])


def small_tables():
    # At m=1 test all four q tables, all sixteen z tables, and three g tables.
    inputs = strings(1)
    fs = strings(len(inputs))
    subsets = strings(len(fs))
    for left, right in strings(2):
        for f in fs:
            for j, arg in enumerate(inputs):
                require(table(arg, f, left, right) == (left, right)[f[j]])
        for s in subsets:
            for j, f in enumerate(fs):
                ops = [table(arg, f, 0, 1) for arg in inputs]
                require(table(ops, s, left, right) == (left, right)[s[j]])
        for h in ((0,)*16, (1,)*16, (0, 1, 1, 0)*4):
            for j, s in enumerate(subsets):
                ops = [table(f, s, 0, 1) for f in fs]
                require(table(ops, h, left, right) == (left, right)[h[j]])
    print("m=1 lookup checks passed for all continuation pairs")


def response_check():
    # Reduce to four S indices for exhaustive testing of the outer tree.
    n = 4
    choices = strings(n)
    base = [0]*len(choices)
    differences = 0
    total = 0
    for j, h in enumerate(choices):
        edited = base.copy()
        edited[j] = 1
        for response in product(range(4), repeat=n):
            changed = tree(response, base) != tree(response, edited)
            require(changed == (response == h))
            differences += changed
            total += 1
    require((differences, total) == (16, 4096))
    print("four indices:", differences, "differences in", total, "comparisons")


def bounds():
    # A type is its tuple of argument types, ending at the sole atom.
    def order(t):
        return 1 + max((order(a) for a in t), default=0)

    def arity(t):
        return max([len(t)] + [arity(a) for a in t])

    m = 5
    atom = ()
    bit = (atom, atom)
    q = (bit,)*m + bit
    z = (q,) + bit
    g = (z,) + bit
    y = (g,)
    x = (y,)
    v = ((x,),)
    require([order(t) for t in (bit, q, z, g, y, x, v)] == [2, 3, 4, 5, 6, 7, 9])
    require(arity(x) == arity(v) == 7)
    # K is a small integer to store. Never materialize N = 2**K.
    k = 1 << (1 << m)
    d = k // 16
    require((m+2)*(d+1) <= k*k)
    require((k*k+16).bit_length() <= k)
    require(2*(d+1) + (k+1).bit_length() < k)
    factor = 1
    for _ in range(2):
        factor = (arity(x)+1)**factor
    require(factor == 2**24 and 3*factor < d == 2**28)
    print("order", order(x), "arity", arity(x), "g(3)", factor, "excluded through", d)

    # Two more lookup levels and unary-wrapped leaves. Use exponent
    # comparisons throughout. Here log2(N) = k and log2(g(4)) = 3*g(3).
    z2 = (g,) + bit
    g2 = (z2,) + bit
    x2 = ((g2,),)
    require(order(x2) == 9 and arity(x2) == 7)
    plays, right_size = 2, 2
    printed = plays**2 * right_size
    summed = plays * (right_size + plays)
    require(printed == summed == 8)
    # For g>=8, log2(g) + 4 + 3(g+1) <= g + 4 + 3(g+1) < 5g.
    log_g4 = 3*factor
    require(log_g4 >= 3 and log_g4 + 3 <= k)
    # Hence N >= 8g and 5g < N-4.
    print("order", order(x2), "arity", arity(x2), "log2(g(4))", log_g4, "log2(N)", k)


if __name__ == "__main__":
    small_tables()
    response_check()
    bounds()
