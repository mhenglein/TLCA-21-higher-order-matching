"""Cost of one group in the copy argument at J. No matching decision.

Use n k ends a d h a0 r, optionally --bits for the output limit.
A saturated result means that this estimate reached the limit.
No-argument run checks reader subsets, the original recurrence on one
family, geometric sums and saturation. Standard library, Python 3.9+.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod


def stretch(n, k, ends, a, d, z, cap):
    """R and the next starting z. Each lost reader fixes one factor."""
    limit = lambda x: min(x, cap)
    signatures, total = limit(d), 0
    for f in range(n, k-1, -1):
        length = limit((1+min(f, ends))*signatures)
        total = limit(total+length)
        z = limit(z+(a+5)*length)
        if f > k:
            signatures = limit(signatures*(z+1))
    return total, z


def powers(a, length, cap):
    """Return a^length and 1+...+a^(length-1), both capped."""
    assert cap >= 2 and length >= 0 and a >= 1
    if length == 0:
        return 1, 0
    if a == 1:
        return 1, min(length, cap)
    if (a.bit_length()-1)*(length-1) >= cap.bit_length():
        return cap, cap
    x = a**length
    return min(x, cap), min((x-1)//(a-1), cap)


def bound(n, k, ends, a, d, h, a0, r, cap):
    if not (1 <= k <= n and 0 <= ends <= n and h >= 0
            and min(a, d, a0, r) > 0 and cap >= 2):
        raise ValueError("need 1 <= k <= n, 0 <= ends <= n, h >= 0, a,d,a0,r >= 1, cap >= 2")
    clip = lambda x: min(cap, x)
    delta = a0+2
    z = clip(r+(k-1)*h*delta)
    steps = {}
    for i in range(k, 1, -1):
        steps[i], z = stretch(n, i, ends, a, d, z, cap)
    return assemble(k, a, h, a0, r, steps, cap)


def assemble(k, a, h, a0, r, steps, cap):
    """The upward part of the recurrence, for given branch lengths."""
    clip = lambda x: min(cap, x)
    power = lambda x, y: powers(x, y, cap)[0]
    delta = a0+2
    b = entrance = 1
    raised, rep = powers(a0, h, cap)
    trace = {}
    for i in range(2, k+1):
        u = b
        # Do not subtract 2 after capping 2^i.
        D = clip(power(2, i)*u)
        m = 2**i if i < cap.bit_length()+1 else cap+2
        C = clip(2+2*(m-2)*D)
        E = clip((m-1)*D)
        add = clip(4*C+2+a+(a+1)*E+power(a, i)*i*D)
        b = clip(add*powers(a, steps[i], cap)[1])
        entrance = clip(raised*b+rep*(1+power(delta, i)*i*entrance))
        trace[i] = (steps[i], b, entrance)
    return (1 if k == 1 else clip(power(2*r, k)*k*entrance)), trace


def subsets(s):
    value = s
    while True:
        yield value
        if not value:
            break
        value = (value-1) & s


def size(s):
    return bin(s).count("1")


def reader_paths():
    # Use identities of actual outside tracks instead of a product bound.
    # At each fixed (S,L) use the largest allowed number of b steps.
    # Shorter stays increase neither the step count nor the available regions.
    stats = Counter()
    for n in (2, 3, 4, 5):
        for k, ends, (a, d, z) in product(
                range(2, n+1), range(n+1), ((1, 1, 1), (2, 2, 3))):
            full = (1 << n)-1
            limit, outer = stretch(n, k, ends, a, d, z, 2**2048)
            assert outer < 2**2048

            @lru_cache(None)
            def walk(s, l, regions):
                stats["states"] += 1
                stay = d*prod(v+1 for j, v in enumerate(regions) if not (s >> j) & 1)
                updated = tuple(v+(a+5)*stay if (s >> j) & 1 else v
                                for j, v in enumerate(regions))
                more, last = 0, max(updated)
                for small in subsets(s):
                    if size(small) < k:
                        continue
                    for flags in subsets(l & small):
                        if (small, flags) == (s, l):
                            continue
                        stats["drops"] += 1
                        stats["jump over a size"] += size(s)-size(small) >= 2
                        steps, peak = walk(small, flags, updated)
                        more, last = max(more, steps), max(last, peak)
                return stay+more, last

            for s in subsets(full):
                if size(s) >= k:
                    for l in subsets(s):
                        if size(l) <= ends:
                            count, region = walk(s, l, (z,)*n)
                            assert count <= limit and region <= outer
                            stats["starts"] += 1
                            stats["tight"] += (count, region) == (limit, outer)
            walk.cache_clear()
    assert stats["jump over a size"] and stats["tight"]
    print("reader changes", dict(stats))


def short_recursions():
    """Original A,B,T formulas for some small cases, with no large loops."""
    def old_n_two(z, d):
        # k=n=2, a=1, hence U=1 at every subcall. There are three
        # reader pairs with f=2. For this calculation keep the old s,w.
        D = 4
        C = 2+2*(4-2)*D
        E = (4-1)*D
        def T(ell, z):
            b = d*(z+1)**2
            v = max([0]+[T(i, z+6*b) for i in range(ell)])
            N = 2*C+1+1+(v+E)+2*D
            # After the first step the maximum is the previous value.
            return v+b*(N+E+2*C+1-v)
        return max(T(i, z) for i in range(3))

    for a0, h, d, r in product((1, 2, 3), range(4), (1, 2), (1, 2)):
        def old(j, z):
            if not j:
                return old_n_two(z, d)
            w = z+a0+2
            return 1+a0*max(old_n_two(w, d), old(j-1, w))+(a0+2)**2*2
        prior = (2*r)**2*2*old(h, r)
        after, trace = bound(2, 2, 2, 1, d, h, a0, r, 2**512)
        assert trace[2][1] == 107*3*d
        assert after < prior
        if (a0, h, d, r) == (1, 1, 1, 1):
            print("two-reader example", prior, "to", after, "with", trace)
    assert stretch(3, 2, 0, 1, 1, 1, 1024) == (9, 55)
    assert bound(2, 2, 0, 1, 1, 1, 1, 1, 1024)[0] == 1008
    print("old and new two-reader counts: 48 comparisons")

    # Repeatedly apply the *unsummed* recurrence separately for each
    # allowed end count. At k=2 there is only the lower cost U=1.
    trials = 0
    for a, d, ends, h, a0 in product((1, 2, 3), (1, 2, 3), range(3),
                                     range(4), (1, 2)):
        for cap in (2, 7, 2000, 2**128):
            v = 0
            for level in range(ends+1):
                earlier = v
                v = 0
                for _ in range(d):
                    N = 2*18+1+a+a*(max(v, earlier)+12)+a**2*2*4
                    v = N+12+2*18+1
            w = v
            for _ in range(h):
                w = 1+a0*max(v, w)+(a0+2)**2*2
            got, trace = bound(2, 2, ends, a, d, h, a0, 1, cap)
            assert trace[2] == (min(cap, (ends+1)*d), min(cap, v), min(cap, w))
            assert got == min(cap, 8*w)
            trials += 1
    print("unsummed count trials", trials)


def capped():
    checks = 0
    for a, b, cap in product(range(1, 15), range(35), (2, 3, 4, 7, 8, 999)):
        assert powers(a, b, cap) == (min(cap, a**b), min(cap, sum(a**i for i in range(b))))
        checks += 1
    cases = unsaturated = 0
    for n in (1, 2, 3, 4):
        for k, ends, h, a0, r in product(range(1, n+1), (0, n), (0, 1, 4),
                                         (1, 2), (1, 3)):
            args = n, k, ends, 1, 1, h, a0, r
            big, log = bound(*args, cap=2**8192)
            assert big < 2**8192
            for cap in (2, 8, 51, 1024, 65536, 2**53):
                got, short = bound(*args, cap=cap)
                assert (got, short) == (min(big, cap),
                                         {i: tuple(min(x, cap) for x in t)
                                          for i, t in log.items()})
                cases += 1
                unsaturated += got < cap
    print("geometric sums", checks, "capped counts", cases, "below cap", unsaturated)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=int, nargs="*", metavar="N")
    parser.add_argument("--bits", type=int, default=256)
    opts = parser.parse_args()
    if not opts.inputs:
        if not __debug__:
            raise RuntimeError("run without -O")
        reader_paths()
        short_recursions()
        capped()
        return
    if len(opts.inputs) != 8 or not 1 <= opts.bits <= 4096:
        parser.error("use n k ends a d h a0 r and --bits between 1 and 4096")
    cap = 2**opts.bits
    try:
        value, rows = bound(*opts.inputs, cap=cap)
    except ValueError as exc:
        parser.error(str(exc))
    def shown(x):
        return str(x) if x < cap else ">=2^"+str(opts.bits)
    for i, row in rows.items():
        print("dimension", i, "steps, central, entrance", *map(shown, row))
    print("proposed label bound for the group", shown(value))


if __name__ == "__main__":
    main()
