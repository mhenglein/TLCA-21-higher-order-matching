"""Evaluate the complete s=4 three-exit construction in packed_beta.cc.
This is the first size at which the two-mate change raises the old cost.
Run under Python 3.12 without -O. No ordering reversal data are used.
"""
import sys

import groupzero as cuts
import write_terms as binary


def emit_requests():
    s = 4
    names, roots, plan = cuts.allocate(s, False)
    tree = cuts.make(s, roots, plan)
    ans = cuts.typed(s, names, tree, roots)
    assert cuts.cost(ans) == 384
    y, inner = ans.args
    spare, body = inner.args
    binary.words(binary.var(y), binary.var(spare))
    binary.send(body, False)
    seen = set()
    for key, spec, *_ in cuts.cases(s, roots, plan):
        if spec in seen:
            continue
        seen.add(spec)
        request = cuts.encoder(3, [cuts.supply(t) for t in spec])
        cuts.validate(request, {cuts.b, cuts.g})
        assert cuts.order(request.ty) == 4
        label = f"{key[0]}-{len(seen)}".encode("ascii")
        binary.words(len(label), 1)
        sys.stdout.buffer.write(label)
        binary.send(request, True)
        binary.free.cache_clear()
    assert len(seen) == 3975
    binary.words(0)
    sys.stdout.buffer.flush()


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(7000)
    emit_requests()
