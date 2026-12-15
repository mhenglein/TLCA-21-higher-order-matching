"""Small proof-producing implementation of powers.md. Python 3.9+.

Call solve(F, G, n) on tuples of typed terms over a,c from check.py.
A normalizer limit, recursion limit or resource cap raises, never returns NO.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from _literal import columns, domains
from replay import S, Term, lam, normal, o, order


a, b, c = Term(o, 'a'), Term(o, 'b'), Term(S, 'c')
# Entries = (branch, mark). Nonnegative branches are zero-based.
miss, hit = (-2, 0), (-1, 0)


def close_spare(t):
    # Keep the original variable objects, including all binders.
    if t.head == 'b':
        return a
    if t.head in ('app', 'lam'):
        return Term(t.ty, t.head, *(close_spare(x) for x in t.args))
    assert t.head in ('var', 'a', 'c')
    return t


def power(i, x):
    for _ in range(i):
        x = c(x)
    return x


def row(t, w, leaf, xs):
    # Sorted letter multiset w: 0 literal, positive numbers private.
    # Erase absent marks and rename within the row, keeping multiplicities.
    ren = {h: j+1 for j, h in enumerate(sorted(set(w) - {0}))}
    ren[0] = 0
    return (t, tuple(ren[h] for h in sorted(w)), leaf,
            tuple(miss if h not in ren or (j == -1 and leaf != 'z')
                  else (j, ren[h]) for j, h in xs))


def separate(w):
    """Split into two multisets, once per split."""
    counts = Counter(w)
    for nums in product(*(range(q+1) for q in counts.values())):
        p = Counter(dict(zip(counts, nums)))
        yield tuple(p.elements()), tuple((counts-p).elements())


def menus(cols, tree, parent):
    t, pw, base, old = parent

    def walk(expr, depth, w, leaf):
        head, args = expr
        if head == 'c':
            if w and w[0] == 0:
                yield from walk(args[0], depth, w[1:], leaf)
            return
        if head == 'a' or head >= len(cols):
            if not w and head == leaf:
                yield ()
            return
        rs = cols[head]
        assert len(rs) == len(args)

        def slots(i, free, use, pref, xs, tasks):
            # free letters not yet assigned, use = whether a slot gives the leaf,
            # pref = symbolic wrappers already chosen for the emitted test.
            if i == len(rs):
                if not use and leaf not in ('a', 'z'):
                    return
                # A new v becomes z. Don't transfer its hit to a former z.
                keep = tuple(miss if use and x == hit else x for x in old)
                want = row(t, free + pref, 'z' if use else leaf, keep + xs)
                more = [walk(args[j], depth+rs[j], ww, ll) for j, ww, ll in tasks]
                for parts in product(*more):
                    yield ((head, want),) + sum(parts, ())
                return

            yield from slots(i+1, free, use, pref, xs+(miss,), tasks)
            if not use:
                for suffix, rest in separate(free):
                    yield from slots(i+1, rest, True, pref, xs+(hit,),
                                     tasks+((i, suffix, leaf),))
            for j in range(rs[i]):
                yield from slots(i+1, free, use, pref, xs+((j, 0),),
                                 tasks+((i, (), depth+j),))
                h = 1+max((0,)+pw)+i
                for part, _ in separate(free):
                    if not part:
                        continue
                    counts, exp = Counter(free), Counter(part)
                    for q in range(1, 1+min(counts[k]//v for k, v in exp.items())):
                        counts -= exp
                        yield from slots(i+1, tuple(counts.elements()), use,
                                         pref+(h,)*q, xs+((j, h),),
                                         tasks+((i, part, depth+j),))

        yield from slots(0, w, False, (), (), ())

    yield from walk(tree, len(cols), pw, base)


def reduce_columns(ar, rs):
    rows = sorted(set(rs))
    cs = list(zip(ar, zip(*(xs for _, _, _, xs in rows))))
    ids = tuple(cs.index(x) for x in dict.fromkeys(cs))
    reduced = tuple((t, w, leaf, tuple(xs[j] for j in ids)) for t, w, leaf, xs in rows)
    return (tuple(ar[j] for j in ids), tuple(sorted(reduced))), ids


# An operation is (kind, index/number, arity, endpoints, code).
# code(env, old, children) always prints a ground term. The child bodies
# for a higher-order call are abstracted before being supplied to code.
def local(ar, i):
    return 'local', i, ar[i], (), lambda env, xs, args: xs[i](*args)


leaf_a = 'a', 0, 0, (), lambda env, xs, args: a
letter_c = 'c', 0, 1, (), lambda env, xs, args: c(*args)
spare = lambda env, xs: b


def step(op, rs, costs):
    # A scalar probe m acts by (0, m). The two-sided search passes pairs.
    return independent_step(op, rs, ({0}, costs))


def independent_step(op, rs, costs):
    kind, i, r, end, _ = op
    charge = i if isinstance(i, tuple) else (0, i)
    sub = [[] for _ in range(r)]
    for t, w, leaf, xs in rs:
        if kind == 'local':
            j, h = xs[i]
            if (j, h) == miss:
                return None
            if h:
                if h not in w:
                    return None
                k = w.index(h)
                w = w[:k] + w[k+1:]
        elif kind == 'a':
            j = -3
        else:
            k = 1 if kind == 'c' else charge[t]
            if w.count(0) < k:
                return None
            w = w[k:]
            j = 0 if kind == 'c' else end[t]
        if j < 0:
            if leaf != ('a' if j == -3 else 'z') or any(w) or len(w) not in costs[t]:
                return None
        else:
            sub[j].append(row(t, w, leaf, xs))
    return tuple(tuple(sorted(set(g))) for g in sub)


def first(ar, rows, probes, costs):
    """Top-down form of the vector test. Return a printer or None."""
    ops = [leaf_a, letter_c] + [local(ar, i) for i in range(len(ar))] + list(probes)

    @lru_cache(maxsize=2048)
    def go(rs):
        if not rs:
            return spare
        for op in ops:
            parts = step(op, rs, costs)
            if parts is None or rs in parts:
                continue
            kids = []
            for group in parts:
                child = go(group)
                if child is None:
                    break
                kids.append(child)
            else:
                return lambda env, xs: op[4](env, xs, [k(env, xs) for k in kids])
        return None

    return go(rows)


def question(m, end):
    size = max((0,) + tuple(j+1 for j in end))
    rs = tuple(row(t, (0,)*(m*t), 'a' if j < 0 else 'z',
                   tuple(hit if j == k else miss for k in range(size)))
               for t, j in enumerate(end))
    return (0,)*size, rs


kinds = ((0, 0), (0, 1), (-3, 0), (0, -3), (-3, -3))


def subgoals(params, ar, rs):
    # A single color uses the complete first-order test.
    if len(rs) != 2 or rs[0][0] == rs[1][0]:
        return
    for i in range(len(ar)):
        op = local(ar, i)
        groups = step(op, rs, {0})
        if groups is not None and rs not in groups:
            yield op[4], [((), g) for g in groups]
    # On two colors there is no ordinary c head because F wants length zero.
    yield from global_moves(params, rs)


def global_moves(params, rs):
    for j, (cols, ts, trees) in enumerate(params):
        opts = [set(menus(cols, trees[r[0]], r)) for r in rs]
        for batch in product(*opts):
            groups = [[] for _ in cols]
            for i, child in sum(batch, ()):
                groups[i].append(child)
            yield (lambda env, xs, args, j=j: env[j](*args)), list(zip(ts, groups))


def certify(fs, gs, n, stats=None, cap=12000):
    """Return the complete one-sided probe table with exact printers."""
    if not __debug__:
        raise RuntimeError('run without -O')
    assert isinstance(n, int) and n >= 0
    fs, gs = tuple(fs), tuple(gs)
    ts = tuple(t.ty for t in fs)
    assert ts == tuple(t.ty for t in gs)
    params = []
    for ty, f, g in zip(ts, fs, gs):
        assert order(ty) <= 4
        cs = columns(ty)
        params.append((cs, tuple(domains(d) for d in domains(ty)),
                       (normal(f)[1], normal(g)[1])))

    targets = {(m, kind): question(m, kind) for m in range(n+1) for kind in kinds}
    start = targets[n, kinds[-1]]
    todo = list(targets.values())
    rules = {}
    count = 0
    while todo:
        node = todo.pop()
        if node in rules:
            continue
        ar, rs = node
        need = rules[node] = []
        for code, kids in subgoals(params, ar, rs):
            sub = []
            for bind, group in kids:
                block = tuple(len(domains(x)) for x in bind)
                nxt, ids = reduce_columns(ar + block, group)
                sub.append((bind, nxt, ids))
                if nxt not in rules:
                    todo.append(nxt)
            need.append((code, sub))
            count += 1
            if count > cap or len(rules) > cap:
                raise RuntimeError('small search budget exceeded')

    def build(code, kids):
        def body(env, xs):
            def make(bind, proof, ids):
                return lam(bind, lambda *more: proof(env, tuple((xs+more)[i] for i in ids)))
            return code(env, xs, [make(*kid) for kid in kids])
        return body

    def exact(printer, prefix):
        return lambda env, xs, args: prefix(env, printer(env, tuple(args)))

    def compose(p, q):
        return lambda env, x: p(env, q(env, x))

    yes, known = {}, {}
    costs = {0: lambda env, x: x}
    by_tree = set()
    rounds = 0
    while True:
        rounds += 1
        old = len(yes), len(known), len(costs)
        for node, moves in rules.items():
            if node in yes:
                continue
            ar, rs = node
            ans = first(ar, rs, known.values(), costs)
            if ans is not None:
                yes[node] = ans
                by_tree.add(node)
                continue
            for code, sub in moves:
                if all(child in yes for _, child, _ in sub):
                    yes[node] = build(code, [(bind, yes[child], ids) for bind, child, ids in sub])
                    break
        for key, node in targets.items():
            if node not in yes or key in known:
                continue
            m, end = key
            # Read back on fresh inputs to find the actual deficit.
            proof = yes[node]
            args = tuple(Term(o, f's{i}') for i in range(len(node[0])))
            x, y = tuple(a if j < 0 else args[j] for j in end)
            assert normal(proof(fs, args)) == normal(x)
            actual = normal(proof(gs, args))
            d = next(d for d in costs if d <= m and actual == normal(power(m-d, y)))
            op = exact(proof, costs[d])
            assert normal(op(gs, (), args)) == normal(power(m, y))
            known[key] = ('probe', m, len(args), end, op)
            if end == kinds[0] and m not in costs:
                costs[m] = lambda env, z, op=op: op(env, (), (z,))
        # Certify every sum before any further relaxed clauses use this D.
        for i in range(1, n+1):
            if i in costs:
                continue
            for j in range(1, i):
                if j in costs and i-j in costs:
                    costs[i] = compose(costs[j], costs[i-j])
                    break
        if old == (len(yes), len(known), len(costs)):
            break

    if stats is not None:
        stats.update(states=len(rules), moves=count, rounds=rounds, wins=len(yes),
                     max_rows=max(len(rs) for ar, rs in rules), increments=sorted(costs),
                     large_trees=sum(len(rs) > 2 for ar, rs in by_tree))
    assert (start in yes) == ((n, kinds[-1]) in known)
    return known


def solve(fs, gs, n, stats=None, cap=12000):
    """Return a checked witness as a typed term, or None."""
    fs, gs = tuple(fs), tuple(gs)
    ts = tuple(t.ty for t in fs)
    known = certify(fs, gs, n, stats, cap)
    op = known.get((n, kinds[-1]))
    if op is None:
        return None
    answer = close_spare(lam(ts, lambda *env: op[4](env, (), ())))
    assert normal(answer(*fs)) == normal(a)
    assert normal(answer(*gs)) == normal(power(n, a))
    return answer
