"""Exact bounded search on prepared lists at J (order-five-j.tex, §§3, 23).
Python 3.9+, standard library and ../check.py. For small inputs only.

Supply a tuple of parameter types and rows (level, tuple of Term values).
The names b, g and (only inside) p below are the observation context.
run() reports the minimum budget <= the cap, or EMPTY_AT_CAP, or UNKNOWN.
A work allowance is separate from the mathematical bound. It limits selected
operations, not elapsed time or memory. Use small trusted inputs.
"""
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import G, I, K, P, S, Term, arrow, fst, lam, normal, o, order, snd

b, g, p = Term(o, 'var'), Term(G, 'var'), Term(o, 'var')
D, H = 0, 1                    # Miss, hit, projections 2, 3, ...
BEFORE, INSIDE = 0, 1
LOCAL = -1                     # Otherwise a global index


def domains(ty):
    args = []
    while isinstance(ty, tuple):
        dom, ty = ty
        args.append(dom)
    if ty != o:
        raise ValueError("one atom o required")
    return tuple(args)


def validate(t, context):
    if t.head == 'var' and t in context and not t.args:
        return
    if t.head == 'lam':
        v, body = t.args
        if v.head == 'var' and v not in context and t.ty == (v.ty, body.ty):
            domains(v.ty)
            validate(body, context | {v})
            return
    if t.head == 'app':
        f, u = t.args
        if f.ty == (u.ty, t.ty):
            validate(f, context)
            validate(u, context)
            return
    raise ValueError("check variable scope, distinct binders and types")


def apply(f, xs):
    for x in xs:
        f = f(x)
    return f


def curry(n, fn, xs=()):
    if not n:
        return fn(xs)
    return lambda v: curry(n-1, fn, xs+(v,))


def observer(f):
    return int(f(2) == 2)


def positions(arities):
    return product(*(range(s+2) for s in arities))


def sufficient(failures, quiet, tick, forbidden=(0,)):
    """Minimal hitting sets of the failed tests on negative tuples."""
    answers = [0]
    for veto in sorted(set(failures), key=lambda v: (bin(v).count("1"), v)):
        expanded = set()
        for a in answers:
            tick()
            if a & veto:
                expanded.add(a)
                continue
            rest = veto if not a & quiet else veto & ~quiet
            while rest:
                tick()
                expanded.add(a | (rest & -rest))
                rest &= rest-1
        answers = []
        for a in sorted(expanded):
            tick(len(answers) + 1)
            if any(not a & v for v in forbidden) and not any(x & a == x for x in answers):
                answers.append(a)
        if not answers:
            break
    return answers


def easier(a, b):
    """Inject a's demands into b's. Only raise misses to projections."""
    if len(a) > len(b):
        return False
    def possible(p, q):
        return p[0] == q[0] and all(x == y or y == D and x >= 2
                                    for x,y in zip(p[1], q[1]))
    # Bipartite matching. One older row cannot pay two newer ones.
    owner = {}
    def extend(i, seen):
        for j, q in enumerate(b):
            if j in seen or not possible(a[i], q):
                continue
            seen.add(j)
            if j not in owner or extend(owner[j], seen):
                owner[j] = i
                return True
        return False
    return all(extend(i, set()) for i in range(len(a)))


class Value(NamedTuple):
    active: tuple
    erased: tuple
    shifted: tuple


class State(NamedTuple):
    arities: tuple
    rows: tuple               # (original request, source or LOCAL, local values)

    def count(self):
        return sum(src == LOCAL for _, src, _ in self.rows)


def compress(arities, rows):
    """Retain separate row occurrences. Rename the used directions of each
    local in order of first use, storing the inverse for reconstruction."""
    rows = sorted(rows, key=lambda row: row[:2])
    profiles = {}
    for j, s in enumerate(arities):
        column = tuple(xs[j] for _, _, xs in rows)
        arms = tuple(dict.fromkeys(x-2 for x in column if x >= 2))
        if H not in column and len(arms) < 2:
            continue
        assert all(x < s for x in arms)
        profile = tuple(x if x < 2 else 2+arms.index(x-2) for x in column)
        profiles.setdefault(profile, (j, arms))
    keys = sorted(profiles)
    keep = tuple(profiles[col] for col in keys)
    reduced = tuple((i, src, tuple(col[r] for col in keys))
                    for r, (i, src, _) in enumerate(rows))
    return State(tuple(len(arms) for _, arms in keep), reduced), keep


@lru_cache(None)
def inhabit(ty):
    """If every domain is inhabited, interpret o as empty. Otherwise apply
    an uninhabited parameter to closed inhabitants of its own domains."""
    types = domains(ty)
    for i, a in enumerate(types):
        if inhabit(a) is None:
            args = tuple(map(inhabit, domains(a)))
            assert all(args)
            return lam(types, lambda *gs: gs[i](*args))
    return None


class Limit(Exception):
    pass


class Result(NamedTuple):
    status: str
    minimum: object
    witness: object
    states: int
    moves: int


class Search:
    def __init__(self, fuel):
        self.fuel = fuel
        self.moves = self.states = 0
        self.callbacks = {}
        self.probes = {}
        self.menu_cache = {}
        self.barriers = {}

    def tick(self, n=1):
        self.fuel -= n
        if self.fuel < 0:
            raise Limit

    def value(self, t, env):
        self.tick()
        if t.head == 'var':
            return env[t]
        a, u = t.args
        if t.head == 'app':
            return self.value(a, env)(self.value(u, env))
        return lambda x: self.value(u, {**env, a: x})

    def callback(self, ty, level):
        """All denotable argument values at a type of order <= 3.
        Each key is a pair of sets of hits on the slot tuples. Values are
        curried representatives in the three-element model."""
        key = ty, level
        if key in self.callbacks:
            return self.callbacks[key]
        slots = tuple(len(domains(t)) for t in domains(ty))
        self.tick(prod(s+2 for s in slots))
        pts = tuple(positions(slots))
        all_pts = frozenset(pts)
        empty = frozenset()
        n = len(slots)
        pool = {(empty, empty): curry(n, lambda _: 0)}
        if level == INSIDE:
            pool[all_pts, all_pts] = curry(n, lambda _: 2)
        else:
            # At a g head only its own new binder can give the hit.
            for (pin, _), f in self.callback(ty, INSIDE).items():
                self.tick(len(pts))
                mask = frozenset(xs for xs in pts
                                 if tuple(D if x == H else x for x in xs) in pin)
                pool.setdefault((mask, empty), curry(n, lambda xs, f=f: int(apply(f, xs) == 2)))
        # A repeated read can only be reached on the previously chosen
        # projection. This projection also survives below g. Generate each
        # arm with that slot removed, retaining all choices for other slots.
        ds = domains(ty)
        for j, s in enumerate(slots):
            rest = self.callback(arrow(*ds[:j], *ds[j+1:], o), level)
            for children in product(rest.items(), repeat=s):
                self.tick(1 + len(pts))
                def mask(w):
                    return frozenset(xs for xs in pts if xs[j] == H or xs[j] >= 2 and
                                     xs[:j]+xs[j+1:] in children[xs[j]-2][0][w])
                table = mask(0), mask(1)
                if table not in pool:
                    fs = tuple(f for _, f in children)
                    pool[table] = curry(n, lambda xs, j=j, fs=fs: apply(
                        xs[j], (apply(f, xs[:j]+xs[j+1:]) for f in fs)))
        self.callbacks[key] = pool
        return pool

    def tests(self, ty, level):
        """For each denotable argument tuple, the bit set of failed probes."""
        key = ty, level
        if key in self.probes:
            return self.probes[key]
        cbs = domains(ty)
        points, quiet = [], 0
        for i, cb in enumerate(cbs):
            arities = tuple(len(domains(t)) for t in domains(cb))
            self.tick(prod(s+2 for s in arities))
            for xs in positions(arities):
                if H not in xs:
                    quiet |= 1 << len(points)
                if xs.count(H) <= 1:
                    points.append((i, xs))
        functions, vetoes, erased = [], [], []
        for values in product(*(self.callback(cb, level).items() for cb in cbs)):
            self.tick(1 + len(points))
            functions.append(tuple(f for _, f in values))
            vetoes.append(sum(1 << j for j, (i, xs) in enumerate(points)
                              if xs not in values[i][0][int(H in xs)]))
            # At a new pin the child must work even with the old source erased.
            # Inside use erasure on the quotient. Before, shift forgets that source.
            erased.append(vetoes[-1] | sum(1 << j for j, (i, xs) in enumerate(points)
                          if level and H in xs and
                          tuple(D if x == H else x for x in xs) in values[i][0][1]))
        result = tuple(points), quiet, functions, vetoes, erased
        self.probes[key] = result
        return result

    def observe(self, ty, t, level, active):
        fn = self.value(t, {b: 0, g: observer if active and not level else lambda _: 0,
                            p: 2 if active and level else 0})
        if order(ty) <= 2:
            n = len(domains(ty))
            hit = level+1
            if apply(fn, (0,)*n) == hit:
                return H
            for j in range(n):
                if apply(fn, tuple(hit if i == j else 0 for i in range(n))) == hit:
                    return j+2
            return D
        _, _, fs, _, _ = self.tests(ty, level)
        return sum(1 << j for j, args in enumerate(fs) if apply(fn, args) == level+1)

    def input(self, level, ts):
        if level not in (BEFORE, INSIDE) or tuple(t.ty for t in ts) != self.types:
            raise ValueError("check levels, tuple length and parameter types")
        for t in ts:
            validate(t, {b, g} if not level else {b, g, p})
        def read(w, active):
            return tuple(self.observe(t.ty, t, w, active) for t in ts)
        return level, Value(read(level, True), read(level, False), read(INSIDE, False))

    def menus(self, ty, level, value, dark):
        key = ty, level, value, dark
        if key not in self.menu_cache:
            points, quiet, _, vetoes, erased = self.tests(ty, level)
            failures = [v for j, v in enumerate(vetoes) if not value & (1 << j)]
            if dark:
                failures.append(quiet)
            feasible = tuple(sorted({v for j, v in enumerate(erased) if value & (1 << j)}))
            masks = sufficient(failures, quiet, self.tick, feasible) if feasible else ()
            menus = [tuple(pt for i, pt in enumerate(points) if a & (1 << i)) for a in masks]
            self.tick(len(menus)**2)
            self.menu_cache[key] = tuple(a for a in menus if not any(
                a != b and easier(b, a) for b in menus))
        return self.menu_cache[key]

    def choices(self, head, row):
        i, src, xs = row
        if head >= len(self.types):
            val = xs[head-len(self.types)]
        else:
            level, data = self.requests[i]
            if src == LOCAL:
                level, vals = INSIDE, data.shifted
            else:
                vals = data.active if head == src else data.erased
            val = vals[head]
            ty = self.types[head]
            if order(ty) >= 3:
                return self.menus(ty, level, val, head != src)
        if val == D:
            return ()
        return ((),) if val == H else (((val-2, ()),),)

    def below(self, j, x, y):
        # Dark inside values are projections or bottom at order <= 2.
        return not x or x == y or (order(self.types[j]) >= 3 and x & y == x)

    def aligned(self, t, u):
        v = self.requests[t][1].shifted
        w = self.requests[u][1].shifted
        return all(self.below(j, x, y) or self.below(j, y, x)
                   for j, (x, y) in enumerate(zip(v, w)))

    def blocked(self, t, src, u):
        v = self.requests[t][1].shifted
        w = self.requests[u][1].shifted
        return self.below(src, w[src], v[src]) and self.aligned(t, u)

    def collision(self, st):
        # Equal dark inputs, different sources. If all local pairs preserve
        # disjointness, two hits would contradict Section 32.1.
        for r, (i, src, xs) in enumerate(st.rows):
            for j, other, ys in st.rows[:r]:
                if src == other != LOCAL:
                    continue
                if self.requests[i][1].shifted != self.requests[j][1].shifted:
                    continue
                if all(x == D or y == D or x == y >= 2 for x, y in zip(xs, ys)):
                    return True
        returns = [(i, xs) for i, src, xs in st.rows if src == LOCAL]
        if returns and all(self.aligned(i,j) for i,_ in returns for j,_ in returns):
            # A common root must serve all returns and every active reading
            # without an edge to one of them. Test a split, then each
            # projected sublist. Any answer restricts to every such sublist.
            active = [(xs, {u for u,_ in returns if self.blocked(t, src, u)})
                      for t, src, xs in st.rows if src != LOCAL]
            def possible(rs, ts):
                if not rs:
                    return True
                ts = [(xs, duties) for xs, duties in ts if any(u in duties for u,_ in rs)]
                required = [xs for _,xs in rs] + [xs for xs,_ in ts]
                for j, col in enumerate(zip(*required)):
                    if D in col or (H not in col and len(set(col)) == 1):
                        continue
                    return all(possible([(u,xs) for u,xs in rs if xs[j] == d],
                                        [(xs,ds) for xs,ds in ts if xs[j] == d])
                               for d in sorted(set(col) - {H}))
                return False
            if not possible(returns, active):
                return True
        return False

    def barrier(self, head, labels):
        """A dark head with one child. Any step surviving bypass must
        introduce a miss in each new column, and at least one new pin."""
        key = head, labels
        if key in self.barriers:
            return self.barriers[key]
        ty = self.types[head]
        if order(ty) < 3 or len(domains(ty)) != 1 or any(s == head for _,s in labels):
            return False
        rows = {(i, s) for i, src in labels for s in (src, LOCAL)}
        menus = {m for i,s in rows for m in self.choices(head, (i,s,()))}
        pairs = [(next(v for _,v in m if H not in v), m) for m in menus]
        self.tick(len(pairs)**2)
        for a, ma in pairs:
            for b, mb in pairs:
                if any(x >= 2 and y >= 2 and x != y for x,y in zip(a,b)):
                    if any(D not in col for col in zip(*(v for _,v in ma+mb))):
                        self.barriers[key] = False
                        return False
        self.barriers[key] = True
        return True

    def before_exit(self, st):
        if self.node_only or any(all(xs[j] for _,_,xs in st.rows)
                                 for j in range(len(st.arities))):
            return self.cap
        labels = tuple(sorted({(i,s) for i,s,_ in st.rows}))
        limit = -1
        for head in range(len(self.types)):
            if self.barrier(head, labels):
                continue
            # All current rows must still be present at the first other
            # head. Each additional pin must then take a continuation.
            below = 0
            for row in st.rows:
                options = self.choices(head, row)
                if not options:
                    break
                below += min(sum(row[1] == LOCAL or H in v for _,v in m) for m in options)
            else:
                limit = max(limit, self.cap - below)
        return limit

    def steps(self, st):
        if self.collision(st):
            return
        room = self.before_exit(st)
        if room < 0:
            return
        heads = range(len(self.types) + len(st.arities))
        for j, s in enumerate(st.arities):
            if s <= 1 and all(xs[j] for _, _, xs in st.rows):
                # A local head discharges hits and sends all survivors to one
                # child. There it suffices to restrict the old proof.
                heads = (len(self.types)+j,)
                break
        labels = tuple(sorted({(i,s) for i,s,_ in st.rows}))
        for head in heads:
            held = room < self.cap and head < len(self.types) and self.barrier(head, labels)
            if held and not room:
                continue
            choices = [self.choices(head, row) for row in st.rows]
            if not all(choices):
                continue
            if head < len(self.types):
                blocks = tuple(tuple(len(domains(t)) for t in domains(cb))
                               for cb in domains(self.types[head]))
            else:
                blocks = ((),)*st.arities[head-len(self.types)]
            cap = min(self.cap, st.count()+room) if held else self.cap
            for rows in self.combine_rows(st, blocks, choices, cap):
                kids = tuple(compress(st.arities + ds, rs) for ds, rs in zip(blocks, rows))
                if any(sub == st or self.collision(sub) for sub, _ in kids):
                    continue
                self.moves += 1
                yield head, kids

    def available(self, row):
        """An overestimate of heads on which this child row can make a move."""
        i, src, xs = row
        _, data = self.requests[i]
        vs = data.shifted if src == LOCAL else tuple(
            v if src == j else data.erased[j] for j, v in enumerate(data.active))
        return sum(1 << j for j, x in enumerate(vs + xs) if x)

    def bypass(self, parts, tags):
        """If all old rows continue at one child, look for an implementation
        of every new quiet column using a projection or one older column."""
        if any(t is None for t in tags) or len({t[0] for t in tags}) != 1:
            return False
        for new in zip(*(t[1] for t in tags)):
            idx = [i for i, x in enumerate(new) if x != D]
            if len({new[i] for i in idx}) <= 1:
                continue
            for old in zip(*(row[2] for row, _ in parts)):
                if any(old[i] < 2 for i in idx):
                    continue
                pairs = {(old[i], new[i]) for i in idx}
                if len(pairs) == len({a for a, _ in pairs}) == len({b for _, b in pairs}):
                    break
            else:
                return False
        return True

    def combine_rows(self, st, blocks, choices, cap):
        # Fail early when a joint child would have no possible head.
        parts = sorted(zip(st.rows, choices), key=lambda part: len(part[1]))
        children = [[] for _ in blocks]
        tags = [None] * len(parts)
        def select(r, possible, counts):
            if r == len(parts):
                if not self.bypass(parts, tags):
                    yield children
                return
            (i, src, xs), menus = parts[r]
            old = tuple(D if x == H else x for x in xs)
            for menu in menus:
                self.tick(1 + len(menu))
                masks, lower = possible[:], counts[:]
                added = []
                tags[r] = None
                for j, ys in menu:
                    if H in ys:
                        item = (i, LOCAL, old + ys)
                    else:
                        item = (i, src, xs + ys)
                        tags[r] = (j, ys)
                    masks[j] &= self.available(item)
                    if not masks[j]:
                        break
                    lower[j] += int(item[1] == LOCAL)
                    children[j].append(item)
                    added.append(j)
                else:
                    if self.combine(lower) <= cap:
                        yield from select(r+1, masks, lower)
                for j in added:
                    children[j].pop()

        yield from select(0, [-1]*len(blocks), [0]*len(blocks))

    def combine(self, costs):
        return max(costs, default=0) if self.node_only else sum(costs)

    def close(self, graph, roots, optimistic):
        """Least cost in the known graph. Unexpanded nonempty states can
        either end immediately (lower bound) or have no proof (upper bound)."""
        best = {}
        unknown = dict.fromkeys(roots)
        for moves in graph.values():
            for _, kids in moves:
                for sub, _ in kids:
                    unknown[sub] = None
        for st in unknown:
            if st in graph:
                continue
            if not st.rows:
                best[st] = 0, 0, () if optimistic else None
            elif optimistic:
                best[st] = st.count(), 0, (st,)
        while True:
            changed = False
            for st, moves in graph.items():
                self.tick(1 + len(moves))
                for head, kids in moves:
                    if not all(sub in best for sub, _ in kids):
                        continue
                    cost = max(st.count(), self.combine(best[sub][0] for sub, _ in kids))
                    depth = 1 + max((best[sub][1] for sub, _ in kids), default=0)
                    if cost > self.cap or (st in best and best[st][:2] <= (cost, depth)):
                        continue
                    if optimistic:
                        evidence = tuple(dict.fromkeys(
                            v for sub, _ in kids for v in best[sub][2]))
                    else:
                        evidence = head, tuple((best[sub][2], keep) for sub, keep in kids)
                    best[st] = cost, depth, evidence
                    changed = True
            if not changed:
                break
        answers = (best[st] for st in roots if st in best)
        cost, _, evidence = min(answers, key=lambda a: a[:2], default=(self.cap+1, 0, None))
        return cost, evidence

    def solve(self, types, rows, cap, pure, node_only):
        self.types, self.cap, self.node_only = types, cap, node_only
        ty = arrow(*types, o)
        if order(ty) > 5 or not isinstance(cap, int) or cap < 0:
            raise ValueError("require order <= 5 and an integer cap >= 0")
        for t in types:
            for cb in domains(t):
                for a in domains(cb):
                    if any(x != o for x in domains(a)):
                        raise ValueError('expected first-order slots')
        self.requests = tuple(dict.fromkeys(self.input(level, ts) for level, ts in rows))
        if pure and inhabit(ty) is None:
            return None, None
        choices = [tuple(j for j, (a, d) in enumerate(zip(v.active, v.erased)) if a != d)
                   for _, v in self.requests]
        roots = []
        for src in product(*choices):
            self.tick()
            roots.append(State((), tuple((i, j, ()) for i, j in enumerate(src))))
        graph = {}
        while True:
            lower, frontier = self.close(graph, roots, True)
            if lower > cap:
                return None, None
            minimum, proof = self.close(graph, roots, False)
            if lower == minimum:
                break
            assert frontier
            for st in frontier:
                self.tick()
                assert st.rows and st not in graph
                graph[st] = tuple(self.steps(st))
                self.states += 1

        def build(gs, locals_, tree):
            self.tick()
            def filler():
                return inhabit(ty)(*gs) if pure else b
            if tree is None:
                return filler()
            index, kids = tree
            if index < len(gs):
                f = gs[index]
                arms = tuple(range(len(domains(f.ty))))
            else:
                f, arms = locals_[index-len(gs)]
            assert len(arms) == len(kids)

            def child(cb, j):
                if j not in arms:
                    assert cb == o
                    return filler()
                sub, keep = kids[arms.index(j)]
                def body(*ys):
                    context = locals_ + tuple((y, tuple(range(len(domains(y.ty))))) for y in ys)
                    reduced = []
                    for col, used in keep:
                        var, old = context[col]
                        reduced.append((var, tuple(old[d] for d in used)))
                    return build(gs, tuple(reduced), sub)
                return lam(domains(cb), body)
            return f(*(child(cb, j) for j, cb in enumerate(domains(f.ty))))

        witness = lam(types, lambda *gs: build(gs, (), proof))
        assert witness.ty == ty
        validate(witness, set() if pure else {b})
        for level, inputs in rows:
            # Check the original unmodified terms by a separate beta-eta normalizer.
            result = witness(*inputs)
            if level == INSIDE:
                result = g(Term(S, 'lam', p, result))
            trial = Term(arrow(o, G, o), 'lam', b, Term(arrow(G, o), 'lam', g, result))
            try:
                correct = normal(trial) == normal(lam([o, G], lambda z, h: h(I)))
            except RuntimeError as error:
                raise Limit from error
            if not correct:
                raise AssertionError("witness failed long normalization")
        return minimum, witness


def run(types, rows, cap, *, pure=False, node_only=False, fuel=500_000):
    """Rows include their original request ID after removing exact duplicates.
    By default use the sum over children. node_only=True tests the node peak.
    The solver does not infer any cap and does not prepare whole equations."""
    if not __debug__:
        raise RuntimeError("run without -O")
    search = Search(fuel)
    try:
        minimum, witness = search.solve(tuple(types), tuple((w, tuple(ts)) for w, ts in rows),
                                        cap, pure, node_only)
        return Result('EMPTY_AT_CAP' if witness is None else 'FOUND',
                      minimum, witness, search.states, search.moves)
    except (Limit, RecursionError):
        return Result('UNKNOWN', None, None, search.states, search.moves)


def require(types, rows, cost, *, pure=False, node_only=False, fuel=500_000):
    """Check both sides of the threshold. A resource failure is a failed check."""
    if not __debug__:
        raise RuntimeError("run without -O")
    if cost:
        lower = run(types, rows, cost-1, pure=pure, node_only=node_only, fuel=fuel)
        assert lower.status == 'EMPTY_AT_CAP', (cost-1, lower)
    answer = run(types, rows, cost, pure=pure, node_only=node_only, fuel=fuel)
    assert answer.status == 'FOUND' and answer.minimum == cost, (cost, answer)
    return answer


def seven():
    # The first member of the family in Section 24.2.
    cty = arrow(P, S, o)
    def q(c, x):
        e = c(K(K(c(snd, I))), I)
        return c(K(K(x)), K(e))
    du = lam([cty], lambda c: c(lam([o, o], lambda x, z: q(c, x)), I))
    df = lam([cty], lambda c: c(fst, lam([o], lambda x: q(c, x))))
    a = lam([P, S], lambda f, u: g(u))
    v = lam([P, S], lambda f, u: g(lam([o], lambda x: f(x, b))))
    w = lam([P, S], lambda f, u: u(f(b, g(I))))
    rows = [(BEFORE, (du, a)), (BEFORE, (df, v)), (BEFORE, (du, w))]
    for node, cost in ((True, 4), (False, 7)):
        result = require([du.ty, cty], rows, cost, pure=True, node_only=node, fuel=2_500_000)
        print('three requests:', 'node' if node else 'cut', result.minimum,
              'expanded', result.states, 'moves', result.moves)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    require([], [], 0)
    require([P, o], [], 0, pure=True)
    assert run([], [], 0, pure=True).status == 'EMPTY_AT_CAP'
    assert run([], [(BEFORE, ())], 0).status == 'EMPTY_AT_CAP'
    require([o], [(BEFORE, [g(I)])]*2 + [(INSIDE, [p])], 0, pure=True)
    require([G], [(BEFORE, [g])], 1, pure=True)
    assert run([G], [(BEFORE, [g])], 1, fuel=0).status == 'UNKNOWN'
    try:
        run([o], [(BEFORE, [p])], 0)
    except ValueError:
        pass
    else:
        raise AssertionError("pin accepted at wrong level")

    # Two possible sources. A common answer must select a shared one.
    require([o, o], [(BEFORE, (g(I), g(I))), (INSIDE, (b, p))], 0, pure=True)
    cross = [(BEFORE, (g(I), b)), (INSIDE, (b, p))]
    assert run([o, o], cross, 1).status == 'EMPTY_AT_CAP'
    require([P, o, o], [(BEFORE, (fst, g(I), b)), (INSIDE, (snd, b, p))], 0, pure=True)
    # Same written higher head called twice in Section 32. One budget unit fails.
    cty = arrow(P, S, o)
    u = lam([cty], lambda c: c(K(K(b)), K(g(I))))
    v = lam([cty], lambda c: c(fst, lam([o], lambda a: c(K(K(g(I))), K(a)))))
    require([u.ty], [(BEFORE, (t,)) for t in (u, v)], 2)
    result = require([u.ty, o], [(BEFORE, (t, b)) for t in (u, v)], 2, pure=True)
    print('two calls: cut', result.minimum, 'expanded', result.states, 'moves', result.moves)
    seven()
    print('PASS: exact caps on the chosen prepared lists, long-form witness checks')


if __name__ == '__main__':
    main()
