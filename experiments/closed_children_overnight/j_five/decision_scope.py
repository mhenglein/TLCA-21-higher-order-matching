"""Theorem 22.3. Unseen sites at joins and scans with no placements.

Small abstract libraries, not necessarily images of lambda terms. The
two kinds R and B are independent eligible slots. There are no current
readings or charges. All tables pass. Each call can bind every still
unpaid mark of its kind in its continuing child. Python 3.9+.
"""
from collections import Counter
from itertools import product
from typing import NamedTuple


class Node(NamedTuple):
    kind: str
    children: tuple = ()
    births: str = ""
    slot: str = ""
    library: tuple = ()


def leaf(s):
    return Node("leaf", births=s)


def bounded(t, slot, births=""):
    return Node("scan", (t,), births, slot)


def join(t, u):
    return Node("join", (t, u))


def interval(t, lib):
    return Node("exit", (t,), library=lib)


def direct(t):
    """Bottom up with no routes or added proof trees.

    Repeated debts of a kind can all use one slot, and binding more
    cannot invalidate any table in this model. Test *every* finite
    interval length by reachability on at most four sets of kinds.
    """
    if t.kind == "leaf":
        return {frozenset(t.births)}
    if t.kind == "join":
        return {a | b for a in direct(t.children[0]) for b in direct(t.children[1])}
    owed = direct(t.children[0])
    if t.kind == "scan":
        return {(a - {t.slot}) | set(t.births) for a in owed}
    assert t.kind == "exit"
    work = list(owed)
    while work:
        a = work.pop()
        for slot, new in t.library:
            b = (a - {slot}) | set(new)
            if b not in owed:
                work.append(b)
                owed.add(b)
    return owed


def index(t, path=()):
    yield path, t
    for i, child in enumerate(t.children):
        yield from index(child, path + (i,))


def prove(t, mode="full"):
    """Make a finite payment proof, unfolding each use separately."""
    nodes = dict(index(t))
    bounded_slots = {p: scan.slot for p, scan in nodes.items() if scan.slot}
    types = {(p, slot, births) for p, h in nodes.items()
             for slot, births in h.library}
    proof = {}

    def pay(site, kind):
        for p, slot in bounded_slots.items():
            # A bounded scan owns just edge 0. Its own sites are born
            # at its output, too late to be in this edge.
            route = site[:len(p)+1] == p + (0,)
            if mode == "own":
                route |= site == p
            if mode == "sibling":
                route |= site[:len(p)] != p and p[:len(site)] != site
            if slot == kind and route:
                return ("fixed", p)
        for key in proof:
            p, slot, _ = key
            # A new occurrence at the same exit comes *after* its parent.
            if slot == kind and site[:len(p)] == p:
                return ("new", key)
        return None

    while True:
        wave = {}
        for key in sorted(types - proof.keys()):
            p, _, new = key
            children = [pay(p, kind) for kind in new]
            if all(children):
                wave[key] = children
        if not wave:
            break
        proof.update(wave)
    roots = {(p, j): pay(p, kind) for p, n in nodes.items()
             for j, kind in enumerate(n.births)}
    if not all(roots.values()):
        return None
    if mode != "full":
        return True

    # One event per occurrence, even when the same type is used twice.
    plan, receivers = {p: [] for p in nodes}, {}

    def unfold(site, witness):
        tag, target = witness
        if tag == "fixed":
            receivers[site] = target
            return
        p, slot, births = target
        call = (p, "added", len(plan[p]))
        receivers[site] = call
        plan[p].append((call, slot, births))
        for j, child in enumerate(proof[target]):
            unfold((call, j), child)

    for site, witness in roots.items():
        unfold(site, witness)
    return plan, receivers


def replay(t, result, stats):
    """Read off actual binders from the expanded tree, outside in."""
    plan, receivers = result
    checked = set()

    def birth(at, kinds, available):
        for j, k in enumerate(kinds):
            assert available[receivers[at, j]] == k
            checked.add((at, j))

    def visit(n, path, available):
        env = dict(available)
        for call, slot, kinds in reversed(plan[path]):
            assert (slot, kinds) in n.library and call not in env
            birth(call, kinds, env)
            env[call] = slot
            stats["fresh_calls"] += 1
        birth(path, n.births, env)
        for i, child in enumerate(n.children):
            inside = dict(env)
            if n.kind == "scan":
                assert i == 0
                inside[path] = n.slot
            visit(child, path + (i,), inside)

    visit(t, (), {})
    assert checked == receivers.keys()
    stats["checked_sites"] += len(checked)


def cases():
    rb, br = ("R", "B"), ("B", "R")
    libs = ((), (rb,), (br,), (rb, br), (("R", ""),), (br, ("R", "")),
            (("R", "BB"), ("B", "")))
    for l, r, side in product(("", "R", "B", "RR"), ("", "B", "R"), ("", "R", "B")):
        for a, b, top in product(libs, libs, ((), (br,), (rb, br), (("B", ""),))):
            left = bounded(interval(leaf(l), a), "R", side)
            right = interval(bounded(leaf(r), "B"), b)
            t = interval(join(left, right), top)
            yield t
            # In the other shape one enclosing bounded binder can pay
            # in both children and for any fresh calls inserted at top.
            yield bounded(t, "B")


if __name__ == "__main__":
    stats = Counter()
    # Each of the following would pass an incorrectly weakened rule.
    own = bounded(leaf(""), "R", "R")
    sibling = join(bounded(leaf(""), "R"), leaf("R"))
    assert prove(own, "own") and prove(own) is None
    assert prove(sibling, "sibling") and prove(sibling) is None
    assert not prove(interval(leaf("R"), (("R", "R"),)))
    for tree in cases():
        answer = prove(tree)
        ok = frozenset() in direct(tree)
        assert ok == (answer is not None)
        if ok:
            replay(tree, answer, stats)
            stats["paid"] += 1
        else:
            stats["unpaid"] += 1
            stats["wrong_own"] += int(bool(prove(tree, "own")))
            stats["wrong_sibling"] += int(bool(prove(tree, "sibling")))
    assert all(stats[k] for k in ("paid", "unpaid", "wrong_own", "wrong_sibling", "fresh_calls"))
    print(dict(sorted(stats.items())))
