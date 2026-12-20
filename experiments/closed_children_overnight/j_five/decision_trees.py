"""Section 19 and Theorem 22.3. A finite comparison with direct payments.

Two protected words, one exit and one slot per call. One gap class can
be subdivided as often as needed, with a common order on both words.
These are small abstract tables, not a solver for J. Python 3.9+.
"""
from collections import Counter, deque
from itertools import combinations
from typing import NamedTuple


# Two orders of three regions. Region h has no ordered reading.
ORDERS = ("xyz", "yxz")
LEFT, RIGHT, MEMBER = 1, 2, 4
COST = dict(x=LEFT, y=MEMBER, z=0, h=RIGHT)
NEVER = len(ORDERS[0])


class Debt(NamedTuple):
    kind: str
    seen: int
    cost: int = 0


class Action(NamedTuple):
    kind: str
    places: str
    births: tuple = ()


def union(parts):
    result = 0
    for region in parts:
        result |= COST[region]
    return result


def legal(action):
    charges = union(action.places)
    return not (charges & LEFT) or bool(charges & RIGHT)


def firsts(action):
    return tuple(min((i for i, r in enumerate(w) if r in action.places),
                     default=NEVER) for w in ORDERS)


def serves(action, debt, deadline):
    if action.kind != debt.kind or debt.cost & ~union(action.places):
        return False
    for i, first in enumerate(firsts(action)):
        if debt.seen >> i & 1:
            # First in the same region can be strictly earlier at a fresh key.
            if first == NEVER or first > deadline[i]:
                return False
    return True


def prove(library):
    """Least closure. A first proof can only use strictly earlier stages."""
    proof = {}
    while True:
        incoming = {}
        for a in library:
            if a in proof or not legal(a):
                continue
            children = []
            for m in a.births:
                for b in proof:
                    if serves(b, m, firsts(a)):
                        children.append(b)
                        break
                else:
                    break
            else:
                incoming[a] = tuple(children)
        if not incoming:
            return proof
        proof.update(incoming)


def direct(library, initial):
    """Independent forward search. Pay all eligible pending births in one call.

    A state uses actual region letters and '*' for a word with no obligation.
    Among n calls place the ith in the (n+1-i)th subpart of each of its
    regions. Thus the new first is strictly earlier in its own region.
    Paying all matching old debts is harmless, and equal remaining demands
    can share a payer. Fresh births are added only AFTER the old payments.
    """
    queue = deque([(frozenset(initial), ())])
    visited = set()
    while queue:
        pending, history = queue.popleft()
        if not pending:
            return history
        if pending in visited:
            continue
        visited.add(pending)
        for a in library:
            regions = set(a.places)
            if 'x' in regions and 'h' not in regions:
                continue
            def accepts(item):
                kind, need, cut = item
                if kind != a.kind:
                    return False
                if any((need & flag) and key not in regions
                       for flag, key in ((LEFT, 'x'), (RIGHT, 'h'), (MEMBER, 'y'))):
                    return False
                return all(end == '*' or regions.intersection(w[:w.index(end)+1])
                           for end, w in zip(cut, ORDERS))
            rest = frozenset(item for item in pending if not accepts(item))
            if rest == pending:
                continue
            fresh = set()
            for m in a.births:
                cut = ''.join(next(r for r in w if r in regions)
                              if m.seen & (1 << i) else '*'
                              for i, w in enumerate(ORDERS))
                fresh.add((m.kind, m.cost, cut))
            queue.append((rest | fresh, history + (a,)))
    return None


def play(history, roots, assigned=None):
    """Place at disjoint parts, scan both physical lists, check each debt.

    Assigned contains the particular debt (producer, site) for each call
    of an unfolded tree. A direct plan may instead pay several at once.
    """
    words = []
    pending = {(-1, j): m for j, (m, _) in enumerate(roots)}
    for i, order in enumerate(ORDERS):
        word = []
        for r in order:
            for t in reversed(range(len(history))):
                if r in history[t].places:
                    word.append((t, r))
            word.extend((-1, j) for j, (_, cut) in enumerate(roots) if cut[i] == r)
        words.append(word)
    for t, a in enumerate(history):
        assert legal(a)
        selected = {(t, r) for r in a.places}
        ready = set()
        for site, debt in pending.items():
            if debt.kind != a.kind or debt.cost & ~union(a.places):
                continue
            if all(site not in w or selected.intersection(w[:w.index(site)]) for w in words):
                ready.add(site)
        if assigned is not None:
            assert assigned[t] in ready
            ready = {assigned[t]}
        assert ready
        for site in ready:
            del pending[site]
        for i, word in enumerate(words):
            emissions = [(t, j) for j, m in enumerate(a.births) if m.seen & (1 << i)]
            out, fresh = [], True
            for site in word:
                if site in selected:
                    if fresh:
                        out.extend(emissions)
                        fresh = False
                elif site not in ready:
                    out.append(site)
            assert not fresh or not emissions
            words[i] = out
        for j, m in enumerate(a.births):
            pending[t, j] = m
    assert not pending and all(not w for w in words)


def unfold(proof, roots):
    history, assigned = [], []

    def visit(site, a):
        t = len(history)
        assigned.append(site)
        history.append(a)
        for j, b in enumerate(proof[a]):
            visit((t, j), b)

    for j, (m, cut) in enumerate(roots):
        deadline = tuple(NEVER if r == '*' else w.index(r) for r, w in zip(cut, ORDERS))
        for a in proof:
            if serves(a, m, deadline):
                visit((-1, j), a)
                break
        else:
            return None
    return history, assigned


def check():
    p, q = Debt("p", 3), Debt("q", 3)
    hidden, charged = Debt("q", 0), Debt("q", 0, MEMBER)
    loop = Action("p", "z", (p,))
    empty = Action("q", "")
    library = (
        loop, Action("p", "z", (q,)), Action("p", "xyh", (hidden,)),
        Action("p", "z", (Debt("q", 1), Debt("q", 2, MEMBER))),
        empty, Action("q", "xh"), Action("q", "y"), Action("q", "xyh", (p,)),
        Action("q", "z", (Debt("p", 1),)), Action("p", "x"),
    )
    assert direct((), []) == () and unfold(prove(()), []) == ([], [])
    assert not prove([loop]) and direct([loop], [("p", 0, "zz")]) is None
    assert serves(loop, p, firsts(loop))  # An edge to itself would pass.
    assert unfold(prove([empty]), [(hidden, "**")]) is not None
    assert unfold(prove([empty]), [(charged, "**")]) is None
    assert not legal(library[-1])
    cases = (
        [(p, "zz")], [(p, "xy")], [(q, "xy")], [(hidden, "**")],
        [(charged, "**")], [(p, "zz"), (p, "zz")],
        [(p, "zz"), (Debt("q", 1, LEFT), "x*")],
        [(Debt("p", 2, MEMBER), "*y"), (q, "zz")],
    )
    stats = Counter()
    for length in range(len(library)+1):
        for lib in combinations(library, length):
            proof = prove(lib)
            for roots in cases:
                stats["questions"] += 1
                plan = direct(lib, [(m.kind, m.cost, cut) for m, cut in roots])
                tree = unfold(proof, roots)
                assert (plan is None) == (tree is None), (lib, roots)
                if plan is None:
                    stats["no"] += 1
                    continue
                play(plan, roots)
                play(tree[0], roots, tree[1])
                stats["yes"] += 1
                stats["unfolded_calls"] += len(tree[0])
                stats["shorter_direct"] += int(len(tree[0]) > len(plan))
                stats["longest_forest"] = max(stats["longest_forest"], len(tree[0]))
    assert stats["shorter_direct"] and stats["longest_forest"] >= 4
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    check()
