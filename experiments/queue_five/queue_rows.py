"""Pure order-five marker protocol on literal plans with arbitrary reference trees."""
from open_word import pop, identity, succ, value

# Actions use a reference to a control state and, for a get, one to a data bit.
# Each put binds a state and a data bit. Gets bind a state. The initial state
# is a separate binder. References are binary trees on variables, with leaves
# -1 and -2 for the current first and second ground arguments.
ALL, STATES, DATA, LEFT, RIGHT = range(-5, 0)


def literal(index):
    return index, -1, -2


def pointer(t, regs):
    def read(l, r):
        if t == -1:
            return l
        if t == -2:
            return r
        index, a, b = t
        return regs[index](pointer(a, regs)(l, r), pointer(b, regs)(l, r))
    return read


def tag(mark):
    return lambda l, r: mark(l)


def state(q):
    return "state", q


def data(b, parity):
    return "data", (b, parity)


def select(mode, label):
    return (mode == ALL or mode == label or mode == STATES and label[0] == "state"
            or mode == DATA and label[0] == "data")


def bind(mode, label, child):
    if mode == RIGHT:
        return child(lambda l, r: r)
    if not select(mode, label):
        return child(tag(identity))
    # For the total count every outgoing g is ignored. The extra factor
    # then duplicates the count, which preserves and reflects one.
    body = pop(lambda p, *args: child(tag(p))(*args))
    if mode == ALL:
        return lambda g, d, s, x: body(identity, d, s, x)
    return body


def use(mode, label, address, tail):
    def run(g, d, s, x):
        z = lambda: (0, tail(g, d, s, x))
        if mode == RIGHT:
            return address(x, z)
        if mode == LEFT:
            return address(z, x)
        return address(z, z)
    return run if mode in (LEFT, RIGHT) or select(mode, label) else tail


def stop(g, d, s, x):
    return d(s(x))


def row(mode, nodes):
    # Nodes have a list of expected token labels with reference terms
    # and a list of newly bound labels. All uses precede the new binders.
    def node(i, regs):
        if i == len(nodes):
            return stop
        checks, bindings = nodes[i]

        def introduce(j, env):
            if j == len(bindings):
                return node(i + 1, env)
            return bind(mode, bindings[j], lambda p: introduce(j + 1, env + (p,)))

        tail = introduce(0, regs)
        for label, t in reversed(checks):
            tail = use(mode, label, pointer(t, regs), tail)
        return tail

    return value(node(0, ())(identity, identity, succ, None))


def tests(nodes):
    # Unmentioned colours make no calls and would give 1 on a literal plan.
    labels = {c for uses, binds in nodes for c in list(binds) + [i for i, _ in uses]}
    for mode in [LEFT, RIGHT, ALL, STATES, DATA] + sorted(labels):
        yield mode, row(mode, nodes)


def passes(nodes):
    return all(n == 1 for _, n in tests(nodes))


def trace(t):
    # An independent semantic oracle for references.
    left = []
    while isinstance(t, tuple):
        i, t, _ = t
        left.append(i)
    return left, t


def correct(nodes):
    pool, wanted = [], {"state": [], "data": []}
    for checks, bindings in nodes:
        for label, term in checks:
            seen, end = trace(term)
            while isinstance(term, tuple):
                term = term[2]
            if term != -2 or end != -1 or len(seen) != 1:
                return False
            j = seen[0]
            queue = wanted[label[0]]
            if not queue or queue.pop(0) != j or pool[j] != label:
                return False
        for label in bindings:
            wanted[label[0]].append(len(pool))
            pool.append(label)
    return not any(wanted.values())


def linear(actions, indices):
    # Control labels match the given trace. Vary the data references.
    up = down = 0
    result = [((), (state(0),))]
    ctrl = 0
    last = 0
    available = []
    for j, (op, b) in enumerate(actions, 1):
        checks = [(state(j-1), literal(ctrl))]
        binds = [state(j)]
        ctrl = last + 1
        if op == "+":
            binds.append(data(b, up % 2))
            available.append(ctrl + 1)
            up += 1
        else:
            t = -1
            for k in reversed(indices[down]):
                t = (available[k], t, -2)
            checks.append((data(b, down % 2), t))
            down += 1
        result.append((checks, binds))
        last += len(binds)
    result.append(([(state(len(actions)), literal(ctrl))], ()))
    return result


def controls():
    # No accepting state and no move means no stop constructor.
    # Blindly returning the unit still passes all rows if the
    # substitution is allowed to ignore all supplied operations.
    assert list(tests([])) == [(mode, 1) for mode in (LEFT, RIGHT, ALL, STATES, DATA)]
    for actions, indices, verdict in [
        ([], [], True),
        ([("+", 0)], [], False),
        ([("+", 1), ("-", 0)], [(0,)], False),
        ([("+", 1), ("-", 1)], [(0,)], True),
        ([("+", 0), ("+", 0), ("-", 0)], [(0, 1)], False),
        ([("+", 1), ("+", 0), ("-", 0), ("-", 1)], [(1,), (0,)], False),
        ([("+", 0), ("-", 0), ("+", 0), ("-", 0)], [(0,), (1,)], True),
        ([("+", 0), ("+", 0), ("-", 0), ("-", 0)], [(0,), (0,)], False),
        ([("+", 1), ("+", 0), ("-", 1), ("-", 0)], [(0,), ()], False),
    ]:
        nodes = linear(actions, indices)
        assert passes(nodes) == correct(nodes) == verdict, (actions, indices)
    # A non-literal valid address can call any older register off the
    # two extreme paths. Mixed branches need not equal the chosen name.
    nodes = linear([("+", 0), ("-", 0)], [(0,)])
    nodes[2][0][1] = (data(0, 0), (2, -1, (0, -1, -2)))
    assert correct(nodes) and passes(nodes)
    print("empty unrestricted shortcut and literal edge cases checked")


def weakened_checks():
    """Section 7 of the paper needs order and parity together."""
    # Distinct data colours, each used once with the right parity and bit.
    moves = [("+", 1), ("+", 0), ("+", 0), ("-", 0), ("-", 0), ("-", 1)]
    out_of_order = linear(moves, [(2,), (1,), (0,)])
    assert not correct(out_of_order)
    assert [(mode, score) for mode, score in tests(out_of_order) if score != 1] == [(DATA, 0)]

    # Remove parity from data labels on both sides of a reference.
    def erase(c):
        return data(c[1][0], 0) if c[0] == "data" else c

    pair = linear([("+", 1), ("+", 1), ("-", 1)], [(0, 1)])
    merged = [([(erase(c), t) for c, t in uses], [erase(c) for c in new])
              for uses, new in pair]
    assert not passes(pair) and passes(merged) and not correct(merged)
    print("Both weakened word tests admit an invalid plan.")


if __name__ == "__main__":
    controls()
    weakened_checks()
