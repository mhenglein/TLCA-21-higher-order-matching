"""Adversarial tests of the typed equation against an independent syntax walk."""
from equation import A, G, SLOT, Equation, Machine
from readback import read
from stlc import I, L, O, R, lam, number, var

ONE = Machine(((0, 0, 0, 0),), (0,))
EMPTY = Machine(((0, 0, 0, 0),), ())
UNREACHABLE = Machine(((0, 0, 0, 0), (1, 1, 1, 1)), (1,))
# A put of 1 followed by a get of 1 is the only path to the final state.
PAIR = Machine(((3, 1, 3, 3), (3, 3, 3, 2), (3, 3, 3, 3), (3, 3, 3, 3)), (2,))
# Same graph, but a get of 0 instead. No path accepts.
WRONG = Machine(((3, 1, 3, 3), (3, 3, 2, 3), (3, 3, 3, 3), (3, 3, 3, 3)), (2,))


def raw(e, sequence, parent=None, alter=None):
    """Arbitrary instruction sequence, earlier field frames and untrusted arguments."""
    def program(ops, fields, initial):
        def step(j, frames, tags):
            idx = e.table[sequence[j]]
            ins = e.ops[idx]
            choice = j if parent is None else parent[j]
            fields = [frames[choice if type(choice) is int else choice[i]][i] for i in SLOT]
            refs = [tags[-1][0]] + ([tags[1][1] if len(tags) > 1 and len(tags[1]) > 1
                                     else initial] if ins.op == "-" else [])
            if alter:
                alter(j, fields, refs, frames, tags, ops)
            if ins.op == "=":
                return ops[idx](*fields, *refs)

            def child(*fresh):
                return step(j + 1, frames + [fresh[:4]], tags + [fresh[4:]])
            return ops[idx](*fields, *refs, lam(ins.child(), child))
        return step(0, [fields], [(initial,)])
    return e.program(program)


def unary(word):
    def wrap(z):
        for h in reversed(word):
            z = h(z)
        return z
    return lam((O,), wrap)


def chain(state=0, after=0, finish=0, bit=1, take=1):
    return [((state, 0, 0), "+", bit), ((after, 1, 0), "-", take),
            ((finish, 1, 1), "=", 0)]


PUT = ((0, 0, 0), "+", 0)
END = ((0, 0, 0), "=", 0)


def verify(e, term, expected=None, full=False, all_tests=False):
    """Compare on structure alone as well as on the entire problem."""
    assert term.ty == e.x.ty
    by_shape = read(e, term, True) is not None
    by_run = read(e, term) is not None
    errors = []
    for key, row in e.rows.items():
        if key[0] == "word":
            if not errors:
                assert by_shape
            elif not all_tests:
                break
        n = number(row, e.x, term, 2)
        if n != 1:
            if key[0] != "word":
                assert not by_shape, (key, n)
            errors.append((key, n))
            if not all_tests:
                break
    passed = not errors
    assert passed == by_run, (by_shape, by_run, errors)
    assert expected is None or expected == passed, errors
    if full:
        assert e.matches(term) == passed, errors
    return errors


def smoke():
    e = Equation(EMPTY)
    rigid = var(O)
    ground = e.program(lambda *_: rigid)
    errors = verify(e, ground, False, True, True)
    assert len(errors) == len(e.tests)
    print("no final", len(errors), "row failures out of", len(e.tests))
    e = Equation(UNREACHABLE)
    w = raw(e, [((1, 0, 0), "=", 0)])
    errors = verify(e, w, False, True, True)
    assert errors == [(("word", ("state", (0, 0, 0))), 0)]
    print("unreachable", errors)
    e = Equation(WRONG)
    w = raw(e, chain(after=1, finish=2, take=0))
    errors = verify(e, w, False, True, True)
    assert errors == [(("word", ("data", (1, 0))), 0)]
    print("wrong bit", errors)
    e = Equation(PAIR)
    w = e.witness([("+", 1), ("-", 1)])
    verify(e, w, True, True)
    print("forced pair", len(e.tests), "rows", e.left.size, "nodes")
    e = Equation(ONE)
    for moves in ([], [("+", 0), ("-", 0)], [("+", 0), ("+", 1), ("-", 0), ("-", 1)],
                  [("+", 1), ("-", 1), ("+", 0), ("-", 0)]):
        w = e.witness(moves)
        verify(e, w, True, True)
        print("accepted", moves, len(e.tests), "rows", e.left.maximum, 3, w.maximum)


def specific():
    e = Equation(ONE)

    def attempt(label, seq, alter, expected=False, required=None):
        w = raw(e, seq, alter=alter)
        errors = verify(e, w, expected, True, True)
        if required:
            assert any(key[0] == required for key, _ in errors), errors
        print(label, "failed", len(errors), errors[:2])

    def shortcut(j, u, v, frames, tags, ops):
        if j == 1:
            u[:] = frames[0]
            v[:] = tags[0]

    def stolen(j, u, v, frames, tags, ops):
        if j == 1:
            u[:] = frames[0]

    def copied(j, u, v, frames, tags, ops):
        if j == 0:
            u[A] = I
        else:
            u[:] = frames[0]
            u[A] = unary([frames[0][A], frames[1][A]])
            v[:] = tags[0]

    def cut(j, u, v, frames, tags, ops):
        copied(j, u, v, frames, tags, ops)
        if j == 1:
            u[A] = unary([frames[1][A], frames[0][A]])

    def disagree(j, u, v, frames, tags, ops):
        if j == 1:
            u[G] = frames[0][G]

    def hidden_end(j, u, v, frames, tags, ops):
        u[A] = lam([O], lambda _: ops[e.table[END]](*frames[0], *tags[0]))

    def concealed(j, u, v, frames, tags, ops):
        # The inner move uses an older ground point z, ignoring y.
        def body(z):
            args = list(frames[0])
            args[A] = lam([O], lambda y: frames[0][A](z))
            idx = e.table[PUT]
            return ops[idx](*args, *tags[0], lam(e.ops[idx].child(),
                            lambda *fresh: fresh[A](fresh[G](z))))
        u[A] = lam([O], body)

    def ghost(j, u, v, frames, tags, ops):
        # Freshly bound tag of a move inside a reference.
        idx = e.table[PUT]
        v[0] = lam((O, O), lambda l, r: ops[idx](*frames[0], *tags[0],
                   lam(e.ops[idx].child(), lambda *fresh: fresh[4](l, r))))

    def nesting(j, u, v, frames, tags, ops):
        idx = e.table[PUT]
        # Invalid answers in arguments that are never reached.
        wrong = [I, I, I, I, R]
        u[A] = lam([O], lambda z: ops[idx](*wrong, lam(e.ops[idx].child(),
                   lambda *_: frames[0][A](z))))
        v[0] = lam((O, O), lambda l, r: tags[0][0](l,
                   ops[idx](*wrong, lam(e.ops[idx].child(), lambda *ww: ww[5](l, r)))))

    def doubled(j, u, v, frames, tags, ops):
        if j == 1:
            p = v[1]
            v[1] = lam((O, O), lambda l, r: p(p(l, r), r))

    def ignored(j, u, v, frames, tags, ops):
        v[0] = L

    def cross(j, u, v, frames, tags, ops):
        if j == 1:
            v.reverse()

    attempt("skip whole move", [PUT, END], shortcut, True)
    attempt("tag of skipped move", [PUT, END], stolen, required="scope")
    attempt("trailing empty expansion", [PUT, END], copied, required="copy")
    attempt("leading empty expansion", [PUT, END], cut, required="first")
    attempt("different field chains", chain(), disagree, required="pair")
    attempt("stop in field", [END], hidden_end, required="charge")
    attempt("captured ground", [END], concealed, required="pair")
    attempt("local tag", [END], ghost, required="scope")
    attempt("ignored branches", [END], nesting, True)
    attempt("repeated tag", chain(), doubled, required="word")
    attempt("constant tag", [END], ignored, required="path")
    attempt("state vs bit", chain(), cross, required="word")


if __name__ == "__main__":
    smoke()
    specific()
