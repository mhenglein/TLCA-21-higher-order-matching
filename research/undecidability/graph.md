# Reusing an earlier state is harmless with a fixed choice

Write 0, write 1, then continue from the state after writing 0.
The second write is no longer on the path to the answer. Can a read
still use the register it bound?

**No, if the path must pass every order test below.** More generally
[Queue.graphs](AdvGraph.lean#L279) proves that allowing arbitrary earlier
states does not enlarge the language in the [binary queue reduction](queue.md).
This is a theorem about the finite games. It does not assume that a
matching equation can already force such a graph.

In a [graph](AdvGraph.lean#L5), each step names any previous state, the
initial state included. The step stores its result as one more state.
Each write also stores a colour. Reads can name any previous write.
Stop names a state to check. All names must stay fixed across games
and all their branches.

Follow the chosen final state backwards. Each state has only one
predecessor, so this gives a single path. Discard the other steps but
temporarily keep a placeholder for each discarded write. Each such
write started in some state, and we still have both of its branch
choices. [Queue.ancestor](AdvGraph.lean#L52) checks this statement.

Use the same order game with one change. A write from a failed state
stays failed, but it emits 00 or 01 at the choice of the tester.
This makes no difference on an ordinary path. It lets the tester
mark even a discarded write whose own calculation failed.

* Leave every write on the selected path unmarked.
* Choose the branch with right bit 1 at every discarded write.
* Before the first read of a discarded write, the head and tail
  on the path are both 0. That read either fails immediately or
  raises the head to 1. It can never decrease. The tail stays 0.
  Therefore the final state would fail.

[Queue.no_orphan](AdvGraph.lean#L219) proves that every read on a
winning path names a write also on the path. Once those writes have
been renumbered, [Queue.preserve](AdvGraph.lean#L124) transfers **every**
other game to this one plan. Conversely an ordinary plan is already
a graph. The test does not handle choices that vary across branches.

[Reproduce the checks](README.md#reproduce-the-checks).
