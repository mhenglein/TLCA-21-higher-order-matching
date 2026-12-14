# How the machine gets its own counterexample

Take any proposed matching machine M. [The main theorem](AdvUndecidable.lean#L76)
supplies a well-typed equation P with the following property.

```text
M reaches its no state on the bits of P   iff   P has a solution.
```

If M decides matching, the left side means that P has no solution.
The contradiction only uses valid inputs. The same equation defeats a
decider for pure solutions and one for open solutions.

## A printer, then a machine

Write E(c,x) for the [equation](equation.md) asking whether the finite
queue controller c accepts input tree x. Two ingredients suffice.

1. A single finite program given the code of **any** controller d
   prints the bits of E(d,code(d)).
2. Any finite tree program can be run by a queue controller.

Compose the printer with a simulation of M that accepts just when M
reaches its no state. Compile that composition into a controller c.
Now give c its own code. With P = E(c,code(c)) we have

```text
c accepts code(c)   iff   M says no on the bits of P
c accepts code(c)   iff   P has a solution.
```

The first line follows from the compiler and the printer. The second
uses [soundness and completeness of the matching translation](AdvReduction.lean#L322).
The printer only reads a finite transition table. It never needs to
predict how c behaves. In particular there is no recursive definition
of the syntax of P.

## What the proofs check

* [Tape.Machine](AdvTape.lean#L20) has finite states and alphabet, a
  two-way tape, a deterministic update and distinct absorbing yes and
  no states. The head starts on the first bit, or a blank on empty input.
  [Tape.simulate](AdvTape.lean#L240) uses a pair of stacks, a current
  letter and a state. A finite table lookup implements each move.
* [Prog](AdvRun.lean#L252) contains identity, erase, two projections, two
  shape tests, pairing, composition, choice and finite iteration.
  Acceptance means that some execution returns a tree. For printers,
  [Builds](AdvCompute.lean#L16) requires a single program whose set of
  outputs on each required input is exactly the prescribed singleton.
  This excludes both failure to print and a second, spurious output.
* [controllerCode](AdvLoad.lean#L234) records the size, start state and each
  state's final flag and four transitions. Preloading first forces the
  required writes from the empty queue. Any other initial move enters
  a nonaccepting state that cannot be left.
* [Print.printer](AdvPrinter.lean#L337) produces the actual syntax of the
  matching instance, including the complete list of tests. [selfPrinter](AdvBinary.lean#L45)
  accounts for preloading. [Print.encode](AdvQuote.lean#L48) includes the
  unknown types, result type and both terms, with explicit binder
  types and variables named by level. The [public binary code](AdvBinary.lean#L61)
  writes a leaf as 0 and a node as 1 followed by its two subtrees.
  For example, a node with two leaves is 100. The theorem `read_iff`
  says that the decoder returns P exactly on its own encoding.
* [tree_machine](AdvTreeBits.lean#L456) compiles a program using finitely
  many binary queues. Each call preserves lower registers and returns
  the higher scratch registers empty. Internally a leaf uses no bits.
  A node encodes its left and right words with a 0 separator, prefixing
  every data bit with 1. A frame escapes one word and ends in 0.
  [one_queue](AdvMulti.lean#L1187) simulates those registers as frames on a
  single queue. It proves both directions for runs ending empty.
* [diagonal](AdvUndecidable.lean#L46) assembles the two lines above for tree
  programs. [machine_diagonal](AdvUndecidable.lean#L97) specializes the
  result to the no state of any tape machine. Its `Restricted` promise
  requires one order-eight unknown, no constants, only two ground atoms
  and a fixed result type of order seven. The target term may vary in that version. The [compressed proof](packed.md)
  keeps the entire right side fixed at order three.

## Stronger conclusions

[negative_unrecognizable](AdvUndecidable.lean#L123) rules out even a machine
that accepts exactly the negative cases and can loop elsewhere.
Conversely, `machine_reduction` gives a uniform finite printer from
the inputs of each fixed machine to matching problems that are solvable
exactly on the machine's yes inputs. These statements concern existence
and exactness. The construction makes no efficiency claim.
