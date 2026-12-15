# An independent proof of undecidability by queues

**The [order-five proof](../../paper/queue-five.pdf) uses the controller
simulation here and [a different equation](../queue_five/result.md).**
One atom, no constants, Church two and one unknown used many times
suffice. See its [machine theorem](../queue_five/QFMachine.lean#L46)
and [replay](../queue_five/integration.md). Run
`python3 -B scripts/reproduce.py queue-five` for that proof.

**[Earlier order-seven proof](direct.md).**
The [direct proof](AdvDirectMachine.lean#L266) fixes the target
to Church two. It replaces the continuation with a second evaluation
at 1 that keeps captured numbers from changing a successful test.

[No deterministic tape machine decides higher-order βη matching](AdvPackMachine.lean#L147),
even for the one fixed target `λf x g. g (f (f x))`.
The [diagonal argument](diagonal.md) constructs a counterexample for
each proposed machine. Lean checks the simulation, the printer for
the entire matching problem and the contradiction. It uses no external
undecidability theorem.

[One head occurrence and Church two](numeral.md) suffice at
order nine. The unknown appears once before and after normalization.
The [observer proof](marker.md) gives the same occurrence bound for
`λf x g. g (f (f x))`. With repeated calls this last target works at
order seven. Both observer variants can use one or two ground atoms.

The key [equivalence](AdvReduction.lean#L339) turns acceptance by a finite
binary queue machine into solvability of [one equation](equation.md).
The [one unknown](AdvBareWitness.lean#L271) has order eight. Its register arity
grows with the machine. [Both sides and a complete family of witnesses](AdvBareWitness.lean#L309)
use just two ground atoms and no constants. The converse covers
arbitrary well-typed replacements. Open solutions give the same answer.

Takeshi Tsukada's [earlier preprint](https://hexagonmath.org/pdf/2612.02069v1#page=4)
first proved undecidability at order five with one atom. The independent
queue construction now attains that order. It imports the repository's
Lean foundations and local queue modules. The [order-five transfer](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/main/research/scans)
and [fixed-target extensions](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/main/research/fixed_target) use Tsukada's work.
The negative answer contradicts [Stirling's decidability claim](https://lmcs.episciences.org/757/pdf#page=3).
[Issue #2](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2)
tracks this route and its checks.

## Reproduce the checks

Use Python 3.9 or later and the [pinned Lean 4.36.0](../../formal/lean-toolchain).
From the repository root, for the one-atom theorem with target Church two, run

```sh
python3 -B research/undecidability/check.py --direct
```

This checks 35 modules, audits 872 local theorems and runs fresh kernel replay.
For day-to-day edits, use

```sh
python3 -B research/undecidability/check.py --direct --edit
```

This reuses unchanged modules after the first run. It audits the same
theorems and skips replay, including the replay of Lean's base library.
For a full replay with cached objects, use `--reuse` in place of `--edit`.
Both options require a trusted local cache in `work/lean-cache`.

The [machine argument](diagonal.md#the-general-machine-argument) can also
be checked on its own with `--diagonal`. Its 11 modules import only
one another and Lean's base library. This is useful when checking the
translation into queues separately from the translation into matching.

For the
[one-call theorem](AdvMarkerMachine.lean#L132), run

```sh
python3 -B research/undecidability/check.py --once
```

This builds 38 modules and audits 939 local theorems. For the
order-eight theorem with the continuation target, run

```sh
python3 -B research/undecidability/check.py --proof
```

This checks the independent fixed-target theorem end to end. Its
40 modules include six [foundations](../../formal) and 34 queue
modules. The check starts in an empty directory, treats warnings as
errors, audits all 981 local theorems against the three permitted
core axioms and runs `leanchecker --fresh` on the entire import tree.
There is no external download in this command.

**For the complete archive**, omit the selection flags. This also checks
the single-occurrence theorem, word rewriting and the earlier experiments.
It audits 1,908 local theorems across 64 queue files and builds 85
foundation modules. All modes support `--jobs 1` on limited memory.
By default at most four Lean processes run in parallel.

A [single call suffices for any fixed Church numeral at least two](numeral.md).
The [transformation itself](numeral.md#preserve-the-exact-target)
preserves every numeral, including zero and one.
Run `python3 -B research/undecidability/check.py --numeral` to check
the order-nine proof in 40 modules with 966 theorem audits.

The separate [low-order encoding test](factor.md) uses eight modules.
Run `python3 -B research/undecidability/check.py --factor` to check it.
Use `--register` to include the exact order-four bound for the queue
registers. The [selector theorem](selector.md) also covers codes chosen
from scratch. Use `--selector` to check it. Use `--bypass` for the
[order-six counterexample](selector.md#how-the-candidate-skips-both-games-c217).
These results concern the register interface used in this proof.

## The order-eight proof in six steps

Write 0 and then 1 to an empty queue. Its first read must return 0.
The challenge is to enforce that order when a substitution can refer
to **any** earlier write. The same argument has to work for queues of
unbounded length.

1. **Order the reads.** A finite controller checks the bits. Another
   test marks each possible cut through the writes. Reading the wrong
   position fails at some cut. Both [games](AdvQueueMachine.lean#L446)
   must use one plan. A [predecessor chain](graph.md) handles references
   to earlier states.
2. **Recover control.** The [equation](equation.md) supplies operations
   for stopping, writing and reading. A solution can return to an
   older continuation. A call on two copies of a distinguished register
   exposes that return. [Control extraction](control.md) accounts for
   both cases for every typed term.
3. **Recover data.** A fresh endpoint and a fresh unary function
   [test arbitrary higher-order arguments](guard.md). The resulting
   [circuits](gates.md) must select the same register across the tests.
   The [implementation](engine.md) realizes those tests in typed syntax.
4. **Match a run.** An accepting run gives a pure witness. In the
   converse direction the [two extractions](AdvAcceptance.lean#L396)
   and the [queue translation](AdvArenaBridge.lean#L755) recover an
   accepting run. This gives [both directions](AdvReduction.lean#L339)
   for ordinary matching.
5. **Fix the target.** The [square in the numerical test](packed.md)
   uses the fact that a²b = 2 forces a = 1 and b = 2 for positive
   integers. [Compression](AdvPackTarget.lean#L128) preserves each
   solving substitution.
6. **Defeat a proposed decider.** A finite program prints the whole
   typed equation, including the type of its unknown. Give a controller
   its own code. The [diagonal argument](diagonal.md) makes its equation
   solvable precisely when the proposed decider says no.

## Other results and proof history

* The [observer argument](AdvMarker.lean#L159) replaces `q t = r` by
  `z (λy. g (q y)) = g r`. It works with arbitrary parameters and
  answer types. The observer `g` is a fresh variable of a possibly
  familiar type. First cancel its outer call. Then set `g` to a constant
  function to remove any dependence on the parameters inside `t`. The [queue specialization](AdvMarkerQueue.lean#L173)
  takes the order to nine. Its [type and occurrence checks](AdvMarkerQueue.lean#L316)
  also cover the earlier two-atom target.
* The earlier [single-occurrence proof](origin.md) retains the fixed target and raises
  the order to ten. The [origin lemma](AdvOriginOnce.lean#L447)
  works independently of queue machines.
* [Directed word reachability](source.md) is another reduction to
  matching. The direct proof above needs no undecidability premise.
* [The restricted script construction](queue.md) fails for arbitrary
  witnesses. [Earlier tests and counterexamples](experiments.md) include
  the failed β-only transfer, hidden inputs and finite leaf tests.
  The [original proposal](candidate.md) preserves a proof attempt.
  The [gate argument](gates.md#a-necessary-correction) explains a repair.

## Independent export check

A second check uses the Lean 4.36.0 distribution with `leanexport`,
`leanchecker` and `nanoda_bin` in the same bin directory. Supply its
absolute path. To check only the independent order-seven proof, run

```sh
python3 -B research/undecidability/check_export.py "$(lean --print-prefix)/bin" --direct
```

[The export checker](check_export.py) builds the same 35 modules as
`check.py --direct`. The same selection flags work in both scripts.
Omit the flag for the complete archive. The export always starts from
a fresh directory and ignores the local cache. Up to four processes
compile independent imports in parallel. Use `--jobs 1` to run serially.

It checks that each requested theorem occurs in the export and that
every axiom is permitted. The Lean kernel and Nanoda then check the
same proof data. Both builds treat warnings as errors, including deprecated lemma names. Neither script changes tracked files.
