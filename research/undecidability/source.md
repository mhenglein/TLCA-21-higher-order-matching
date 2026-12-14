# From directed word rewriting to one equation

The small example in [ThueExamples](AdvThue.lean#L311) uses two
rules. One inserts 2 at any cut. The other deletes 1. Starting at 01,
we can insert 2 between the symbols, getting 021, then delete 1 to get
02. We cannot reach 03 since nothing introduces a 3. The first matching
instance has a closed constant-free solution. The second has no solution,
even with arbitrary free parameters.

## Statement

[Source.reduction](AdvThue.lean#L288) gives one map for all finite rule
lists R and all words x and y over natural numbers.

```lean
theorem reduction (R : Rules) (x y : Word) :
    Reaches R x y ↔ Matching.Solvable (translate R x y)
```

[Step](AdvThue.lean#L162) replaces a single occurrence of a left
side by its corresponding right side, preserving the two surrounding
words. [Reaches](AdvThue.lean#L229) permits zero or more steps, all
directed. Renaming the symbols of a finite alphabet to natural numbers
preserves and reflects these derivations. Only finitely many letters
occur in any input. The empty word and empty sides of rules are legal.

A uniform decision algorithm for these matching instances would decide
the word problem for finite semi-Thue systems. This contradicts
[Theorem 23.4, §23.5](https://www.rose-hulman.edu/class/cs/csse474/textbook/Part4-%28Chapters_17-26%29.pdf#page=121).
This argument uses the standard undecidability theorem externally.
The equivalence above is checked in Lean. The effectiveness argument
below follows the actual constructors.

## One rewrite with a binary queue

The control reads a log over four instructions. It can put 0 or 1 on
the right or get 0 or 1 from the left, with a get requiring the exact
requested bit. [runs_log](AdvRun.lean#L93) separates acceptance by
the finite controller from successful replay on a queue. Begin and
end with the empty queue.

Use 0 as a separator. [Encode](AdvThue.lean#L6) the symbol n as
n+1 ones followed by a zero. Thus 0 as a symbol is 10, 1 is 110 and
the word 01 followed by the separator is 101100. Between operations
the queue holds an unread word, the separator and a word already
written. Every get of a symbol must start with 1. It cannot consume
the separator or cross it.

Start by putting the whole initial word followed by the separator.
Choose each phase from this regular expression.

```text
copy   = union over i of (get(i) put(i))
rule   = union over (u,v) in R of (get(u) put(v))
phase  = copy* rule copy* get(separator) put(separator)
whole  = put(x separator) phase* get(y separator)
```

Each word action expands into its bit actions. For copy use the letters
of x and all the right sides. Any other letter is absent from every
reachable word. The [prefix proof](AdvThue.lean#L90) shows that each
copy run consumes just a prefix and appends that prefix in order.
[phase_iff](AdvThue.lean#L195) recovers one directed rewrite. The
final get of the separator forces the rest of the input to have been
consumed. Putting it back restores the boundary condition. Iteration
and reading the full target give [reach_iff](AdvThue.lean#L255).

## The finite construction

1. [Build the control](AdvRegular.lean#L5) from the finite regular
   expression. For each residual expression and letter, its partial
   derivatives describe all residuals after reading that letter.
   A finite list of expressions contains the initial one and is
   closed under these derivatives. Enumerate sublists, update a state
   by filtering the fixed list, and accept if a residual accepts the
   empty log. Duplicate entries have no effect. [correct](AdvRegular.lean#L424)
   proves both directions for every log.
2. [Build the two games](AdvArenaBridge.lean#L5) by finite table lookup.
   A controller with m states uses d = m + 9 colours. The [root trials](AdvAcceptance.lean#L287)
   enumerate all required assignments. Each [callback chain](AdvSyntaxWalk.lean#L366)
   traverses a finite list with one initial pair and d² further pairs.
   [Recipes](AdvRecipe.lean#L5) use finite products, table lookups and
   composition. The code constructs typed syntax by structural recursion,
   including ordinary renaming, application and abstraction.
3. [Assemble the equation](AdvReduction.lean#L253) from the two lists of
   test terms. The [control theorem](control.md) handles any solution.
   The [syntax check](AdvBareWitness.lean#L404) includes the types of
   subterms and a complete set of pure witnesses. The translated
   problem has a single order-eight unknown and order-seven result.

The finite controller may be exponentially large even before term
expansion. The construction never tests whether the source word can
reach its target. It generates an instance for both answers.
