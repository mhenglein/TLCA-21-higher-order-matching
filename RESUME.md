# Draft checkpoint for TLCA 21

Paused on 14 December 2026. Start from branch `codex/tlca-21`.
[Main at f036ab0](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/f036ab054d800bef9fb1f3ffcf64fff07b458dcb)
contains the last published [decision paper](paper/paper.pdf) and
[Stirling audit](paper/audit.pdf). See [STATE.md](STATE.md) for the 75/25 plan,
proof pins and limits. Both earlier counterexample handoffs are integrated.
The numerical counterexamples concern the printed size bound. Decidability
does not follow either way from those examples.

## Draft proof

[Matching.Fork.diagonal](research/draft/Fork.lean) works at any simple types
and budget of at least three. Fix a nonempty set of successful rows, one seed
in that set and a distinguished row. A predicate passes if success on the
whole set implies success at the distinguished row. Assume inside givens,
all fixed inside columns and the stated three-row tests. Each test rules out
a failure repaired by changing either of two inputs separately. If both
slices through the seed pass for an application under an inside continuation,
the diagonal passes. The proof uses two crossed tests for each successful
row and one parallel test at the distinguished row.

Lean 4.33.1 compiled this file with `-DwarningAsError=true` against existing
compiled dependencies through RootPart. It was moved unchanged outside
`formal/` to preserve the release inventory. No clean replay, exact axiom
audit or independent Lean review of this draft yet. The published verification
report excludes it.

## Resume here

1. Prove or refute the proposed lifting step. Under the three-row hypotheses,
   show that failure of a derived output after success on every retained row
   forces one given to fail a single selected valid call shared by all those
   rows. Try induction on type order for inside continuations. In the inner
   derivation induction keep reflected heads separate, split their successful
   prefixes with RootBit.left and RootBit.right, and use diagonal on other
   applications. RootBit.opening handles quotation at the seed.
2. Test this on shortest failure lists in the decision paper, pages 223–231.
   A three-row derivation need not denote a term. Neither exclusion of forks
   nor a computable bound on simultaneous failures has been proved.
   Unrestricted termination and the full Lean decision theorem remain open here.
3. Before integration, move the draft into `formal/`, register it after
   RootPart in `scripts/check.py`, audit the new declarations in
   `formal/axioms.json`, and run the clean repository checks in the README.
   Keep both editable papers and PDFs in sync for any future release.


## Pending audit check

[The trace script](research/move_check.py) checks the two original plays.
It still needs replay after each deletion in Example 7.4. Test node 6,
then the composite tile at node 14, then the remaining identity branch.
Count only the dummy lambda as the atomic leaf of the composite tile.
Check the right term and the directed intervals again on each reduced tree.
This example alone cannot validate general unfolding or extraction.

## Limit on the proposed counting argument

[BlockCore.distinguish](formal/BlockCore.lean) may choose a different variable
for each ordered pair. Equal types and calls do not identify the same variable.
The product of class counts bounds a fixed context but depends on its variable
multiplicities. [AllSmall](formal/BlockRecover.lean) allows different terms
for different selections. A uniform counting argument must address this.
