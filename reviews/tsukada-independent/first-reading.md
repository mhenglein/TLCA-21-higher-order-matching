# First reconstruction and tests to make

Written before opening Lean bodies, the project transfer or prior reviews.
Base `2383660b3492d17202fb7bb29f25ed88eeb00b0e`. Issue #3 was used to
check ownership and locate the paper. These are expectations to test.

* [Urzyczyn, problem 21](https://tlca.di.unito.it/opltlca/opltlcasu28.html)
  asks about arbitrary atomic types. The [print version](https://tlca.di.unito.it/opltlca/problem21.pdf)
  has SHA-256 `27b823021ea589b60280306db182ff62b6bfb560829be4825c6c56934edcd638`.
  The historical one-atom premise is separate from the question. The retraction
  problem is a special case. Hardness of the general case cannot settle it.
* [Tsukada v1](https://hexagonmath.org/pdf/2612.02069v1)
  has SHA-256 `d7fff913d021211942e5ca4c0c49f25f9b7aea175339f489742f4b2cf5544653`.
  I read Definition 1.5 as asking for **one** closed simply typed term over
  a ground letter a and its unary constructor c, satisfying **all** rows by
  syntactic βη conversion. The two targets are literally a and c(a). An
  empty list of rows is allowed. The order is on the unknown. With ground
  order one and an increment on arrow domains, the selector and slots
  have order two, the callback and reader three and the allocator four.
  Taking at least one allocator gives order five (four counting from zero).
  The arity grows with the alphabet. Fixing the whole type changes the problem.

## What would suffice

1. In binary Post correspondence (PCP), both halves of each tile and the
   chosen list of indices must be nonempty. Indices may repeat. The table
   itself may be empty. Prefix each bit by a separator. For a solution,
   put the common separated word first as source letters, then concatenate
   whole tile blocks in physical order. Visit each source and its two
   matching offsets in turn. Conversely, the first visit must be a source.
   Local transitions preclude earlier tile positions and ending at a source.
   They force a source prefix and at least one whole block. Each source needs
   an offset on each track before every physically later source in visit
   order. This forces source order too. Include the unbounded last interval.
   Track order makes each interval contiguous on that track. Excluding
   other letters makes it monochrome. Adjacent separated letters differ,
   even across joins, so each such segment is a singleton. Erase separators
   and recover the **same** nonempty tile sequence. Check the empty table
   against the transition with forbidden end.
2. Translate this two-order constraint system into tests on a term with
   a root selector, one allocator per label and a final reader. An encoding
   nests allocator callbacks in physical order. It composes their unary
   slots in two physical and two visit lists. Re-entering a callback can
   distinguish before, here and after. Verify first visit, physical next
   (including the end flag), preserved order, gap existence and gap
   exclusion against the exact cutoff. Verify both directions on encodings.
3. For an arbitrary solver, two tests should expose the outer calls and
   reader, nine should isolate four paths with common support and sixteen
   should enforce state forwarding. Inactive calls need justification even
   when the allocator uses its callback more than once. On the restricted
   inputs, first occurrences suffice since the slots pass or return a
   constant. This fails for successor on arbitrary naturals. Five final
   tests should enforce nonemptiness and the required orders. Extract one
   structure before quantifying over the query rows. Agreement there is
   enough. Syntactic uniqueness or agreement on all inputs would need more.
4. Check actual computation from a diagonal problem through binary PCP to
   a concrete printed instance. An iff on abstract objects alone gives no
   machine lower bound. Check what halting and answering mean on and off
   the image, whether a decoder or a promise is needed and which model
   simulations are internal. Check both the script-to-paper and
   formula-to-term boundaries (§6.3).
5. Separately, one equation can bind a fresh selector and feed it all
   results. Project each coordinate to recover the rows. Ground packing
   with a rigid binary constructor instead needs cancellation and removal
   of extra constants from arbitrary witnesses. Empty rows need special
   care if the unknown must occur. Establish which bridge the project uses.
   Check the effect of extra atoms on solutions and whether the bridge
   includes an effective encoding. Keep §5 corollaries separate.

## Falsification checklist

* Try an empty table, malformed tiles or out-of-range indices, a one-tile
  match, unequal and repeated letters, nontrivial joins and reversed visits.
  For t tiles and d separated characters expect m = 3 + d, arity m + 2,
  42 + d - t rows and exactly one zero. The paper's (0,01),(10,0)
  should admit [0,1], with 17 arguments and 52 rows.
* Try different witnesses per row, an unused unknown, a captured free
  variable, an invalid η contraction, and semantic equality without
  conversion. Check actual binders, constants, normal forms and hypotheses.
* Trace dependencies from the reduction, literal display and machine roots.
  Check hidden assumptions, placeholder axioms, opaque declarations and
  native shortcuts. Use independently verified sources, an empty build
  directory and kernel replay. Report finite tests separately.
