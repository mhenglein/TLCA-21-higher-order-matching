# Work plan for issue 5

The first route led to a [closed-register obstruction](README.md).
The [second route](open_route.md) led to the [order-five proof](result.md).

Base [2383660](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/2383660b3492d17202fb7bb29f25ed88eeb00b0e).
Scope is the independent queue construction and its own controller diagonal.

1. Recover the orders and the C216/C217 bypass. Recheck the dead board
   before trying to change the tests. Check the stale-answer square.
2. Change the observable interface. Try counters for tags and try a
   backwards word of read references cut at an earlier write. Check for
   multiplicity, stale references and missing words before claiming FIFO.
3. For a score-independent obstruction, leave the score arbitrary. Mark
   the binders that receive closed independent tags in a positive witness.
   Expand these calls symbolically, without inspecting the tags. Replace
   repeat visits in each low-order tag by first visits. Test whether a
   successful numeral two ever needs repeat visits at two different sites.
4. If at most one site matters, branch on the observable part when a tag
   arrives. Search terms with a bounded set of names in a finite model.
   To contradict the local controller diagonal the search must accept only
   genuine substitutions and include a solution whenever a positive plan
   exists. It need not reconstruct the plan.
5. Check the exact hypotheses on the order-seven printer and seek a
   counterexample at either boundary. Separate the ordinary proof from
   bounded controls and any checked sublemmas. Do not assume a grammar
   restriction on arbitrary solutions.
