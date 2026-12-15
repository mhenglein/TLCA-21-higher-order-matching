# Order six, plan of attack

15 December 2026, issue 6. Starting from the order-five proof at
`4805516`. Same inputs and witness convention. No new restrictions.

1. Reduce the normalized equation to one call with actual arguments
   A. Choose among the successful open bodies with only ground spares
   one with least interpretation in a strictly monotone cost model.
   Each parameter y is priced one unit above the interpretation of
   its closed alternative A⁰. Use natural numbers for ground costs.
   The extra price is a proof device, never used in the algorithm.
2. Show a beta redex anywhere, even under an ignoring lambda or
   copied by re-entry, would give a cheaper witness. Thus the minimal
   body is beta-normal. Eta expansion of this body is unnecessary.
3. Apply the order-five simultaneous support theorem to that very
   body. Replacing all unretained parameters by the alternatives
   preserves the answer. Any replaced site would strictly reduce
   price, even when that replacement is a large redex. Therefore
   every use of an argument lies at one of at most H depths, with H
   the number of heads in the target.
4. In the beta-normal witness a parameter has order at most five.
   Its argument opens a block of locals of order at most three.
   Below local heads one opens only ground variables. Charge for
   blocks at retained depths and the initial parameters. Apply the
   existing raw finite search and the proof for the neutral path.
5. Check the gap at seven with a local head of order four. Test
   nested duplication and erasure, parameter capture, spare symbols
   and both occurrence tests. Separate the ordinary reasoning, finite
   tests, Lean, replay and second kernel. Only claim a result once
   the minimality, cost and bound proofs have been checked.
