# Can a single call fool the calibration?

**No.** This is an ordinary argument for a restricted family of terms. It
uses the [printed equations, pp. 23-26 and 30-40](https://hexagonmath.org/pdf/2612.02069v1#page=23)
and standard simply typed lambda calculus. It is a specialization and
cross-check of the ideas behind Lemmas 3.8-3.9. It uses no PCP hardness
result, decoder, bound on term size or enumeration of selector expressions.

Take the following shape, writing the four channels in order O,V,U,R.

```
λd A₀ … Aₘ₋₁ read.
  Aᵢ K (λs fO fV fU fR. read H WO WV WU WR)
```

There is just one outer allocation before the reader. K is any well-typed
state expression in the initial context. H and each W may use all variables
in their scope, including the allocators, reader, state s and slots f.
They can have their own nested calls. Work in beta-normal, eta-long form.
Thus each W is a lambda on a fresh ground variable z. All constants are
from the paper's signature a,c. The claim is for systems generated from
a PCP table, including the empty one.

## First force four nonempty slot words

Use ground values 0,1,2 for a, c(a), c(c(a)), and so on. This is exact
on closed ground terms because their beta-normal forms are unary numerals.

1. **Single path.** In row 3, the scrub reader adds 1, so the composition
   WO(WV(WU(WR(0)))) must give 0. In row 4, WO(1) must give 1, with
   only O-slots passing. Follow the ground head in WO's body under both
   tests. A constructor c or reader would give a positive value in scrub.
   A constant a, state, or non-O slot would give 0 in row 4. An O-slot
   passes its argument unchanged in both tests. An allocator invokes its
   callback with zero state and a new tuple of slots with the same rules.
   In the long form its callback body is a proper subterm. Thus the path
   consists of O-slot applications and nested allocations, ending at z.
   There is no other ground binder on this path. In scrub WO is the
   identity. Strip it and repeat with rows 5, 6, 7 for V, U, R respectively.

2. **No inner slots.** Fix any channel X and its successor Y in the ring
   O,V,U,R,O. Consider the ring test (rows 8-11) with reader Y(X(b)).
   Compare its actual b = 1 with the control b = 0. If WX uses a locally
   allocated X-slot, pick the deepest such allocation on its path.
   Calls deeper down can be dropped because their bound variables are
   unused along the path. All state inputs are ignored by these allocators.
   With earlier slots fixed, let P be the composition before the first
   use of this local slot within that callback. When called, the slot
   restarts its own callback with X set to constant 0 and Y holding the
   supplied argument. Only X-slots occur in WX. This restart therefore
   returns P(0) regardless of the argument. The original callback returns
   P(P(0)), independent of z. This independence propagates outwards.
   At an enclosing allocation the two callback functions agree for **all**
   supplied slots, so the allocation also agrees. At the outer reader
   WY sees identical inputs in both runs for any fixed outer slots. The
   reader's state input is ignored. Hence even the outer callback, as a
   function, agrees, and so does the answer. But with b = 0 there is no
   remaining c on the computation path, so the answer is 0. This
   contradicts the ring test. The argument applies to every channel.

   Now each WX acts as a finite repetition of its own outer slot on z on
   every test here. Nested allocations whose slots are unused can be
   skipped because each allocator calls its callback at the head and the
   callback's result is independent of the arguments of that call.

3. **Nonempty.** Row 28 forces at least one O-slot. If X is nonempty
   and Y empty, the ring restart above sets the only X-slot to constant
   0, and the empty Y cannot rescue it. The ring test fails. Thus all
   four slots occur at least once. By row 33 the single label i is a
   source, since its first V-slot must report 1.

## Then try arbitrary state expressions

The rows used from here on forward the state to the callback. Represent
each allocator symbolically by

```
λk b. b k (FᵢO k b) (FᵢV k b) (FᵢU k b) (FᵢR k b).
```

The fresh F symbols may depend on the whole callback. They can later be
instantiated to the actual slot terms of each row. This avoids assuming
that a callback is invoked just once. Normalize K and H in this syntax
applied to three fresh ground variables p₀,p₁,p₂. First leave s free in H.
Also consider the full tree after substituting K for s and normalizing.

In rows 12-20 all F symbols and outer slots give 0. Follow the q-th branch
of d at every d-node of the full tree, for each q = 0,1,2.

* The rm test puts 0 in all arguments and adds 1 outside. A c or reader
  head would give an extra positive contribution, so neither can end the
  path.
* The mark test puts 1 in argument q alone. A zero, slot, F head or any
  other argument would fail. The path must end at p_q.
* In hm the same path starts with zero arguments and adds 1 per d-node.
  The answer must be 1. Thus it contains exactly one d.

These exhaust the ground heads. Every immediate child of the full tree
is therefore its corresponding variable, so the full tree is d p₀ p₁ p₂.

Could substitution have hidden a different H? K cannot be a projection
p_j. Otherwise a wrap(q,1) test with q different from j would supply the
constant 0 on O, contradicting nonemptiness and the required answer 1.
For this argument K is its symbolic normal form, valid for any forwarding
test. Now substituting K for s cannot turn a nonvariable ground head into
a ground variable. In particular, when applying K to its three children,
substituting for the ground p's creates no new beta redex. So if H's
root is d, its children must already be p₀,p₁,p₂. If the root is s,
K must have root d with three variable children. Otherwise a nonvariable
child would survive in the full tree. Each child must be the corresponding
p_q, since a wrong choice at q fails wrap(q,1). Then H's children must
again already be p₀,p₁,p₂. No other root can yield the full tree.

## Both choices lose

* H = d. Row 27 restarts the callback on O with O zeroed and switches
  the supplied state to branch 1. The reader still takes branch 0, so
  the restart returns 1. The ordinary O-slot is constant 1. Repeating
  this slot still gives 1, and the reader adds 1 outside. The result
  is 2 instead of 1.
* H = s and K = d. Row 34 is the source successor test with the end
  forbidden. On V, the only site restarts the callback in state 1 with
  O passing. That branch reads O(0) = 0 regardless of the saved value.
  The ordinary V-slot is therefore constant 0. The result is 0 instead
  of 1.

There is no one-call solution. With no outer call at all and the reader
at the head, the same path and inner-slot arguments leave no O-slot,
so row 28 fails. For two or more outer calls there are more state sources
and more slots to compare. This argument alone says nothing about their
joint behaviour. See [the full audit](README.md#two-orders-and-matching).
