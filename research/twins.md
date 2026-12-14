# Reentry through callbacks with two unary inputs

**Lean result.** Four fixed static trials form one [ordered group](trace-cuts.md). For every positive n a long answer passes them and contains n nested calls to the two-callback signal of [Choice](choices.md). At **every** one of these sites replacing the call by a program using only its two children and independent selection gates fails. This still holds if all the other sites can change at the same time through the closed interface below.

The enclosing calls matter. [A short answer](../formal/TwinGroup.lean) uses no function binders in its open body and has live width at most two. [Two tests of an enclosing parameter](../formal/TwinRebuild.lean) even reconstruct the supplies on every argument. The example rules out a local proof strategy for extending the [width bound](callback-width.md). It gives no growing lower bound on minimum width. **Unrestricted termination is open.**

## One fixed suite

Take D = o → o, R = D → o, K = D → D → o and J = K → K → o. Let I be identity, K_z the constant function returning z and d a spare. Use distinct external names F : D and x : o. In the following formulas write H_c(u) = c(K_u,I). A term can offer c_h(r,s) = h(r d), making H_{c_h} = h.

```text
C(c,M) = M I (λz. M H_c K_z)
P(c,M) = M H_c I
Q(c,M) = M I H_c

Y k l = k (λx. l (λz. x))
Z k l = k (λx. l (λz. k I))
```

The [parameters](../formal/TwinInput.lean) are C, V : J, y : R → R → o, s : D → D → D, F and x. The maximum order among them is four. C, F and x have the same supplies in every trial. The remaining supplies and targets are

| Trial | V | y | s | Target |
| --- | --- | --- | --- | --- |
| Order | C | Y | first | F x |
| Count | P | Y | first | F x |
| Other | Q | Z | second | F x |
| Blind | always d | always d | always d | d |

The blind trial supplies a least bit interpretation at every parameter. Thus [no gate selecting on the whole suite can split it](../formal/TwinGroup.lean). Only the first three trials are needed for the obstruction.

## The restricted edits

Choose a closed term t of type `(R → R → o) → R → R → o` at each site. It can use the ordinary constants. It receives just y and its two children. Use one list of such choices on all trials. For a list ts define

```text
L_t(h,X)     = V(c_h, λp q. t y (λk. s p k (k X)) (λr. q (r d)))
B_[](h,x)    = h x
B_{t:ts}(h,x) = C(c_h, λp q. L_t(p,B_ts(q,x)))
```

Use B at F and x. In the original all choices are `λy k l. y k l`. Equivalently, write y directly as the head. On the first three trials L then returns h X. The outer C takes a child p(q x) to h x. On the blind trial a nonempty list gives d. [Lean proves](../formal/TwinLong.lean) that the direct form is long with maximum function binder depth 5n in its open body. The path to the recursive call goes through the first child of y at every step.

A restricted replacement at a site is any t satisfying [Choice.ThroughGates](../formal/ChoiceGates.lean). On the two observations there, its outputs must agree with one postprocessor over the two children and any number of independent selection gates. The gates may inspect y and the children. The definition needs only agreement on those two observations, at the specified readback level. [Twin.any_site](../formal/TwinObstruction.lean) rules out even **one** such t in a successful list. The other t's are arbitrary closed terms of the indicated type. Access to V or other enclosing variables by a replacement is outside this claim.

## Why every site is forced

[Read a word](../formal/TwinWord.lean) in p,q by running t on the two children with p and q interpreted by prepending distinct letters. Record a bit for whether the word ends at X. All constants give the empty word with the bit off. On the first two trials this is the same word. On the third trial the first child is λk. k(k X), so only q can appear. A [logical relation](../formal/TwinRel.lean) permits replacing the two letter operations by arbitrary unary maps, including resets.

Let a count the initial p's and b count all q's in one word. If b is positive, the inner M in C returns h iterated a times on z, because the first q resets to z. The outer M ignores p and uses this unary operation b times. When b is zero the outer M applies no operations. Thus the [three exponents](../formal/TwinTest.lean) at a site are

* a times b on the first word
* the total number of p's on that same word
* the number of q's on the other word.

The enclosing C [multiplies exponents](../formal/TwinProduct.lean) since a live site and its tail give a child of the form pᵏ(qᵘ x). A lost endpoint cannot be restored. Interpret F by prepending one letter and x by the empty word with its bit on. Equality to F x forces an endpoint at X and every individual exponent to be one. Therefore the first word is exactly p q and the other word is exactly q. [Reading back](../formal/TwinMatch.lean) at the two observations of Choice gives f(g x) and g x. This is exactly the pair requiring more than independent selections. [The typed tests](../formal/TwinTrials.lean) connect conversion of the actual substituted terms to the word argument.

## Consequences for the scan

[Both choices of distinguished child](../formal/TwinScan.lean) in the first-visit program use the four gate masks of y. Both satisfy the restricted interface. For the first choice the Other trial sees two q's, and for the second the Count trial sees two p's. [Twin.both_rows](../formal/TwinTwo.lean) proves that the sum of the lengths of the two exception lists for individual edits is at least n, even if the choice of child varies from site to site. Every target still has at most one application. There is no finite payment per output covering these descendant edits under the extra reentry. The earlier result for parameters taking only callbacks of type R has no such enclosing C.

## Leaving the enclosing calls free

The answer s F F x alone works. There is also a uniform way to rebuild every column. Ask V two questions with ground arguments u,v.

```text
g_P(u,v) = V(λr t. u, λp q. p v)
g_Q(u,v) = V(λr t. u, λp q. q v)
```

The outputs in table order are (v,u,v,d) and (v,v,u,d). Rebuild V(c,M) as g_P(P(c,M),g_Q(Q(c,M),C(c,M))). Rebuild y by choosing Z or Y pointwise with g_Q, and s by choosing the second or first argument pointwise with g_Q. C is fixed. [Lean checks](../formal/TwinRebuild.lean) conversion on all four trials after the two substitutions for arbitrary terms. The low context has just the two binary operators, F and x. These tests of V can distinguish the active trials because they also have the freedom to return a rigid result on the blind trial.

[An independent evaluator](twins.py) checks 312 cases with lists of length one to three, each using the original call or either scan at each site. It compares direct evaluation under original and reconstructed supplies with the expected output for every list and row.

**Next question.** Can tests of enclosing parameters that select ground arguments on only some trials be used for a general reduction? On the remaining trials they can give a rigid head. A reduction must preserve all the arguments under that head as well.
