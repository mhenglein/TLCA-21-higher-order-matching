# A finite test for serial answers after adding ordered parameters

22 December 2026. Ordinary proof for [fixed functional target J](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9). Line numbers prefixed by J refer to the [source at 58bf793](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex). The [OC fragments](../provisional-2026-12-21/README.md) are preserved in that directory. The [two-slot proof](../ordered_review.md) also has a direct argument using the sites of calls.

A common ground body can use the arguments of an earlier call inside a later one. A serial body gives up that access. For which request lists is a serial body enough whenever any body succeeds, even after adding further ordered parameters? Section 3 gives an exact finite test. Failure constructs a list with a solution and no serial solution. Section 4 separates the test from two simpler sufficient conditions. Section 5 gives sharp bounds on the depth of serial bodies.

**Scope.** We use finite prepared lists consisting entirely of before requests, with a spare ground variable and increasing shifts. The original globals have order at most four. The extra ones have order at most three, or at most four under an additional ordering requirement specified in section 3. Order is counted with $o$ at one. Enlarging a list means adding leading parameters with a supplied value in each request. We do not show every enlarged list arises from a matching equation. Lists mixing before and inside requests, the closed-solution convention without a spare, and the general order-five problem are outside this result. Tsukada has priority for general order-five undecidability.

## 1. Open a profile once

Use J 264-384 and 623-635. In the simply typed calculus over one atom $o$, a before hit over $b,g$ is $\omega=g(\lambda z.z)$. An inside hit with a further fresh $p$ is $p$. Write $I=\lambda z.z$. Here $b,p:o$ and $g:(o\to o)\to o$. Compare on all **denotable** closing arguments by preservation of hits, inside alone for $\le_1$, at both levels for $\le_0$. Comparisons respect substitution under binders by J 336-364. Erase $g$ to $\lambda f.b$ to obtain the shift of a before term. This decreases it before and preserves it inside. Dark terms use only $b$.

Write $B_s=o^s\to o$. At this type the observational classes are projections, the miss $D_s=K_s b$ and a constant hit, where $K_s$ ignores $s$ arguments. Before, the hit $H_s=K_s\omega$ shifts to a miss, projections persist, and $D_s$ is least. At $s=0$ there is no projection. A quiet tuple uses only projections and misses. Extension keeps all existing projections.

A global head $u$ takes finitely many callbacks $C_k=B_{s_1}\to\cdots\to B_{s_a}\to o$, with separate slot lists, possibly empty. Normalize in long form, taking all binders fresh. Normalize each supplied callback with its own slots free. Prune a repeated slot on a path by taking its earlier direction, including across guards. A constant never reaches the repetition and a projection keeps its direction. Before, cut each whole $g$ application and each $b$ to a hole. Inside, erase $g$ first and cut $p,b$. The resulting tuple $T$ of reduced slot trees is the **profile**. A nullary slot stops with no hole. Put $D(T)=T[b]$. For dark trees inside inclusion is exactly filling holes by trees. At a slot root put the constant $p$ there and misses elsewhere to force the same root, then fix each projection and recurse. The converse follows by monotonicity. Thus a before profile is determined by the shift.

**Profile lemma.** For a fixed head and profile there are exactly three possibilities.

1. No filling of this profile succeeds.
2. All succeed, already on $D(T)$.
3. One component $k$, hole $v$ and canonical quiet tuple $\xi$ reaching $v$ give
   $u(F)$ hits iff $F_k(\xi)$ hits for every $F$ of this profile.

In case 3 the right side still suffices for arbitrary $N$ in place of $F$ if $D(T)\le N$ at the current level. Before, inside inclusion suffices here at the **callback types** by J 662-678. Indeed in a before hit of the dark base, replace each constant $\omega$ in the slot assignments by $p$. The dark application must return $p$ rather than $b$. Transfer inside and substitute $\omega$ back for $p$. Each successful case has a least successful tuple $G$ of the profile in the observational order.

*Proof.* As in J 28488-28504 insert at each hole a separate fresh $R_{k,v}$ applied to exactly the unused slots in order. Call the result $P[R]$. Recover each filling by simultaneous substitution of the removed terms abstracted over those slots. Pruning removed earlier slots on this path. Freshen binders in every copy. Before, each filling body has head $b$ or $g$, inside it is $b$ or $p$.

Normalize $u(P[R])$ with the names free. A head $b$ fails and an inside $p$ succeeds. Before, $g(\lambda z.W)$ succeeds exactly if $W$ is already $z$. A head $b,g$ or $R$ in $W$ cannot expose $z$ on these fillings. The remaining head $R_{k,v}(V)$ determines the path projections. Inside set all other slots to misses. Before, inspect each unused argument $\lambda z_1\ldots z_s.W$. Use projection $j$ if $W=z_j$, otherwise a miss. Indeed the remaining heads $b,g,R$ all give misses **on shift** after filling, even at arity zero. The selected filling is $b$ or tests its arguments only under its own guard. Hence precisely $F_k(\xi)$ decides the hit. Constant hit and miss fillings realize both outcomes.

In case 2 take $G=D(T)$. In case 3 change just $v$ in $D(T)$ to $p$ inside. Before, put there a guard $g(\lambda z.W)$ testing every off-path projection of $\xi$. Start at $z$ and wrap once per prescribed slot with the current expression in the prescribed arm and $b$ elsewhere. A constant there shifts to a miss. Every new hit beyond $D(T)$ therefore uses arguments extending $\xi$, since a constant hit earlier on the path would already hit the base. Before there are no new shifted hits. Thus $D(T)\le N$ and a hit at $N_k(\xi)$ give $G\le N$. Monotonicity proves sufficiency. Every successful tuple in this profile dominates $G$ by erasure and exactness. This proves leastness.

For a dark head case 2 is impossible. Say $e$ **passes** $T$ if $e(T[p])$ hits inside. For dark before $e$ this is exactly case 3. Pinning only one named leaf detects the selected leaf. For any before $u$ with erasure $e$, erasing in the open result preserves a hole head and its variable projections, and turns a leading guard into $b$. Thus on a success, either $e$ passes with exactly the same canonical data, or $u(D(T))$ hits. This recovers `oc2.tex` 1-125.

The lemma also gives the sparse menu of J 704-799. Require one inside stop per slot node of $D(T)$, projecting to the node, putting constant $p$ there and misses elsewhere. These force every inside positive of the base by its first constant hit, also at nullary nodes. Add the one quiet test in case 3. Apply sufficiency to the replacement itself, including any existing $p$ leaves. This does not replace the global source choice of J 637-647. See also J 44940-44956.

## 2. Scope of projection inclusion

For dark before heads $e\le_1 e'$ let $e$ pass $T$ with $(k,v,\xi)$. Suppose $T'$ extends $T$ and $T'_k(\xi)$ reaches a hole $w$. Then $e'$ passes $T'$ at $(k,w)$ and its canonical tuple agrees wherever both project. With $e\le_0 e'$ it **extends** $\xi$.

Indeed set just $w$ to $\omega$. Sufficiency gives a before hit of $e$. Substitute $g:=\lambda f.p$ and transfer inside to identify the leaf. For an old projection off the new path, instead put there the guard checking that one direction and substitute $g:=\lambda f.f\,p$. The inside test now applies this slot with $p$ in that arm only. A different literal projection in the open result for $e'$ would return $b$. A hole-headed argument could itself change on this test, so a projection can disappear. With before order transfer the actual guard checking **all** old off-path projections. Exactness forces retention of each. Conversely inside order and canonical inclusion on every fixed passing profile imply before order on dark heads by exactness and monotonicity. J 680-699 shows why inside order alone fails.

**Correction for arbitrary tests.** At a dark head let $F$ meet a sufficient quiet test $\delta$ with any shifted positives, or require sufficiency just for replacements of this profile as in J 1485-1502. A quiet success reaches a guard. Replace only that leaf in the base by the guard checking all off-path projections of $\delta$. It still meets the requirements. Exactness forces the same component and leaf and $\delta\le\xi$. Conversely $\xi$ works with all shifted positives. On the given $F$ the successful path to the guard and then to its bound variable cannot cross a miss, so extending $\delta$ to $\xi$ keeps both endpoints. For an enclosing expression use the dark head $\lambda Z.E(\bar a,Z)$. This gives J 1093-1143 and the common leaf and compatible directions of J 1504-1566. It gives **no** forward inclusion between arbitrary met tests.

For the counterexample take binary slots, projections $L,R$, $D=D_2$, $H=H_2$, and write applications to slot tuples with commas.

```text
a₁(c) = c(L, K₂(g(λp.c(R,K₂p))))
a₂(c) = c(L, H)                         e(c) = c(L,D) for both erasures
F(Y)  = λx y. Y(λr s. r (s b b) (x (s b b) b))
M(Y)  = Y(F(Y))                         E(Y,Z) = Y Z
```

Reduction gives $F(a_1)=\lambda x y.g(\lambda p.x\,p\,b)$ and $F(a_2)=\lambda x y.\omega$. Both $M$ trials hit. The trimmed met tests are $(L,D)$ and $(D,D)$. On every before $Z$ either test suffices for $E(e,Z)=Z(L,D)$ by monotonicity. Yet the second drops $L$ even with identical erasures. The one-hole open result is $R_v(L,D)$ both times. **Store canonical tuples. Enlarge an assignment to preserve an actual hit. Enlarging the input in a sufficient requirement may invalidate it.** For example $Z=\lambda x y.g(\lambda p.x\,p\,b)$ hits at $(L,D)$ and fails at $(D,D)$.

## 3. An exact test with additional globals

A row supplies each global $Y$ with a before term $u_{i,Y}$. Its erasure is $e_{i,Y}$. Assume the shifts increase weakly for **every** column in one row order. An answer is any common ground body over the globals and $b$. A serial call applies a global to a tuple of probes, namely profiles with distinct fresh ground names at the holes. Insert fresh serial answers there without access to this call's slots. Stop at $b$. Cost is maximum call depth. No productivity assumption is needed.

An open probe returns a named hole, an unconditional hit, or an unconditional miss. This follows by the same head argument as in section 1 with ground names. If a row returns a name every later row returns that same name by testing just it with $p$ inside. A **step** hits a nonempty prefix and passes the rest to a name. Thus a successful serial body on a nonempty list has a step, possibly after removing all-pass calls. In the probed column, two rows with equal shift cannot be separated by a step. An unconditional hit erases to a miss, while a pass still returns its name. Testing that name by $p$ distinguishes the two erasures. Compare `oc1.tex` 41-63.

**Test.** On each nonempty suffix having no step in any original column, take each global $Y$ separately. Relabel this suffix $1,\ldots,n$ and suppress $Y$. Take every chain $T_1\subseteq\cdots\subseteq T_n$ under profile extension such that each $u_i$ has some success at $T_i$. This last condition is local, with no common body required. The first erasure must pass its profile. Otherwise take the probe at the first passing row, or the last profile if none passes. Earlier hits on the bases persist by extension and every row from the first pass onwards passes this fixed probe, giving a step.

Start with the selected component $k$ and $\rho=\xi_1$ from the first pass. At each subsequent row follow $T_{i,k}$ on $\rho$.

* On reaching a slot where $\rho$ misses, accept this chain immediately.
* On reaching a hole $w$, require passage by $e_i$ at $(k,w)$ with canonical tuple $\xi_i$ agreeing with $\rho$ on every common projection. On failure reject. Otherwise put $\rho:=\rho\cup\xi_i$, keeping all projections of either, and continue.

Accept at the end. Require all these scans to accept. This test is finite because a path uses each slot at most once and all profile decisions are open normalizations.

It is essential to retain the canonical tuple just defined. Among quiet requirements sufficient for success and met by the least successful tuple, every projection of $\xi$ is forced by its path or its guard. By section 2 no other projection can be required. Sufficient tests met merely by some other successful body can be smaller, as in the two-row example.

**Theorem.** The test is equivalent to the following property. For every enlargement by finitely many globals of order at most three whose shifts increase in the given order, solvability implies serial solvability. This includes adding none. Equivalently one may allow added globals of order at most four whose erasures increase under $\le_0$. Whenever the test holds, the serial cost in a solvable enlargement is at most the number $r$ of distinct joint shifts there.

*Local equivalence.* On a chain with a first pass, call an assignment of slot values admissible if in each slot column the shifts increase and there is either an actual before miss somewhere or the same projection everywhere. The following three conditions are equivalent.

1. The scan accepts the chain.
2. There are a component $k$ and admissible assignments $A_i$ independent of the fillings such that $F_{i,k}(A_i)$ hits for **every** choice of successful callback tuples $F_i$ with the specified profiles.
3. Such a component and admissible assignments exist for the least successful tuples $G_i$ of section 1.

To pass from 1 to 2 assign the first canonical tuple, then each updated union. The component hits by exactness followed by monotonicity on the actual callback. When a missing slot is reached, give it $H_s$ on this and every later row, leaving other entries unchanged. The same path persists in every later tree, prior to any guard, even when $s=0$. Repetitions pruned earlier take their prescribed directions. This gives a hit and leaves the shift of this slot a miss. Each initially projecting column is constant and each other column has its initial before miss.

Condition 2 implies 3 by taking the least tuples. For 3 implies 1, use these least tuples. In the first row a hit of any proposed common component cannot come from an $H_s$ slot. The preceding projections would persist by ordered shifts, and the path to this slot would persist by tree extension. Every row would then reach that slot. A miss there would lose the row, so the column would have to be a unanimous projection. Its first entry is a constant hit, a contradiction. The hit must therefore be at the inserted guard in component $k$, forcing every projection of $\xi_1$. Inductively all stored projections must persist. If they reach a hole on the next row, no slot on that path can become a constant hit. The only possible hit is the inserted guard there. This forces exactly the passage and compatibility required by the scan and forces every projection of the union. Thus rejection precludes such assignments even for the least tuples.

*From the test to a step.* Fix an allowed enlargement and a nonempty suffix with no step in any original or added column. We claim that no long ground body succeeds throughout the suffix, even in the presence of older local slot columns satisfying the invariant of admissibility. Induct on the size of the written body.

* The spare $b$ misses.
* A local head must avoid a before miss in every row. It is therefore a unanimous projection and the indicated child is a smaller successful body. A nullary local has no such projection.
* For a global head the actual callback profiles increase by substitution on shifts, including the older columns. The erasures of the callbacks are dark trees. The first erasure of the head passes its profile, since otherwise the first passing profile or the last profile would give a step by the argument above. For an original head the scan accepts by hypothesis. For an added head the erasures increase under $\le_0$, using J 662-678 for every order-three or lower head. Section 2 then ensures acceptance. At each transition reaching a hole, the next tuple extends the entire union so far. The local equivalence now selects one common written callback. Its body succeeds with additional local columns satisfying the same invariant. It is strictly smaller, contradicting induction.

Start with no older columns. This argument allows arbitrary copying, nesting and interleaving. Each solvable nonempty suffix has a step. Reuse the original solution on the passing suffix and iterate. Since each shift is increasing, a joint shift class is an interval. Each step removes at least one full joint shift class, giving the bound $r$. The empty list costs zero.

*From a failed scan to an obstruction.* Keep the given columns. For the offending suffix and global $Y$, add one global $B_j:C_j$ for each callback, supplied with $G_{i,j}$ on that suffix and constant miss earlier. Their shifts increase since their erasures are the corresponding trees. Add $Z:o\to o$, constantly $\omega$ earlier and identity on the suffix. Then
\[
                  Z(Y\,B_1\cdots B_t)
\]
solves the enlarged list. On the suffix no old column has a step and $Z$ only passes. The added columns even have erasures ordered before by J 662-678. A serial probe for $B_j$ gives each slot of type $B_s$ either a projection or a constant ground hole, since its own $s$ arguments are nullary slots. If useful, assign each such hole $b$ on the hit prefix and $\omega$ on the passing suffix. These assignments satisfy the invariant and make $G_{i,j}$ hit throughout, contradicting local necessity. Thus the suffix has no serial solution. Any serial body for the enlargement would restrict to a serial body on that suffix. This also covers a suffix starting within an old joint shift class, since the added columns may distinguish those rows.

The same proof gives a test on **one erased column alone**, uniform over all its before lifts and all ordered lower-order additions. Check every suffix and every increasing profile chain with a first pass, without either filter on actual hits or steps. Sufficiency follows above. For a rejecting chain take the dark $e_i$ itself on passing rows. On each nonpassing row replace every $b$ in $e_i$ by $\omega$. Indeed $e_i$ on the probe with named holes returns $b$, which can come only from the head, so the modified term hits on the base and erases back to $e_i$. Use the given dark terms earlier. The first suffix row is dark, ruling out a step from this column. The construction above now applies. This equivalence concerns universal extension. A failed scan alone does not disprove seriality for an isolated, unaugmented list. For instance, the A column alone in section 4 fails the scan yet is unsolvable. Its dark first row cannot produce a before hit on any body built from the spare and this global. The implication from solvability to serial solvability thus holds vacuously there.

## 4. Where the boundary moves

**A simple sufficient condition.** In each column and at each *fixed* profile, require the passing rows of every nonempty proper prefix, if any, to have a greatest canonical tuple among them. They select one component and leaf by inside order. The stronger order on erasures in OC1, namely increase under $\le_0$, implies the condition by section 2. So does inside order alone if each callback has at most one slot of positive arity, by compatibility.

Indeed during a scan keep $\rho$ below the canonical tuple of some passing row in the ambient prefix at the current profile. This is true initially. If $\rho$ reaches a hole on the next profile, the bounding tuple reaches it too. By section 2 with the **same head** it lifts to a canonical tuple there extending itself. By inside order the new row passes there with compatible directions. The prefix maximum at this new profile dominates both tuples and hence the updated union. No bound is needed after the last row. Always use the original prefixes, even when solving a suffix. One may even allow the bound for prefix $i$ to be attained by row $i+1$, since that head is still below or equal to the next head inside.

**Strictly more lists pass the uniform scan.** With two binary slots take the three dark heads

    c(L,D),       c(K₂(c(L,D)),R),       c(L,R).

The first two increase inside as for A below. The third dominates the second. At an $x$ root it enlarges the inner evaluation $c(L,D)$ to $c(L,R)$. At a $y$ root the right branch is taken in both. If this branch uses $x$, the old value of $x$ is constant at $c(L,D)$, which misses because the original root is $y$. Otherwise the branch is unchanged. The one-hole profile has first two tuples $(L,D)$ and $(D,R)$, with no greatest among them. Yet the scan accepts on every suffix. A transition from a single stored tuple cannot reject. When it reaches a hole on an extension, the old row itself still passes there with the same directions, and section 2 gives the new pass and compatibility. At the only possible third step the stored projections agree with $(L,R)$. Indeed the first two rows only ever project left at $x$ or right at $y$, by their displayed definitions. If a hole is reached, the last head therefore passes there with those directions. A separate enumeration checks all 69 chains with a first pass. This separates the test from the condition requiring the greatest tuple **within** the prefix.

**The prefix condition is strictly weaker than OC1, even with guards.** For every $m\ge3$ take one productive supply with $m$ binary slots and $m$ rows. Let $d_j$ be the vector with $L$ at $j$ and $D$ elsewhere. Write $c[v]$ for application to a vector. Set
\[
 e_1(c)=c[d_1],\qquad e_i(c)=c[v^i]\quad(i\ge2),\qquad
 v^i_j=\begin{cases}K_2(c[d_j])&j\le i,\\ D&j>i.\end{cases}
\]
For $i<m$ change outer field $i+1$ to $H$ to make $u_i$. In $e_m$ change the second field of the **inner** $d_1$ to
\[
             K_2\big(g(\lambda p.c[L,R,K_2p,D,\ldots,D])\big)
\]
to make $u_m$. These changes erase as indicated.

At an inside callback rooted at $x_j$ the erased result is $c[d_j]$ for $j\le i$ and a miss otherwise. Constants agree. Thus the shifts increase strictly, witnessed at each new root by $x_j\,p\,b$. Yet the guard-root callback $g(\lambda z.x_1\,z\,b)$ separates $e_1$ from $e_2$ before. At the one-hole profile the canonical tuples are $d_1$ and thereafter all misses. At a nonempty profile rooted at $j$, passage requires and suffices that $j\le i$ and its left child is a hole. All such tuples are $d_j$, directly by open normalization. This proves the prefix condition despite failure of OC1.

Exactly $m$ serial calls are necessary and sufficient. Row 1 can hit at root 2, or at root 1 with left child 2, which loses row 2. For $2\le i<m$ only root $i+1$ can hit row $i$. Root $i+1$ alone hits row $i$ and passes every later row to the left hole. No such root can hit a later row. Finally
\[
                      x_1\,(x_2\,b\,(x_3\,b\,b))\,b
\]
hits row $m$. Replacing $x_3\,b\,b$ there by $\omega$ loses that hit since the guard no longer receives its own pin. This also separates $u_m$ from every flat supply of J 28418-28453. Treat $\omega$ as a ground name above $b$ in the two-point monotone model. The replacement can only increase the callback on monotone slots. A flat application over these two names normalizes to one of them, so cannot lose a hit.

**Inside order alone.** A smaller auxiliary suffices for the obstruction of `oc5.tex` 1-58. Take the following actual columns.

```text
       A(c)                        B(x,y)
1      c(L,D)                      g(λz.x z b)
2      c(K₂(c(L,D)),R)             g(λz.y b z)
3      c(K₂(c(L,H)),R)             x (y b b) b
```

The second erased $A$ extends the first inside, by equality at an $x$ root and a miss of the first at a $y$ root. The third shift equals the second. The $B$ bases increase from two single holes to $x(y\,b\,b)b$. On the first two profiles the canonical tuples for $A$ are $(L,D),(D,R)$. Their union reaches the right child of $y$ in the third profile, but the third erased $A$ misses there. Directly, $A(B)$ hits throughout, $A$ cannot hit row 1 in a serial step, and $B$ forces $L,R$ to return the first two pins, losing row 3. Here $B$ has order three. The two order-four columns of `oc5.tex` 1-58 give a separate single-global obstruction via the packing at lines 60-98.

## 5. Sharp serial bounds

The $r$ bound is sharp with varying globals. Use $q$ unary globals. Column $j$ is constantly $b$ for $i<j$, constantly $\omega$ at $i=j$, and identity for $i>j$. On suffix $i,\ldots,q$ only column $i$ can make progress without losing a row. More generally on an ordered solvable list with a serial answer the longest available hit prefix is optimal at each stage. A serial solution restricts to any sublist. A step leaves a suffix by section 3, since all its passes use the same hole. Taking the longest hit prefix therefore leaves the smallest suffix. Its minimum is no larger than that after any shorter step, and it has a serial solution by restriction. Induct on the residual length. This concerns serial minima only.

Here is a direct count including the productive one-global setting of `oc4.tex` 1-73. Allow $t\ge1$ callbacks each with $m\ge2$ slots of the same arity $s\ge1$. Assume **every** supplied term has a callback root in long normal form. Call such rows productive. Take the internal depths $d_1,\ldots,d_N$ in increasing order in a forest of $t$ complete $s$-ary trees of height $m$. At depth $0\le k<m$ there are $t s^k$ internal nodes. Thus $N=t(s^m-1)/(s-1)$ for $s>1$ and $N=tm$ for $s=1$. Put
\[
                P_i=\prod_{j=1}^i(m-d_j),\qquad C=\sum_{i=1}^N P_i.
\]
For inside-ordered lists of this one productive global admitting serial solutions the exact worst serial minimum at size at most $q$ is $\min(q,C)$ for $m\ge 2$, already attained under OC1. Hence this is also the maximum on solvable lists under the erased-column test. For $t=1,s=2$ this is precisely $\mathcal C_m$ capped by $q$. At $m=1$ the answer is $\min(q,1)$ for all $t,s\ge 1$, even though the displayed formula for $C$ gives $t$.

*Upper bound.* Start with a hole per callback. The erased head initially selects one. Whenever it selects a hole, branch over the unused slots on that path, expanding **only** that hole by the chosen slot. Query the new probe. A miss stops. A passed leaf with no remaining slot ends that branch. The next selected leaf may be anywhere. This procedure determines every inside test. Follow the given callback trees at successive selections. A constant there settles the result, and a slot gives the next expansion. A miss persists under all further fillings by the open normalization with unused slots in section 1.

Under inside increase every passing history persists with its selected leaf. Strict increase adds a nonempty passing history, since the initial selection agrees and equal sets of passing histories on a chain give the same selected leaves at each pass. These decisions determine all inside tests. There are at most $P_i$ histories of length $i$ including terminal misses. Their expanded nodes form a subforest closed under ancestors, so their sorted depths are at least the first $i$ depths above. Splitting unit mass equally at each branch therefore gives each history at least $1/P_i$. Every solvable row has a failed history. Restrict the serial answer to that singleton and take a hitting step. Complete its paths to full depth with all slots and fresh leaf names. The unconditional hit persists, so the erasure returns $b$ there. Following that probe must encounter a nonempty terminal miss, since finishing at a passed leaf would return a name. Thus the count of nonempty passing histories ranges from zero to at most $C-1$, giving $r\le C$.

*Attainment.* Use J 28609-28689 across the forest. Select the shallowest expandable hole, breaking ties in a fixed order, or a fixed remaining leaf when complete. At a selected hole call its callback with the $s$-ary projection to the next path child at each path slot. At each unused slot $j$ put $K_s$ of the prescribed response to expanding there by $j$. A response can call any of the $t$ callbacks, all bound by the supply. Recurse separately for each continuation. Such a call returns the hole on a stop of the probe, otherwise discards the arguments and implements the next response. The construction terminates after at most $N$ expansions. There are exactly $P_i$ histories of length $i$. List histories by length and within a length in rounds of first slots $1,\ldots,m$. Permuting slot names in the first callback preserves the rule, which depends only on addresses. Thus the groups are equal in size. Consecutive histories have different first slots even at a change of length, since $m\ge 2$.

Row $h$ follows the rule at earlier histories, gives $\omega$ at $h$ and $b$ later. Every proper nonempty prefix of a history precedes it. Successive erasures fill a single $b$ with the next response, giving OC1 by monotonicity. On suffix $h,\ldots,C$ a probe whose last question has index larger than $h$ would need to ask both $h$ and $h+1$ to avoid a miss. That is impossible since all questions on the probe have the same first slot. A smaller last index or no question gives no progress. Expand the nodes of $h$ with its indicated slots and leave every other leaf a fresh name. The rule asks the nonempty prefixes of $h$, then $h$ itself, then selects a hole of this probe. It discharges row $h$ only, and every later row passes to that one name. Taking the last $\min(q,C)$ rows proves the lower bound. If $m=1$ the fully expanded probe is unique, so all individually solvable rows hit it with $b$ leaves and the maximum is one for $q>0$. A single row calling a callback with $H_s$ realizes it. The general test of section 3 also covers mixed and nullary slots without requiring this count.

## 6. Review and finite checks

The proof above is ordinary mathematics. It relies on the typed observational facts cited in J. An independent review of the profile lemma, the two directions of the test and the sharp count prompted the explicit local equivalence, the induction with older slots, the distinction between canonical and arbitrary sufficient tests, and the separate boundary at one slot. The original two-slot manuscript and the provisional proofs remain separate. No Lean certificate is claimed for this note.

Run from the parent J directory with Python 3.12 and assertions on. The typed examples import the existing Python evaluator, unchanged since 58bf793. The other checks use the standard library alone.

```sh
S="$PWD/profiles"
set -e
export PYTHONHASHSEED=0
python3.12 -I -B "$S/check_profile.py"
python3.12 -I -B "$S/check_draft.py"
python3.12 -I -B "$S/check_scan.py"
cd "$S"
python3.12 -I -B exact.py 2 400 20261222
python3.12 -I -B exact.py 3 60 20261223
python3.12 -I -B localeq.py 2 64 20261224 24000
python3.12 -I -B prefix_vs_test.py
for m in 3 4; do
  python3.12 -I -B strict.py "$m"
  python3.12 -I -B strict_before.py "$m"
done
python3.12 -I -B attainment.py
```

* `check_profile.py` and `check_draft.py` test the two- and three-row examples, including 197 enclosing callbacks. The draft evaluator also checks the strict family at three slots.
* `check_scan.py` compares the scan with direct enumeration of admissible assignments on four small signatures with 30,624 chains of local data in total, including nullary cases.
* The two `exact.py` runs check the three cases, selected leaves and least successful tuples in 456,000 trials. The other two scripts using `exact.py` initialize it with zero random heads, which prints a zero-count line before their own tests. The local equivalence check uses 1,162 qualifying chains and 4,596 sufficiency tests. The prefix comparison examines 69 chains with a first pass.
* `strict.py` and `strict_before.py` check the profiles and open outcomes separately at three and four slots, with 244 and 238,145 profiles respectively.
* `attainment.py` evaluates nested supplies on all pruned probes for the following signatures. It checks passing order, step sizes and minima.

| Callbacks $t$ | Arity $s$ | Slots $m$ | Probes | Serial minimum |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 9 | 6 |
| 1 | 1 | 2 | 5 | 4 |
| 1 | 1 | 3 | 16 | 15 |
| 2 | 1 | 2 | 25 | 14 |
| 2 | 2 | 2 | 81 | 22 |
| 3 | 1 | 2 | 125 | 38 |
| 1 | 3 | 2 | 17 | 8 |

These are bounded checks. They do not address every arity, every callback or the step from arbitrary bodies in the theorem. A further question is to compute the sharp bound when slot arities differ within one callback. The finite test of section 3 already permits those signatures.
