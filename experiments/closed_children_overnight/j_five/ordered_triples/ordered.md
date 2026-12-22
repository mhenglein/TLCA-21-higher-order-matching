# Three jointly ordered rows can force arbitrarily many calls

**Reading guide.** The sharper example is in sections 9-10. At $m$ binary slots it requires exactly $m-2$ internal calls and $m-1$ on the whole list. Sections 1-8 build the same operations in the other parity order, which gives one fewer call for each minimum. Both versions use three rows. Each has a strictly increasing version and one with just two distinct shifts.

Ordinary proof, 22 December 2026. J with line numbers refers to the [pinned source](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex) at `58bf79398b447577e57af09604aa008056090e64`. OC1 and OC2 with line numbers refer to the preserved [first](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/provisional-2026-12-21/oc1.tex) and [second](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/provisional-2026-12-21/oc2.tex) fragments. We use the two observations, erasure and the marked source argument. The general decision procedure and (F5) are unnecessary here. See [scope, review and tests](README.md).

## 1. Statement

Use $P=o\to o\to o$, $S=o\to o$, $I$ the identity on $o$, $Kz=\lambda v.z$, $D=Kb$, $K_2 z=\lambda v w.z$, $D_2=K_2 b$, $L,R$ the binary projections and $\omega=g(\lambda z.z)$. Before, a hit means $\omega$. Inside it means the fresh $p$. A shift erases $g$ to $\lambda f.b$. Use J 264-384 and 623-635, including the spare $b$ and denotable comparisons under binders. Products of unary operations act in written order, so $ab(z)=a(b(z))$.

For each $n\ge3$ there is a three-row list at a **single** productive global $W:(P^{n+1}\to o)\to o$. Its shifts are strictly increasing in $\le_1$. There is no serial step. A prescribed increasing chain of successful profiles has exactly two before selections and the scan rejects at the third row. Count the maximum number of $W$ heads along a syntax path of a long body. Then
$$
 \begin{aligned}
 \text{least internal count dominating the three least callbacks} &= n-2,\\
 \text{least count for the whole list with arbitrary profiles} &= n-1.
 \end{aligned}
$$
The former excludes the outer call. The latter is $\delta_{n+1}$ by J 1018-1055. Both minima hold also for total occurrences when minimized separately. At six binary slots the two counts are three and four. The upper construction even gives equality with the least callbacks at both levels. No uniform bound depending just on the two before selections or just on the length of the list is possible in this class.

Here a profile cuts each $b$ and whole guard to a hole in the reduced tree with the slots free. The least callback is least for the specified profile in the two-level order. The question is domination of those simultaneous data, with no restriction on the actual profiles in a proposed dominating body. We also discuss separately what this example implies for unconstrained choice of the outer profiles.

## 2. Four operations used in the definition of the inputs

The four names describe the supplied terms. In the upper witness they abbreviate open expressions in the single global $W$. The three rows are labelled 1, 2 and 3. For unary slots or letters use colour $X$ for odd indices and $Y$ for even indices. Write $\vec X$ for the length-$n$ vector $I,D,I,D,\ldots$ and $\vec Y$ for $D,I,D,I,\ldots$.

For $c:S^n\to o$ put
$$
 Q_{n+1}(c,z)=z,\qquad
 Q_i(c,z)=c(I^{i-1},K(Q_{i+1}(c,z)),D^{n-i}),\qquad
 H(c)=g(\lambda z.Q_1(c,z)).
$$
Here exponents in an argument list count repetitions. For a dark word $c$ of its slots on $b$, the guard $H(c)$ hits exactly if the first occurrences of its slots are $1,\ldots,n$ in order. Indeed at stage $i$ the first slot of index at least $i$ must be $i$. With none the result is $b$, with a larger one it is also $b$, and at $i$ it goes to the next stage. These conditions for all $i$ are equivalent to the claimed order with all slots present. Repeated readings cause no problem.

The operation $A:(S^n\to o)\to o$ is given by
$$
 \begin{aligned}
 A_1(c)&=c(\vec X),\\
 A_2(c)&=c(K(c(\vec X)),I,K(c(\vec X)),I,\ldots),\\
 A_3(c)&=c(K(c(I,K(H(c)),I,K(H(c)),\ldots)),I,
             K(c(I,K(H(c)),I,K(H(c)),\ldots)),I,\ldots).
 \end{aligned}
$$
Use the indicated alternating pattern through $n$ slots. The shift of $A_3$ is $A_2$. For a reduced callback beginning with an odd slot, $A_2$ returns $A_1(c)$, and for an even one $A_1$ misses. They agree on constants. This proves $A_1\le_1 A_2$, strictly at an even slot applied to $p$.

The only operation containing the observer on the first two rows is $C:S\to S\to S\to o$, with
$$
 C_1(l,m,r)=g(\lambda z.l(r z)),\qquad
 C_2(l,m,r)=g(\lambda z.m z),\qquad
 C_3(l,m,r)=l(m(r b)).
$$
The first two shifts are bottom, below the third, strictly by $l=Kp$.

The last two operations $V,\bar V$ have the same type
$$
                  (S\to S\to S\to o)\to S^4\to o .
$$
For inputs $c,f_1,f_2,f_3,f_4$ put
$$
   \tau=f_2\circ f_4,\qquad B=c(f_1,D,f_3),\qquad E=c(D,\tau,D),
$$
where $\tau(z)=f_2(f_4 z)$. Use these three definitions with the five arguments understood.
$$
 \begin{aligned}
  V_X &= c(f_1,K E,f_3),\\
  V_Y &= c(K B,\tau,K B),\\
  Z &= f_1\big(c(I,K(f_2(c(I,I,K(f_3(f_4 b))))),f_3)\big),\\
  V_* &= c(K Z,K E,K B).
 \end{aligned}
$$
The rows for $V$ are $(V_X,V_Y,V_*)$. Those for $\bar V$ are $(V_Y,V_X,V_*)$. All these terms are dark.

**Order check.** $V_X=_1 V_Y\le_1 V_*$. With its three unary slots free, an inside $c$ is a word on $\alpha,\beta,\gamma$ ending in $b$ or $p$, after erasure and normalization. Keep first uses only. If it starts with $\alpha$ or $\gamma$ then $E=b$, so the first two values are $B$. If it starts with $\beta$ then $B=b$, so they are $E$. They agree on constants. The third value agrees at constants and at $\beta,\gamma$ roots. At an $\alpha$ root write $c=\alpha w$, where $w$ cannot read $\alpha$ again. Then $Z$ is $f_1$ applied to $w$ with the second argument increased from $D$ and the third unchanged at $f_3$. Hence $B\le_1 Z$. This checks all denotable arguments, not just the later witness.

The reason for the last operation is the following calculation. At $c=\lambda\alpha\beta\gamma.\alpha(\beta(\gamma b))$ it gives
$$
                       V_*= f_1(f_2(f_3(f_4 b))).
$$
On the first two rows a guard needing just $\alpha,\gamma$ or just $\beta$ instead sees $f_1,f_3$ or $f_2 f_4$ respectively. This adds one letter of alternating colour. We will prove that it adds at most one change of colour in arbitrary successful programs.

## 3. The single supplied head and its recoveries

Use slots $s,t_1,\ldots,t_n$ of type $P$ in an argument $F$. For unary $h$ put $\hat h=\lambda l r.h\,l$. Recover a unary from a binary slot $t$ by $\check t=\lambda z.t\,z\,b$. Define $A_F(\vec v)=F(L,\hat v_1,\ldots,\hat v_n)$.

For $j=1,2,3$ write $F_j(d,x,y,u)$ for $F$ with $t_j=d$, the other three of $s,t_1,t_2,t_3$ in their original order set to $x,y,u$, and the remaining slots all $D_2$. Write $(a_k,b_k)$ for the four pairs $LL,LR,RL,RR$ in this order. Put
$$
  c_{j,F}(\alpha,\beta,\gamma)=F_j(L,\hat\alpha,\hat\beta,\hat\gamma),
  \qquad f_{j,k,F}(z)=F_j(R,a_k,b_k,K_2 z)\quad(1\le k\le4).
$$
Write $V[F]$ for $V(c_{1,F},f_{1,1,F},\ldots,f_{1,4,F})$ and similarly $\bar V[F]$ for channel 2. Set $C[F]=C(f_{3,1,F},f_{3,2,F},f_{3,3,F})$. At every row the supply is
$$
 W(F)=F\big(K_2(A(A_F)),K_2(V[F]),K_2(\bar V[F]),K_2(C[F]),
             D_2,\ldots,D_2\big).
$$
Each is productive by J 923-927. All arguments shown are typed, with at least four binary slots. No row-dependent choice of code or syntax is used.

There are open, single-call recoveries. For $A(c)$ use the argument $F=s\,(c(\check t_1,\ldots,\check t_n))\,b$, abstracting all slots. For channel $j$ use $F=t_j\,T\,U$ in the slot order just specified. Write $x,y,u$ for the other three slots. At $T$ place $c(\check x,\check y,\check u)$ for a $V$ channel and $b$ for $C$. At $U$ place the two-level decision tree on $x,y$ with the $k$th unary argument applied to $u\,b\,b$ at code $k$, using $b$ at the unused fourth leaf for $C$. The root channel is initially constant, selecting the corresponding operation. On every inner call the projections select its actual argument with the indicated slots. These are beta-eta identities on open terms. Always use fresh binders. An actual argument occurs in one leaf and receives no high call as an argument. Thus these recoveries preserve a written upper bound on the number of operation heads per path.

Joint order follows by substitution in the fixed packing and strictness follows by the open recoveries of $A$ and $C$ at the two transitions. This order concerns the original $W$, on **all** inside callback tests.

## 4. The prescribed obstruction

Display holes by $b$. Write $w_{n+1}=b$, $w_i=t_i\,w_{i+1}\,b$ for the left chain with right arms $b$. Take
$$
 T_1=T_2=s\,b\,b,\qquad T_3=s\,w_1\,b .
$$
On the first two rows the erasure passes and the canonical quiet vectors are $s=L$ and $t_i=L$ in the corresponding colour, every other $t_i=D_2$. This follows by reducing the $A$ channel. In row 2 the odd slots supplied at the selected leaf are nonliteral constants and therefore miss on shift. Equivalently, open the left hole by a fresh name applied to all its remaining slots. In the first row the new arguments are the literal odd projections and misses, and in the second row just the even projections are literal. The first two least bodies are
$$
 G_1=s\,(g(\lambda z.(\mathop{\circ}_{i\ {\rm odd}}\check t_i)z))\,b,\qquad
 G_2=s\,(g(\lambda z.(\mathop{\circ}_{i\ {\rm even}}\check t_i)z))\,b,
$$
each composition in increasing index order. The left guard tests exactly those projections. At the third base $A_3$ reads the first odd slot and obtains the inner call with a constant hit at the second, even slot. Indeed $A_F$ on this base is the full word $v_1\cdots v_n b$, so $H(A_F)$ hits by section 2. Its erasure loses the same test and cannot pass this profile since the second slot there is a miss. Thus $G_3=T_3[b]$. The union of the first two quiet vectors follows all the left arms to a hole. Failure of passage there is a rejection of the earlier scan.

For clarity about leastness, the shifted tree is forced within a profile by J 1504-1519 and the dark base is below every filling by J 662-678. At a selected hole the only additional before successes of the displayed guard require every indicated projection, since a constant cannot convey a fresh binder. These successes therefore follow from a hit on the canonical quiet vector by monotonicity. Conversely a successful filling must hit there by OC2 1-25 and 104-125, or directly by the open reduction just given. This proves leastness in the stated observation order. The inside stops of the third base test each $t_i$ constantly $p$ after its earlier left directions, with $s=L$ and misses elsewhere. They also test $s$ itself. They are sufficient since every hit of the dark base has a first constant hit on that path.

There is no serial step in the sense of OC1 41-63 and J 37532-37554. At a nonempty probe each top-level binary slot receives a constant at its channel value or at $b$. Thus its first slot fixes the channel independently of the row. The only possible hit on row 1 is through $C$, since the three other operations are dark on that row and the probe's ground holes are still free. When probed with independent ground holes, each argument to $C$ reduces to an identity or a constant ground term. The first two guards require all three identities between them. The second row cannot merely pass since its $C$ is guard-headed. With three identities the third row returns the miss $b$. No other root can hit the first row, and a bare hole just passes. If this row passes, the single pin at its returned ground name forces every later row to pass to that same name by inside order. Thus there is no useful serial step. The erasures are not ordered before as in (OC1). For example recover $A$ on $c=\lambda\vec v.g(\lambda z.v_1 z)$, which hits at $A_1$ and misses at $A_2$.

## 5. Upper witness

Write $M_3(h_1,h_2,h_3)=C(h_1,h_2,h_3)$ for unary arguments. For $r\ge3$ put
$$
 \begin{split}
 M_{r+1}(\vec h)={}&
   U_r\big(\lambda\alpha\beta\gamma.
        M_r(h_1,\ldots,h_{r-3},\alpha,\beta,\gamma),\\
 &\hspace{42mm} h_{r-2},h_{r-1},h_r,h_{r+1}\big),
 \end{split}
$$
where $U_r=V$ for $r$ odd and $U_r=\bar V$ for $r$ even. Use the callback with body
$$
                    s\,(M_n(\check t_1,\ldots,\check t_n))\,b .
$$
Expand all operation names by section 3. Only $W$, $b$ and the formal slots remain. Both the height and the total number of written calls are $1+(n-3)=n-2$, since the recursive argument occurs in only one code leaf at each step.

On row 1 the open result of $M_r$ is the guard using exactly the odd arguments in increasing order. Row 2 uses exactly the even ones. This holds for $C$ and is preserved because the last three formal arguments on a given trial either contribute the first and third or just the second. The selected supply substitutes the two corresponding separate functions in the first case and their composition in the second. The remaining fields are unused. On row 3 the result inside is the word $h_1\cdots h_r b$. Indeed in the step the leading $h_1,\ldots,h_{r-3}$ can be repeated on the restarts of $V_*$, but only their first occurrences matter. With those set to identity the calculation in section 2 applies, and a constant among them decides the result earlier. The whole row-3 implementation uses dark recovered operations, so equality also holds before at the callback type by J 662-678 in both directions. Thus the original witness realizes the three least callbacks exactly. Application of the displayed outer $W$ is consequently successful on every row.

## 6. The lower bound for arbitrary long bodies

Allow any finite list $\Gamma$ of old unary letters in addition to $W,b$. Give each letter a value $I$ or $D$ on each early trial, independently. Colour it $X$ if it is $I$ only on trial 1, $Y$ if only on trial 2, neutral if on both, absent if on neither. Leave all letters free for the last evaluation. We always compare the abstractions over the indicated letters when asserting an equality or order in this open context.

On the last trial erase $g$ and normalize. The result is a unary word ending in $b$. Keep only first occurrences of letters. This reduction is exact on denotable inputs, since only an identity can reach a later reading of the same letter. The reduced word is unique. Indeed inclusion of the inside successes for two such words implies that the first reduced word is a prefix of the second. Test each next letter at $Kp$, earlier letters at $I$ and the rest at $D$ and argue successively, as in J 2437-2458. The number of runs means the number of constant-colour blocks after deleting neutral letters. The empty sequence has zero runs. Taking a subsequence cannot increase this number.

**Lemma.** Let $M$ be any long ground body over $W,b,\Gamma$ of $W$-height at most $h$. If it hits on the two early trials then

1. its reduced last word has no absent letter and has at most $h+2$ runs,
2. if $h\le n-2$, its **before** value on row 3 is equal, at all denotable arguments for $\Gamma$, to that same dark word.

The second clause is needed to prevent the last answer from being obtained in a different part of a proposed solution. It suffices to prove a before upper bound by the word since the reverse follows from the inside equality by J 662-678 at the abstraction over $\Gamma$.

### 6.1. Two rules for the induction

**One position on the early trials.** We will sometimes open the root $W$ by section 3 while leaving all other occurrences of $W$ in place. In any resulting fixed expression consider occurrences of $W$ and of the four operation names separately, before trial substitution or copying. The two early successes have a common written source position, necessarily $W$ or $C$.

To prove this, use J 395-419 to keep just the supplying position on each early hit, erasing $g$ in every other supply. At the supplying position change $g$ to $\lambda f.p$. This gives an inside hit. For each of the five columns the early dark values are increasing inside. Moreover the early values with $g:=\lambda f.p$ are increasing inside too. For $C$ these are both constantly $p$. For $W$ use the same fixed packing with this new $C$, the comparison of the two dark $A$'s and the equality for each of $V,\bar V$. In each test we can therefore raise both the special position and all other positions to the corresponding second-trial versions. Raise the old letters pointwise to their unions, $I$ if active on either trial and $D$ elsewhere. Erasing $p$ now gives the very same dark tuple in both tests. Each test still uses its special position as the only possible source. J 425-457 makes those positions identical. We can retain the whole argument containing the position on the early trials, erasing everywhere outside that argument and restoring all its other supplies by monotonicity.

**Replacing an unmarked part.** Consider any unmarked argument or ground subexpression $N$ to be replaced after this erasure. Abstract over all its free letters and all local variables, including ground binders. J 919-921 counts $o$ as order one. Each variable abstracted here has ground type or is a unary or binary slot of order at most two. We use this only where all these variables are of order at most two and the resulting abstraction has order at most three. Insert its actual row-3 supplies, replace every $g$ by $\lambda f.k\,b$ with a fresh unary letter $k$, and normalize. Write $\widetilde N$ for the result. It has no high head. Count $k$ as absent in both early trials.

* At $k=D$ this is the last erased expression. It dominates the early erased expressions inside by order of the columns. By J 662-678 it dominates those dark expressions before, also under the surrounding binders by J 336-364.
* At $k=D$ it is equal to the original expression inside on row 3. At $k=K\omega$ it dominates the original expression **before** there. Indeed $g\le_0\lambda f.\omega$ on every before and inside test.

Multiple replacements may use one fresh $k$. Thus if the modified expression satisfies the lemma, the original one does too. Take $k=D$ for the inside word and $k=K\omega$ for its before upper bound, using absence of $k$ from the word. The reverse before comparison for the original expression follows as above. This rule controls guard sources in discarded parts even if the corresponding terms contain arbitrarily many high applications.

### 6.2. Opening one call

Induct lexicographically on $h$ and the size of the long body, allowing all $\Gamma$ and colourings. A leading unary letter must be neutral and can be prefixed to the inductive answer. The spare alone cannot hit, so in particular height zero cannot succeed on both trials.

At $W(F)$ open only this call. With four fresh ground names write
$$
 \Phi(\vec z)=F(K_2 z_0,K_2 z_1,K_2 z_2,K_2 z_3,D_2,\ldots,D_2),\qquad
 (R_0,R_1,R_2,R_3)=(A(A_F),V[F],\bar V[F],C[F]).
$$
The term is $\Phi(\vec R)$. In both $\Phi$ and the arguments of each displayed operation in $\vec R$, the bodies have $W$-height at most $h-1$. Indeed the slot substitutions in section 3 are projections, constants at ground names or $b$, or a unary parameter applied to one selected ground argument. None concatenates the two subtrees or introduces a $W$. Every re-entry of $F$ uses a fresh copy. The $R_j$ are ground terms over $W,b,\Gamma$ and their displayed operation, independent of all binders introduced in $\Phi$. All substitutions are capture-free.

Locate the common early position in this fixed expression. If it lies in $\Phi$ outside the inserted fields, apply the replacement rule to every $R_j$. The resulting body has height at most $h-1$, since the inserted terms are ground words with no $W$. Induction and the rule prove both conclusions.

Otherwise it lies in a copy of $R_j$. On the early trials erase every $W$ in $\Phi$ and all fields except that one, restoring the same $R_j$ at all its copies. The dark $\Phi$ with the old letters assigned and the $z_l$ free can only return $b$ or a ground name. It must return $z_j$ on both trials, and $R_j$ itself hits on both. This also follows by first making each insertion a separate name and then identifying names of the same field.

Replace the surrounding $\Phi$ alone by $\widetilde\Phi$ using the second rule with $\vec z$ left free. On each early trial with $k=D$, $z_j=p$ and the other names $b$ inside, this new expression must still return $p$. Consequently as an open pure expression it is a word of neutral old letters alone ending at $z_j$. In particular $k$ does not occur. It suffices to prove both conclusions for the field $R_j$ with the same bound $h$ and the same condition $h\le n-2$. Section 6.3 does this by induction only on its arguments at height at most $h-1$. Prefixing the neutral word preserves both conclusions and returning to the original surrounding expression is justified by the rule. This is the reason unpacking the global costs only one step in the bound, even though several copies can lie on a path after full expansion.

### 6.3. The four possible fields

In a field use the one-position rule on its two successes. The early $A_1,A_2,V_X,V_Y$ contain no $g$, so at $A,V,\bar V$ the common source lies in a written argument. Copies made by the displayed operation's definition come from the same written position. Apply the replacement rule to all other arguments of the operation, if any. Their pure words can include the new absent letter. Only the argument containing the common position, if it is below the operation, needs induction at height $h-1$. It can still contain an arbitrary number of occurrences of $W$. The last word of any such successful argument body has at most $h+1$ runs by induction. Whenever $h\le n-2$ the same word gives its full before value by induction. Thus calculations with the dark words below give both conclusions for the dark last operations $C_3,V_*$ by congruence. We check the guard of $A_3$ separately.

**At $C$.** Both early heads supply the guard regardless of their arguments on a hit. A before hit is exactly $\omega=g(\lambda z.z)$. Its head $g$ comes from $C$ and any surviving source in an argument would leave a $g$ in the guard body. J 395-419 therefore allows erasure in every argument. All three arguments become pure words ending at the ground binder or at $b$. The first and third must give the binder on trial 1, the second on trial 2. Thus they end at the binder and contain only letters available on their respective trial. The last result is their concatenation on $b$, of colour form $X^*Y^*X^*$ after deleting neutrals. Its at most three runs fit $h+2$ since $h\ge1$.

**At $A(c)$.** In trial 1 the body of $c$ succeeds with the odd slots $I$ and the even slots $D$. On trial 2 try this same assignment. If it succeeds too, give the odd slots neutral colour and the even slots absent colour in the induction. There is no even slot in the last word of $c$. Applying $A_2$ to this word has just the effect of deleting the odd slots, since their first use restarts the same word with identities in these slots. No run is added.

Otherwise $c(\vec X)$ on trial 2 is a miss. The constant at this value is equivalent to $D$ before by J 366-377. Thus $c$ succeeds with just the even slots on trial 2. Now colour odd slots $X$ and even slots $Y$. In the last word $A_2$ initially ignores even slots. The first odd slot restarts the whole word with odd slots ignored and even ones missed. The old letters already read reappear in the same order up to the earlier of these two first slot positions. If there was an earlier even slot, the restart stops there and adds no new old letters. Otherwise it continues through the first odd slot until the first even slot or the end. Consequently the reduced old word is a subsequence of the child's reduced word. If there was no odd slot there was no restart. This proves the word bound at $A$.

For the before assertion take $h\le n-2$. By induction the actual $c$ on row 3 equals its dark word on old letters and the new slots, including on before arguments. We claim the guard $H(c)$ misses at every before assignment of the old letters. A hit would require $Q_1(c,p)$ to return $p$ inside. The shifts of all old unary arguments are $I$ or $D$, hence increasing them all to $I$ would retain this inside hit. In the first case above the resulting word has no even slot. In the second case the $n$ required slots in their order would form an alternating subsequence of length $n$ in a word of at most $h+1<n$ runs. Both contradict section 2. Thus $H(c)$ is equivalent to $b$ here, since it always misses inside. Replacing it by $b$ turns $A_3$ into $A_2$ on this argument and proves the before assertion.

**At $V$ or $\bar V$ with the marked occurrence in a side function $f_j$.** The main argument and all other sides are now pure expressions in the old letters and their own slots. On each early trial $f_j$ must be a constant hit. Otherwise it is a projection or miss by J 366-377, and the remaining inputs are all dark. For the body of $f_j=\lambda z.M'$ substitute a fresh unary letter $a$ applied to $b$ for $z$ and give $a$ absent colour. Induction applies because $M'[b/z]$ hits on both trials. The last word has no $a$. Therefore the last $f_j$ is a constant at its old word, independent of $z$. This holds inside, and also before if $h\le n-2$, by giving $a$ the constant at any desired ground input in the respective conclusion of the induction. In particular no ambient ground binder can be captured in this step.

In the parent temporarily give this side the constant $Kp$ inside. Both early inside tests hit, by using $K\omega$ in the two before successes and changing $\omega$ to $p$. As $V_X=_1 V_Y$, one and the same inside operation gives those two hits. Its normal word on the old letters ends at $p$ and uses only neutral letters, since every other letter misses in at least one of the two assignments. Thus it hits with neutral letters $I$ and all others $D$. Increase to $V_*$. Its open result with the constant side set to a fresh ground name must return that name after a word of neutral letters alone, by this last pin test. Replacing the name by the actual last word of $f_j$ proves the assertion. This argument also covers an unbounded term below the side's ground binder and rules out capture of that binder in the returned guard.

**At $V$ or $\bar V$ with the marked occurrence in $c$.** Write $a$ for the early trial using $V_X$ and $b'$ for the one using $V_Y$. This notation allows either order. The pure side functions $f_i$ are words on old letters ending in the argument or at the spare. On either trial each is an identity or miss. Evaluate $B=c(f_1,D,f_3)$ and $E=c(D,\tau,D)$ on these trials. On $a$, either $B$ hits or $E$ hits, since if $E$ misses then $K E$ is a miss. On $b'$ the symmetric assertion follows from $K B$. We claim that one of these choices is possible.
$$
 \begin{array}{c|cc}
     &a&b'\\ \hline
   1&B&B\\
   2&E&E\\
   3&B&E
 \end{array}
$$

The only problematic possibility has $B$ missing on $a$ and $E$ missing on $b'$. Normalize $c$ on each trial keeping **all** old letters and its three slots free. Above the first guard there is a unary word. Its reduction by first occurrences is the shifted word, so the two words are comparable by prefix by the order of the inputs on the two trials. This is a comparison made before assigning the old letters. On $a$, changing $\beta$ from $D$ to $K E$ changes the miss of $B$ to a hit. It must occur before the guard, since the two alternatives have equal shift and a constant hit cannot provide a guard's fresh binder. Yet $E$ hits there, so neither $\alpha$ nor $\gamma$ can occur before the guard, as both are missed in $E$. On $b'$ the same reasoning requires $\alpha$ or $\gamma$ before the guard but excludes $\beta$. These words are incomparable. This proves the claim without requiring a common orientation of the two early trials.

Apply induction to the body of $c$ giving its slots exactly the identity or miss values of the chosen $B,E$ tests. A used slot in its last word is available on at least one trial. An old side function which is identity on a trial is a word ending at its input and using only old letters available on that trial. This applies to **both** $f_2,f_4$ when their composition is identity. In choice 1, $\beta$ is absent and $V_*$ agrees with $B$ on a word using only $\alpha,\gamma$ and old letters. In choice 2, $\alpha,\gamma$ are absent and $V_*$ agrees with $E$. For the first assertion one can specialize the old letters to any denotable values and use the root calculation in section 2 with no $\beta$. The second assertion follows the same way. Substituting these identities or words replaces any coloured slot by letters of its own colour and neutrals, a neutral only by neutrals. Thus neither choice can add a run or an absent letter.

It remains to check choice 3. Here $\alpha,\gamma$ if used have the colour of trial $a$, and $\beta$ if used the other colour. Write $w$ for the reduced last word of $c$ on old letters and the three slots. Use the actual $V_*$ on this word. If the first local slot is $\beta$ or $\gamma$, the result is $E$ or $B$ after a possible repeated prefix of old letters. This gives a subsequence of the word with same-colour substitutions, possibly ending at a miss. With no local slot nothing changes. If $\alpha$ comes first, its old prefix is followed by $f_1$ and the replay in $Z$. Here is the full calculation. Use $P,Q,R',S'$ for strings of old letters, suppress final $b$ and repeated prefixes, and write $j$ in the right column for the side word of $f_j$.
$$
\begin{array}{c|l}
 w & \text{result up to further deletion of repeats}\\\hline
 P\alpha Q & P\,1\,Q\\
 P\alpha Q\gamma R' & P\,1\,Q\,3\,R'\\
 P\alpha Q\beta R' & P\,1\,Q\,2\,R'\\
 P\alpha Q\gamma R'\beta S' & P\,1\,Q\,3\,R'\,2\,4\\
 P\alpha Q\beta R'\gamma S' & P\,1\,Q\,2\,R'\,3\,4
\end{array}
$$
Indeed the first replay ignores $\alpha$, uses $f_3$ at $\gamma$, and at $\beta$ emits $f_2$ and starts the second replay. This one ignores $\alpha,\beta$ and stops at $\gamma$ with $f_3 f_4 b$. If $\gamma$ was already read, the new $f_3$ contributes no new letter. The table covers every order since we may first prune all repeats on the denotable arguments of $c$. Equivalently test the resulting word on the old letters by one pin in turn. Every substituted side word has the required colour up to neutrals. Only the last line can add one further run, from the final $4$. This proves the lemma.

## 7. Both minima

Take any successful internal expression, with no restriction on its construction. Specialize its old $s=L$ and each $t_i=\hat h_i$ using fresh unary names. This cannot increase its height. On the first two quiet trials the $h_i$ have alternating colours. On row 3 the inside stop at $t_i$ gives $h_i=Kp$, previous letters $I$ and all other ones $D$. Hence the last word has to begin with the $n$ distinct letters in their displayed order. This follows successively by the next-letter tests and includes the very last position. It has at least $n$ runs. Section 6 gives $n\le h+2$ for the proposed internal height $h$.

Now take **any** solution of the three original rows. Use section 6 with **empty** $\Gamma$ and no reference to profiles. If its height were at most $n-2$, its third before value would equal the empty dark word on $b$. This is a miss. Thus its height is at least $n-1$, and its outer call leaves at least $n-2$ internal calls on a path. Section 5 attains both bounds, for maximum path count and for total written count. Each lower bound applies after expanding and normalizing any proposed definitions, including unbounded compositions, partial applications, other encodings of the operations and solutions that use different profiles. There are no additional supplied heads.

**Why the guard matters.** Replacing $H(c)$ by $\omega$ in the definition of $A_3$ preserves the inside order, the failed scan, the three prescribed least callbacks, the argument for the first clause of the lemma and the internal minimum. It loses the unrestricted conclusion. In that variant the whole list is solved by the two calls $A(\lambda\vec v.C(v_1,v_2,I))$ via section 3. The first two guards see the required identities. In the third row $c(\vec v)=v_1(v_2 b)$, and the second slot in the restart is constantly $\omega$. The serial obstruction excludes a single call. Thus imposing the full order by $H(c)$ is doing real work.

**Transfer.** J 38216-38248 applies to these productive supplies. With $m=n+1$ the three-factor pure equation with one declared unknown $X:U_m\to o\to o$ and target $J$ requires exactly $m-2$ heads bound by the first parameter on a path, in either convention. The spare becomes the second parameter. This measures the number of calls, separately from the budget of simultaneous returns. Width varies. Nothing here disproves a type-dependent bound or decides unrestricted matching. Tsukada has priority for order five.

## 8. The same minima with just two distinct shifts

Keep every definition except $A_1$. Put
$$
 A_1'(c)=c(I,K(c(\vec Y)),I,K(c(\vec Y)),\ldots).
$$
Now $A_1'=_1 A_2$. On a word beginning odd both return $c(\vec X)$, since $c(\vec Y)$ misses. On a word beginning even both return $c(\vec Y)$, and they agree on constants. The early $W$ shifts agree, while the strict increase to row 3 is witnessed by $C$ as before. The same comparison holds for the two early lifts with $g:=\lambda f.p$. For the first quiet tuple the even slots are now nonliteral constants and still miss on shift. The guard of the upper witness on row 1 reads just the odd slots, all still identities. The serial obstruction, failed scan, least callbacks and before noncomparison are unchanged. The erased $A_1'$ and $A_2$ are actually incomparable before, testing a guard returning its binder through an odd or an even position respectively.

In section 6 only the case $A(c)$ needs adjustment. On **each** early trial one of $c(\vec X)$ and $c(\vec Y)$ hits. For the new first trial, if $c(\vec Y)$ misses, $A_1'$ reduces observationally to $c(\vec X)$ by J 366-377. The second trial has the old argument. Choose any successful assignment per trial. If the two choices agree, the unused parity is absent in the child's word. If they differ, the two parities have alternating colours in one order or the other. The argument for $A_2$ mapping the word to a subsequence of its old letters does not depend on these colours. In particular with only even local slots it just removes those slots. The test $H(c)$ is again impossible at $h\le n-2$, either by a missing parity or by $h+1<n$ runs. This proves both minima for the variant.

Consequently even fixing **three rows and two distinct comparable shifts together** gives no finite uniform bound on the number of calls when width varies. Both small counts matter. With one shift, J 1584-1608 gives at most one call for the single head. With at most two rows, J 43663-43677 gives at most two calls independently of width. These results have different hypotheses from the two before selections plus inside stops in the internal realization problem.

## 9. Sharpening by remembering which colour comes first

There is a stronger invariant with the same proof. Define $a(w)$ for a reduced word with no absent letter to be the least $r\ge0$ such that, after omission of neutrals, its colour sequence belongs to
$$
            X^*Y^*X^*Y^*\cdots\quad\text{with $r$ factors}.
$$
It is zero on an empty colour sequence. Otherwise it is the run count plus one if the first colour is $Y$, and just the run count if it is $X$. Taking a subsequence cannot increase $a$. Replacing a position by any number of copies of its colour together with neutrals cannot increase $a$ either. Appending a block of a single colour adds at most one if it is the **opposite** of the last retained colour and that last colour is present. More generally, if the retained sequence fits $r\ge1$ factors, appending an arbitrary one-colour block fits $r+1$ factors, since one of the last two factors has the required colour and the earlier sequence can use the first $r$.

**Strengthened lemma.** The conclusion of section 6 is true with $a(w)\le h+2$ in place of its run bound. In fact the base $C$ gives exactly the form $X^*Y^*X^*$. At $A$ the old result is a subsequence. At a side source only a neutral prefix is added, and all other prefix operations in the proof are neutral. In the main $V$ case choices 1 and 2 simply replace each used position by a block of its colour up to neutrals, then delete positions. In choice 3 the same holds up to the final $4$ in the last line of the table. In the fourth line the block $2\,4$ is the substitution of $\beta$ by the word of $\tau=f_2\circ f_4$, available on the $\beta$ trial. Thus this substitutes a block of the required colour up to neutrals in a prefix of $w$, even when the word of $f_2$ is empty or neutral. The final extra block fits $h+2$ factors since the child fits $h+1\ge1$. Deleting repeats afterwards does not increase $a$. The argument in section 8 also preserves this invariant.

**Exact word language, at either choice of $A$ in sections 2 and 8.** For any number of old unary letters with the two assignments $I,D$ as in section 6, require the two early hits and a given reduced last word on $b$ as a lower demand inside. The demand is impossible if it contains an absent letter. Otherwise the least internal height and also the least total count are
$$
                        \max(1,a(w)-2).
$$
Indeed the prefix tests give the lower bound. Conversely use $r=\max(3,a(w))$ alternating factors starting with $X$. Place the letters in order into these factors respecting their colours. Assign neutral letters freely respecting order. Use the resulting consecutive unary compositions as inputs of $M_r$ in section 5, with $I$ in empty factors. The before guards see only identities on their respective tests, and the last word is exactly the required one. Section 3 implements these terms even when $r>n$, since each $V$ or $C$ recovery needs only the same four slots. No $A$ recovery is used internally.

## 10. The sharper family at every width $m\ge4$

Keep $n=m-1$ and the guard $H(c)$ of section 2 testing the natural order $1,\ldots,n$. Exchange odd and even positions **only in $A$ and in the two early quiet assignments and least guards**. In detail let $X$ now refer to even positions of $A$ and $Y$ to odd ones. Write $c[u,v]$ for $c$ with $u$ in every $X$ position and $v$ in every $Y$ position. Thus the first argument in ordinary index order receives $v$. Use
$$
 \begin{aligned}
 A_1(c)&=c[I,D]\quad\text{or, in the tied version,}\quad c[I,K(c[D,I])],\\
 A_2(c)&=c[K(c[I,D]),I],\\
 A_3(c)&=c[K(c[I,K(H(c))]),I].
 \end{aligned}
$$
All of $C,V,\bar V$, the packing and $M_r$ are unchanged. Trial 1 is still called colour $X$, trial 2 colour $Y$. The actual shifts are strictly increasing in the first version and have just two distinct values in the tied version, by the earlier arguments with the parity names exchanged.

Take exactly the profiles of section 4. Now the two least guards use the even and the odd $\check t_i$ respectively. On $T_3$ the outer $A_3$ ignores the first (odd) slot, restarts at the second (even) slot and gets the guard at the **first** slot on that restart. It hits by the full order test. On erasure the first slot of the restart misses even with all holes pinned. The same scan rejects. The proof of the serial obstruction is unchanged, and the erased heads fail (OC1) at the guard testing $v_2$.

The minimum internal count is now $n-1=m-2$, and the minimum on the entire list is $n=m-1$. These equations hold both for height and for total written count. In particular with $m=5$ the counts are **three internal, four overall**. For the upper use
$$
                s\,(M_{n+1}(I,\check t_1,\ldots,\check t_n))\,b .
$$
This realizes the three least callbacks exactly at both levels by section 5. There are $n-1$ written calls internally. The last demanded word starts $Y$ and has $n$ alternating letters, so has $a=n+1$. Section 9 proves the matching internal lower bound, even for the positive tests alone.

For the whole-list lower bound, the strengthened lemma now gives the before equality at row 3 whenever $h\le n-1$. Only the guard check in the $A$ case changes. In the strict version the successful child assignments can be chosen $X,X$ or $X,Y$ on trials 1 and 2. In the tied version they can be chosen $X,X$, $Y,Y$ or $X,Y$. To see why the reversed choice alone is impossible, suppose only $c[D,I]$ hits on trial 1 and only $c[I,D]$ on trial 2, using the old letter values of each trial. The trial-1 hit of $A_1$ changes a miss to a hit by replacing the $Y$ misses in $c[I,D]$ with constant hits. At least one such $Y$ is therefore used above the guard, as their shifts are unchanged. No $X$ occurs above the guard, since $c[D,I]$ hits. On trial 2 the same reasoning forces an $X$ above the guard and no $Y$. With the old letters left free the two shifted words are prefix comparable, which excludes these two occurrences. This is the same comparison as in section 6.3, now over all $n$ slots.

For equal choices an entire parity is absent. Otherwise the order test requires a subsequence with $a=n+1$ while the child fits $h+1\le n$ factors. The guard cannot hit. This proves the strengthened before equality by the same induction. With no old letters it forces a miss at row 3 for all $h\le n-1$. J 38216-38248 transfers the sharper minimum $m-1$ to the corresponding pure three-factor equation as well.

The numerical improvement is specific to these input arrays. No maximum over all lists at width $m$ is asserted. For orientation, J 9219-9237 and 9402-9408 give the unrestricted productive maximum $\Delta_1=1$ at **one** binary slot. J 16423-16446 supplies the fifteen-row lower instance at **two**, and J 17796-17819 and 19432-19461 state and finish the upper argument for $\Delta_2=7$. The latter finite tables were not re-audited here. Neither fixed-width number is used to prove the new lower bound.
