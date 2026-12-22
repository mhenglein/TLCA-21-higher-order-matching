# A consequence for larger alphabets

Use the [program and proof for three slots](README.md#2-a-program-specifying-a-finite-list), Sections 2–4 and the constructions of Section 5, with the short encoder for m slots. Neither the three-slot numerical rule nor Section 6 is used. Let s=𝓑ₘ/2, m≥4. Then s is a multiple of six and s≥288. This gives an explicit family of lists and their exact minima. In particular

$$\Delta_4 > 216.8169\cdot 2^{576},\qquad
\frac{\Delta_m}{4^s}\ \ge\ \frac{145}{192}s-\frac{8951}{13104}
 -\frac{145s}{192}\left(2^{1-s/2}+2^{\lceil\log_2 s\rceil+10-s}\right).$$

The leading coefficient of s here is strictly larger than 3/4 in [(IC3)](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex#L33951). The gain comes from using the extra position of the three-pivot construction once for each of many disjoint triples. See the [earlier numerical comparison](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex#L34746) for the value between 207 and 208 from the different (IC2) list.

## Transferring the argument to m slots

Only the encoder depends on m. Use the [codes](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex#L30815-L30883) and [short encoder ℰ₀](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex#L32183-L32210) with the two-slot supplies of Section 2. Each row is productive at Uₘ because the first question calls its callback. By (BC4), which remains valid for ℰ₀, every call binds one name, so Section 4 applies.

For any answer, apply the [uniformity lemma](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex#L1018-L1027) and substitute ℰ₀ with all names free. The result is one long term over b and free names of type U₂. [Each row](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex#L33361-L33376) is a substitution for those names. The width lemma, (BC5), (TC3) and the [simultaneous form](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex#L33545-L33600) hold for all m≥3 and s≤𝓑ₘ/2. All remaining arguments of Section 3 concern only this term. Hence Sections 2–4 apply with U₃ replaced by Uₘ. Untested names fail at their first test on witnesses. Codes unassigned to a name give b.

## Grouping after enough bits have become available

Normalize a cost on u remaining letters by dividing by 2ᵘ. A single paired name has normalized cost 3/4 and a single unpaired name 1/2. For three names with 3−t intact pairs and t singletons, the construction of Section 5 adds $2^{t-6}$ to that sum. Four singletons can add 1/4 using the full 36-position word.

Partition some remaining alphabet into nonempty groups of these kinds, keeping each name in just one group. Put q=ceil(log₂ s). Suppose at least q+5 unused bits are eligible. Choose one group with q bits, repeating choices as needed. Scan the rest of the alphabet in the inherited fixed order. At each leaf of this scan use the chosen group's own construction with at most five further bits. These bits remain eligible. The alphabet outside a chosen group G with u_G letters gives $2^{u-u_G}$ disjoint intervals for G. The positions thus charged for different choices of G have distinct names at the common upper test. Hence the normalized costs add.

Here is an exact simultaneous realization. Each small word on v letters can be partitioned into 2ᵛ⁻¹ consecutive rounds each containing every name of that group. For the 36-letter word this is witnessed by

    1230 1230 21320 1320 12310 2310 2130 123012

For the three-name construction the old repetitions already suffice, since each S P S P P contributes two rounds, and the extra position can be absorbed into an adjacent round. In the case of singletons alone count the repeated S. The one-name case is immediate.

For each G concatenate $2^{u-u_G}$ copies of its word. In this way every G has exactly 2ᵘ⁻¹ rounds. Interleave round 1 of all groups in fixed group order, then round 2 of all groups, and so on. Two successive copies of G have a full round of *every* other group between them. The required separating letter of W(outside G) is therefore available, and every copy works unchanged on its own positions. This proves equality and also gives 2ᵘ⁻¹ complete rounds of the united alphabet.

For p intact pairs and z singletons, group the singletons in fours. If t=z mod 4 is nonzero, group those t with r=3−t intact pairs. Otherwise take r=0. Group the remaining pairs in threes, and use one-name groups for any leftovers. In the uses below p≥r. This gives normalized cost

$$V(p,z)=\frac{3p}{4}+\frac z2+\frac{\lfloor(p-r)/3\rfloor}{64}
            +\frac{\lfloor z/4\rfloor}{4}+c_t,\qquad
(c_0,c_1,c_2,c_3)=(0,1/32,1/16,1/8).$$

## Starting without a free bit

Test Y of successive intact names by ordinary splits. Stop at the first positive |E(h)| or at D=s/2 tests, whichever comes first. If still no bit, finish by ordinary splits. A first positive history of length d has p=s−d intact pairs and d singletons, n=2s−d letters. Split into A with x=3⌊n/12⌋ intact pairs and B with p−x intact pairs and all d singletons. Write a=2x and b=n−a. Then 0≤b−a≤11 and both groups have at least s/8 intact pairs. Use the first eligible bit for the two-group choice of Section 5, testing the other group first. For each history of the first group use the grouped construction on the residual group if q+5 unused bits are available. Otherwise use ordinary splits on it in the order all Y of intact pairs followed by one remaining letter per name.

The two-group cost is exactly the sum of both sets of residual costs. To check the upper construction for this possibly unequal division, the larger group needs to accommodate chunks of $2^{b-a}$≤2¹¹ letters. Each grouped word has 2ᵇ⁻¹ rounds. If the larger group has k intact pairs, even its fallback ordinary word has 2ᵏ disjoint final subtrees, each containing every name. Thus the embedding in Section 5 works without extra positions.

## Exact count and estimate

The counts of first positive histories at d=2,3 and each d≥4 are 1,4 and 2, respectively. Indeed at length two only LL works, and from length three the only histories without an eligible bit are Rᵈ and LRᵈ⁻¹. Write m_d for these positive counts. There are also two all-ordinary continuations at depth D. The initial ordinary binary tree has 2D internal positions, one fewer than its 1+4+2(D−3)+2 leaves.

After testing one of A or B, the whole history has length N≥d+a≥s−4. One bit has been spent. With zero-based last-L index j and last-R index k, the available total is j−[0≤k<j]. It is below q+6 precisely when j<q+6. In fact if j=N−1 there are amply many bits, and otherwise k>j. Thus a failure requires exactly an all-R suffix beginning at position q+6. For d>q+6 there are no such failures, since for d≥4 the stopping turn is L. For d≤q+6 the number of bad histories in either direction of the split is exactly f_d=2^(q+6−d), independent of the earlier turns. Put f_d=0 in the other case.

Set V_A=V(x,0), V_B=V(p−x,d). Counting the initial positions, both ordinary continuations, and each two-group choice gives this list's exact minimum

$$
\begin{aligned}
N_s={}&2D+2(2^{2s-D}-1)\\
&+\sum_{d=2}^{D}m_d\left[
 (2^b-f_d)\,2^a V_A+f_d(2^a-1)
 +(2^a-f_d)\,2^b V_B+f_d(2^b-1)
\right].
\end{aligned}
$$

The [integer calculation](higher.py#L24) gives the exact four-slot value. It is about 216.8169261294261 times 2⁵⁷⁶. Summing just d=2,…,24 gives ideal normalized contribution 14550335909/67108864. This exceeds 216.8169 by 33749/41943040000. The total failure correction is at most (435/2)·2⁻²⁶⁹, smaller than this margin. All other actual contributions are nonnegative. The correction bound uses (145s/192)·2^(q+10−s), since the conditional failure fraction for either direction is at most 2^(q+6−N). There is no factor two since the ideal contributions of the two groups sum to V(s−d,d)≤145s/192.

For the uniform bound, x is divisible by three, so V_A+V_B=V(s−d,d). Write the latter as 145s/192−L(d). As s is divisible by three, the loss L is independent of s. It is positive with first values, for d=2 through 15, in units of 1/64,

    29 41 50 65 79 91 99 114 128 140 148 163 177 189

and L(d+12)=L(d)+37/16. This follows by increasing d by twelve in the displayed formula for V. Use this rule to extend L to all d without needing an alphabet of negative size. Against the probability distribution m_d·2⁻ᵈ for d≥2 its mean is 8951/13104, by summing twelve geometric progressions from d=4 onward, with ratio 2⁻¹² and linear increments. Beyond D the mass is 2¹⁻ᴰ. Discarding all those contributions loses at most (145s/192)·2¹⁻ᴰ. Subtract the failure estimate as well and the asserted inequality follows. This is a lower bound for arbitrary answers and an equality for the specified list. There is no upper bound on the unrestricted maximum here.
