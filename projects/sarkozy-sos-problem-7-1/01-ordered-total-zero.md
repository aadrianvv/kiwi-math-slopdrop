# Constant ordered representation counts for zero-total forms

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3b.md)

*Source and conventions (added in the verification campaign).* This is the zero-total case of [Sárközy–Sós (1997), §7, Problem 7.1, p. 145](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=17), which allows integer coefficients. The coefficient list is indexed, so repeated coefficients occupy different slots. Tuples are ordered and may repeat entries. $`A`$ is an infinite subset of $`\mathbb Z_{>0}`$, and only positive targets $`n`$ are considered (for a zero-total list $`R_A(0)=\infty`$ through the diagonal tuples). Since $`\sum_ik_i=0`$, $`R_A`$ is invariant under translating $`A`$. For a nonzero coefficient value $`a`$ let $`m_a=\#\{i:k_i=a\}`$. Put $`M=\prod_am_a!`$ and

```math
C_0=\prod_p p^{\min_{a:\ m_a>0,\ p\nmid a}v_p(m_a)}
```

(as in the [divisibility note](04-ordered-divisibility.md)); $`C_0\mid M`$. The file proves: (A) the existence criterion below; (B) every sufficiently large multiple of $`M`$ is $`R_A(n)`$ for **every** $`n>0$ for a suitable $`A`$; (C) for every sufficiently large $`c`$, $`c`$ is an eventual constant for some $`A`$ iff $`C_0\mid c`$ (Section *Sharp divisibility*). Small multiples of $`C_0`$ are not decided.

Let $`k_1,\ldots,k_\ell`$ be nonzero integers with $`\sum_i k_i=0`$. For $`A\subseteq\mathbb Z_{>0}`$, let

```math
R_A(n)=\#\{(x_1,\ldots,x_\ell)\in A^\ell:\ \sum_i k_ix_i=n\}.
```

Slots are labeled. In particular, permutations of the slots carrying equal coefficients count separately when they give different tuples.

**Theorem.** There is an infinite $`A`$ for which $`R_A(n)`$ is a finite positive constant for all sufficiently large positive $`n`$ if and only if (i) $`\gcd(k_1,\ldots,k_\ell)=1`$ and (ii) no nonempty proper indexed sublist has sum zero. When (i) and (ii) hold, every sufficiently large multiple of

```math
M=\prod_a \bigl(\#\{i:k_i=a\}\bigr)!
```

can be realized as $`R_A(n)`$ for every $`n>0`$.

## Necessity

If the gcd is not one, infinitely many positive targets are unrepresented. If a nonempty proper sublist sums to zero, its complement sums to zero, is nonempty, and has a positive coefficient. In the complementary slots, fix all values except the one with that positive coefficient and let that value tend to infinity through $`A`$. At each resulting sufficiently large target, putting an arbitrary common value of $`A`$ in the zero-sum sublist gives infinitely many tuples. This contradicts finite eventual constancy.

## Grouping and types

Assume (i) and (ii). Partition the original slots into nonempty groups. A partition with at least two groups has nonzero group coefficients, by (ii). Divide their vector by its positive gcd and sort to obtain a *type* $`q`$. Let $`\mathcal Q`$ be the resulting finite set. Every type is an integer primitive vector with at least two entries, both signs, and total zero.

A configuration of type $`q`$ assigns its entries distinct values of $`A`$, modulo swaps of equal entries of $`q`$. Its primitive target is $`q\cdot u`$. Write $`H_A(q,d)`$ for the number of such configurations with primitive target $`d>0`$. For $`h>0`$, let $`\mu(q,h)`$ count assignments of the original labeled slots to the groups with net coefficients $`hq`$ (using all groups). The coordinates in this count are labeled by their assigned distinct values. Thus, for finite $`A`$,

```math
R_A(n)=\sum_{q\in\mathcal Q}\ \sum_{h\mid n}\mu(q,h)H_A(q,n/h)
\qquad (n>0).
```

Indeed, every positive tuple has at least two distinct values; its grouped coefficients, their gcd, and their assignments recover one term. A single group has output zero. Conversely an assignment counted by $`\mu(q,h)`$ gives a tuple counted by that term. Only finitely many $`h`$ have a nonzero $`\mu`$. For the type $`q_*`$ obtained from all singleton groups, $`\mu(q_*,1)=M`$ and $`\mu(q_*,h)=0`$ for $`h\ne1`$.

## A controlled extension lemma

Fix a finite old set $`A`$, a type $`q`$ of length $`t`$, and a target $`d>0`$. We may adjoin $`t`$ distinct positive integers greater than $`\max A`$ so as to create exactly one prescribed positive configuration of type $`q`$ at $`d`$, plus only incidental configurations with primitive targets above any prescribed finite cutoff.

The following strengthened control will be used. For each nonempty proper subset $`I`$ of the original slots, track the ordered counts for the subform on $`I`$ at all signed integer targets. Require that every new output of that subform have absolute value exceeding a common cutoff $`L`$, and every new incidental positive configuration also have target exceeding $`L`$. Take $`L`$ at least the maximum absolute value of all previously realized proper-subform outputs and all positive primitive targets already present.

To make this extension, choose an integer vector $`u_0`$ with $`q\cdot u_0=d`$, possible by primitivity. Inside $`\ker q`$ choose a strictly positive integer vector $`v`$ not perpendicular to any nonproportional fresh coefficient vector arising below. Such a choice exists: the all-ones vector is in the kernel, positivity is relatively open there, and finitely many proper linear subspaces cannot cover this open set; first choose rational coordinates, then clear denominators. Use $`u=u_0+Nv`$.

For every proper subform using fresh values, its coefficient vector on the fresh coordinates is nonzero and has nonzero sum: its sum is the sum of the nonempty set of slots assigned fresh values, which is a proper subset of the full list. Hence this vector is not proportional to $`q`$. Its output as a function of $`N`$ has nonzero slope. For a full tuple using both old and fresh values, the same reasoning applies to the fresh slots. If all slots use fresh values and its fresh vector is not proportional to $`q`$, it too has nonzero slope. If it is proportional, it is either zero (output zero) or a nonzero integer multiple of $`q`$, since $`q`$ is primitive. A positive output then comes precisely from the prescribed primitive configuration and its multipliers. There is exactly one such configuration, since normalization removes the positive multiplier, and it uses every coordinate of $`u`$. Distinctness of the fresh coordinates follows by avoidance of the equality hyperplanes unless $`e_i-e_j`$ is proportional to $`q`$; in that case $`u_i-u_j`$ is a nonzero multiple of $`d`$. There are finitely many assignments at any given stage. For each incidental configuration take a realizing full tuple with net coefficients $`h`$ times primitive; its primitive target has nonzero slope too. Choose $`N`$ large enough for all requirements simultaneously.

We also need bounds independent of $`A`$ on the incidental counts. Put $`K=(\ell+1)^\ell`$, $`B_0=1`$, and $`B_s=K B_{s-1}`$ for $`1\le s<\ell`$. Starting from the empty set and using the stated cutoffs, every ordered count for any proper subform of $`s`$ slots stays at most $`B_s`$. In one extension an assignment pattern specifies which slots use which of at most $`\ell`$ new values, or are old. There are at most $`K`$ patterns; in every new tuple at least one slot is fresh. For a fixed signed target and pattern the residual count is an old subform with at most $`s-1`$ slots, bounded by $`B_{s-1}`$; the empty subform has count at most one. Since every such new output avoids the old proper-subform outputs, the new contributions never stack with old contributions to the same subform and target. This proves the bounds by induction on the stages.

Let $`J\ge1`$ bound the possible positive multipliers $`h`$ over all types. For a fixed type and primitive positive target, the number of incidentally new configurations in one extension is at most $`D=JK B_{\ell-1}`$. For each such configuration choose one realizing full tuple; distinct configurations cannot give the same tuple. The chosen tuple hits one of the $`J`$ possible full targets $`hd`$, and the same fresh-slot pattern argument bounds the new tuples at each such target. The incidental bound does not count the prescribed configuration, which is exactly one.

## The infinite construction

Choose a positive multiple $`T`$ of $`M`$ at least $`D`$. Put

```math
W=\sum_{q\ne q_*}\sum_{h\ge1}\mu(q,h).
```

Choose any multiple $`c`$ of $`M`$ with $`c\ge TW+MD`$, and $`c>0`$. Process primitive targets $`n=1,2,\ldots`$. At stage $`n`$ reserve all primitive targets at most $`n`$ from incidental creation by raising the cutoff to at least $`n`$. First, for each $`q\ne q_*`$, bring $`H(q,n)`$ to $`T`$ by controlled extensions. Its old count is at most $`D`$: before the designated stage it can only have been created incidentally, and an incidental extension cannot hit a primitive target already realized (by the cutoff). The same holds for the old count of the distinguished type. After the other types have been filled, the total contribution at the full target $`n`$ from them is

```math
L_n=T\sum_{q\ne q_*}\sum_{h\mid n}\mu(q,h).
```

This uses $`n/h\le n`$, so all these primitive targets have been processed. The number $`L_n`$ is divisible by $`M`$ and is at most $`TW`$. Bring $`H(q_*,n)`$ to $`(c-L_n)/M`$, an integer at least $`D`$.

Later prescribed configurations are at primitive targets $`>n`$, and later incidental changes are also there. Thus all the counts used for $`R(n)`$ are permanent, and $`R(n)=c`$. Each finite stage adds only finitely many values; the union gives these counts because any tuple uses finitely many values and appears at a finite stage. The union is infinite: a finite set cannot represent every positive target. This proves the theorem.

**Related work.** [Hegarty, Theorem 2.1 and Remark 2.2](https://arxiv.org/abs/0712.4399) concern equivalence-class counts and a distinct-subset-sums route to ordered uniqueness. The theorem above is about ordered counts for zero-total forms, where the full and empty subsets already have equal sums. See also *Prior work and what is new* at the end.

## Sharp divisibility for large constants

In fact the set of attainable constants agrees, for sufficiently large positive integers, with the multiples of $`C_0`$ in the [ordered divisibility note](04-ordered-divisibility.md). Here is a proof of the strengthening (no assertion is being made about which small multiples are attainable).

Call a profile *pure* if it is obtained by grouping all indexed slots into same-sign blocks and taking their sums. Let $`\mu(s)`$ be its ordered allocation count on the labeled blocks. For each primitive pure profile, its sorted vector is a type in $`\mathcal Q`$, and $`\mu(s)=\mu(q,1)`$. Pure profiles have the full absolute weight $`\sum_i|k_i|`$. Thus for such a type $`q`$ no multiplier $`h>1`$ can occur, and adding one configuration of this type at target $`n`$ gives exactly $`\mu(q,1)`$ there as its only forced positive contribution.

We first show that the gcd of these primitive pure increments is exactly $`C_0`$. For any primitive pure profile $`s`$ and fixed $`n>0`$, take a finite set consisting only of generic distinct positive values on $`s\cdot u=n`$, using the controlled extension argument from the empty set. All outputs except those from proportional tuples can avoid $`n`$, and the proportionality multiplier has to be one. Thus $`\mu(s)`$ is a possible finite-set count at any positive $`n`$. The orbit proof of the divisor at $`n`$ coprime to $`p`$ shows $`p^{E_p}\mid\mu(s)`$, where $`E_p=\min_{p\nmid k}v_p(m_k)`$.

For the reverse divisibility, fix $`p`$ and put $`e=E_p+1`$. In the coefficient list repeatedly carry $`p^e`$ equal copies of $`k`$ to $`p^{e-1}`$ copies of $`pk`$, along each signed chain in increasing magnitude. For any finite-variable Laurent sums $`L_k=\sum_iX_i^k`$, the congruence $`L_k^{p^e}\equiv L_{pk}^{p^{e-1}}\pmod {p^e}`$ follows from Frobenius and raising both sides to successive $`p`$-th powers. The carried product therefore agrees modulo $`p^e`$ with the original. The terminal list has a $`p`$-unit type since some original unit multiplicity has valuation $`E_p<e`$; each terminal multiplicity is less than $`p^e`$. At any prime other than $`p`$, scaling ancestral coefficients by powers of $`p`$ preserves the lack of a common divisor. Thus the terminal list is primitive.

Among its $`p`$-unit types choose $`k`$ with minimal multiplicity valuation $`v<e`$, and within its sign smallest magnitude with that valuation. Set one copy of $`k`$ aside in a distinguished group. Carry the remaining list by the ordinary mod-$`p`$ rule until all multiplicities are less than $`p`$, and let each remaining terminal slot form a group. This is a pure profile of the original indexed list. It is still primitive: the distinguished $`k`$ prevents a common $`p`$ factor, and every original coefficient has a descendant scaled by a power of $`p`$.

Calculate its allocation count in the first terminal list, i.e. after the mod-$`p^e`$ carry. By equality of total absolute weight all allocations are same-sign. The distinguished group either receives one copy of $`k`$, or only terms of smaller magnitude of the same sign. In the latter case its sum is a $`p`$-unit, so it uses at least one smaller $`p`$-unit with occupancy not divisible by $`p`$. That type's multiplicity has valuation at least $`v+1`$. The binomial for choosing the occupied slots is divisible by $`p^{v+1}`$ by peeling off one occurrence, so all these allocations vanish modulo $`p^{v+1}`$. In the former case the factor for choosing the distinguished slot has valuation $`v`$. The remaining allocation count is a $`p`$-unit: reduce by the ordinary Frobenius carries on the residual product. Each remaining label has nonzero exponent and there are exactly as many terminal slots as labels, hence each gets one slot, giving a product of factorials of multiplicities less than $`p`$. The combined allocation count has valuation exactly $`v<e`$. The congruence modulo $`p^e`$ transfers this valuation to the original profile count. Together with necessity, this gives a primitive pure increment of valuation $`E_p`$. The singleton increment $`M`$ excludes other common primes. This proves the claimed gcd.

Now repeat the ascending primitive-target schedule. At each $`n`$, for every type not arising from a primitive pure profile, bring its configuration count to the least multiple of $`C_0`$ at or above its current value, using at most $`C_0-1`$ additions. All necessary positive primitive targets at most $`n`$ are reserved from incidental creation. At full target $`n`$ the resulting count is divisible by $`C_0`$: all nonfiller terms are now multiples, and primitive pure terms have multiplier one and a multiple of $`C_0`$ as increment. This count has a uniform bound before filling: these nonfiller configuration counts are at most $`D+C_0-1`$, and the primitive pure counts at their own unfilled target received at most $`D`$ incidental configurations. The bound follows on multiplying by $`\sum_{q,h}\mu(q,h)`$. Earlier pure fillers at smaller targets contribute nothing forced at $`n`$, since their only positive multiplier is one. The semigroup of the primitive pure increments contains every sufficiently large multiple of their gcd $`C_0`$, so any sufficiently large multiple chosen above the uniform bound can be realized by filling the deficit. The necessity of $`C_0`$ follows from the orbit proof. This strengthens the sufficient multiple $`M`$ in the original statement to the optimal large-constant divisor.

## Reviewer's expansions (verification campaign)

**Allocation counts as coefficients.** For a profile $`s=(s_1,\ldots,s_t)`$ with labelled blocks, the allocation count is the coefficient of $`Y_1^{s_1}\cdots Y_t^{s_t}`$ in $`\prod_aL_a^{m_a}`$, where $`L_a=\sum_{j\le t}Y_j^{a}`$ is a Laurent polynomial. Over $`\mathbb Z`$ one has $`L_a^p\equiv L_{pa}\pmod p`$, and $`X\equiv Y\pmod{p^r}`$ implies $`X^p\equiv Y^p\pmod{p^{r+1}}`$. Hence $`L_a^{p^e}\equiv L_{pa}^{p^{e-1}}\pmod{p^e}`$, and every carry step preserves all allocation counts modulo $`p^e`$ (respectively modulo $`p`$ for the ordinary carries). Carries keep the total absolute weight $`\sum|a|m_a`$. A carried block of value $`p^ra`$ is a block of $`p^r`$ original slots of value $`a`$, so the terminal profile is a pure profile of the original list.

**Why the residual terminal allocation is a product of factorials.** Suppose a multiset of same-sign terms equals, as a multiset, the multiset of block values, and an allocation sends the terms into the blocks with the prescribed sums. Every term of the largest magnitude must then go alone into a block of that same value. These terms are as numerous as those blocks, so they fill them exactly. Removing them and inducting on the magnitude shows that the allocation matches equal values bijectively. Hence the number of allocations is $`\prod(\text{multiplicity})!`$. All multiplicities are below $`p`$, so this is a $`p`$-unit.

**The other case.** If the distinguished block (value $`a`$, a $`p`$-unit) does not receive a copy of $`a`$, it receives same-sign terms of smaller magnitude summing to $`a\not\equiv0\pmod p`$. So some $`p`$-unit value $`a'`$ with $`|a'|<|a|$ occurs in it a number $`o`$ of times with $`p\nmid o`$. By the choice of $`a`$, $`v_p(m'_{a'})\ge v+1`$, where $`m'`$ denotes the multiplicities of the first terminal list. The identity $`o\binom{m'_{a'}}{o}=m'_{a'}\binom{m'_{a'}-1}{o-1}`$ shows $`p^{v+1}\mid\binom{m'_{a'}}{o}`$. Grouping these allocations by which slots of value $`a'`$ go into the distinguished block shows that their total is divisible by $`p^{v+1}`$. The first case contributes $`m'_a\cdot(\text{a }p\text{-unit})`$ with $`v_p(m'_a)=v`$. Since $`v<e`$, the congruence modulo $`p^e`$ gives $`v_p(\mu(s))=v=E_p`$.

## Prior work and what is new (verification campaign)

- [Hegarty (2008), Theorem 2.1(ii)](https://arxiv.org/abs/0712.4399): every primitive list with both signs has a unique representation basis inside any half-line, counting **equivalence classes** of representations (two tuples are equivalent when they put the same net coefficient on each value). The proof is a step-by-step greedy construction of the same kind as the controlled extensions above. [Remark 2.2](https://arxiv.org/abs/0712.4399) gives ordered uniqueness when all subset sums are distinct, which never holds for a zero-total list. [Theorem 3.4](https://arxiv.org/abs/0712.4399) prescribes arbitrary class-count functions only for partition-regular lists, which excludes every zero-total list. For zero-total lists, a class at target $`n>0`$ of grouping type $`(q,h)`$ contains exactly $`\mu(q,h)`$ ordered tuples. The class-count theorem therefore does not give a constant ordered count; the type-by-type bookkeeping above is what is added.
- [Táfula (2026), *Infinite Sidon-type sets for zero-sum linear forms*, Monatsh. Math.](https://doi.org/10.1007/s00605-026-02211-4) ([arXiv:2607.20753](https://arxiv.org/abs/2607.20753)) counts tuples with **pairwise distinct** coordinates and proves density/gap restrictions on sets with small counts. It contains no exact-constant existence statement and no treatment of coincident coordinates.
- For $`(1,-1)`$ every positive constant is classical (difference bases), so nothing is new there.
- New as far as we found (queries in the [review report](../../review/reports/p3b.md)): the ordered existence criterion for zero-total lists of length $`\ge3`$, the realization of every large multiple of $`M`$ at **every** positive target, and the identification of $`C_0`$ as the exact divisor of all sufficiently large attainable constants.

## Reproducibility (verification campaign)

The proofs use no computation. `python3 checks/p3b_zero_total_check.py` (SANITY-ONLY, documented in [`checks/REPLAY-P3b.md`](checks/REPLAY-P3b.md)) checks three things: the identity gcd of primitive pure increments $`=C_0`$ on all 105 admissible lists of length $`\le5`$ with $`|k_i|\le6`$; the orbit divisibility; and finite runs of both extension schedules.
