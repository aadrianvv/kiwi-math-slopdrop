# Composite divisors with a cyclic occupancy graph

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3f.md)

## Statement (added in the verification campaign)

This is part of the mixed-sign case of [Sárközy–Sós (1997), §7, Problem 7.1, p. 145](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=17). Coefficient lists are indexed, $`R_A(n)`$ counts **ordered** tuples from an infinite $`A\subseteq\mathbb Z_{>0}`$ with repetition allowed, and $`C_0`$ is the divisor of the [divisibility note](04-ordered-divisibility.md), which divides every eventual constant. The group of notes proves:

1. *(Universal fixed-target congruence, [certificate note](universal-carry-certificate.md).)* For any indexed mixed-sign primitive list, a prime $`p`$, $`e\ge1`$ and $`n>0`$: $`p^e\mid R_A(n)`$ for **every** finite $`A`$ if and only if $`d_{p,e}\nmid n`$, where $`d_{p,e}`$ is the gcd of the list after carrying modulo $`p^e`$.
2. *(One positive coefficient, [prime-carry note](mixed-sign-prime-carries.md).)* If an admissible list has exactly one positive coefficient $`b`$, negative total $`L>b`$, $`C_0=p`$ prime, and the mod-$`p`$ terminal list $`(b,-q_1,\dots,-q_t)`$ with gcd $`g`$ satisfies $`(g-1)(S-B)<\min_iK_i`$ (notation there), then the eventual constants include every sufficiently large multiple of $`p`$ and are all multiples of $`p`$.
3. *(Composite family, this note.)* For each of the three explicit families below (parameters $`p,e,t`$ as stated, $`e`$ large where required), the eventual constants include every sufficiently large multiple of $`C_0=Pt`$, each realized at **every** $`n\ge1`$, and all eventual constants are multiples of $`Pt`$. So $`C_0`$ is sharp for large constants in families where $`C_0`$ is composite and greater than 1, which [the arbitrary-arity note](05-signed-families.md) does not cover.

The sentences about a "full occupancy criterion" with a "same-rank positive feedback loop" are remarks about a method, not about representation counts. The criterion is not defined in this repository. What is proved, in the sections on the cycle, is concrete: a specific pure profile has increment of $`p`$-valuation $`t`$ (resp. $`\nu_p((Lt)!)`$) below $`e`$, and its strict placement admits an exchange giving a second source of the same type whose base grows along every positive repair ray. This is why the proof uses certificate fillers and a single-source repair, not a general multi-source scheduling test.

The theorem uses safe filler profiles at the higher prime powers and the [single-source scheduling lemma](composite-scheduling.md) at the remaining first power of $`p`$.

## The family

Choose a prime $`p`$, an integer $`e\ge2`$, and $`1<t<p`$. Write $`P=p^e`$, $`a=P-1`$, and $`B=P-p-1`$. Require $`\gcd(t,a)=1`$. Choose distinct positive integers $`B_1,\ldots,B_\ell`$ satisfying

```math
\sum_i B_i=B,\qquad t B_i<P.
```

Use the signed coefficient list with positive weights $`PtB_i`$, $`Pt`$ copies of $`-a`$, and $`(p-1)t`$ copies of $`-aP`$.

**Theorem.** Every sufficiently large multiple of $`Pt`$ occurs as the ordered constant at every positive target for this form. Every finite positive eventual constant is a multiple of $`Pt`$. If $`e>t`$, the full occupancy criterion has a same-rank positive feedback loop.

For example, $`p=5,\ t=3`$ and any odd $`e\ge5`$ are permitted. For each fixed $`p,t`$, the distinct parts can be chosen for large enough $`P`$ by using $`t+1`$ successive positive integers and adding the remainder of the desired subtotal to the largest. Their sizes are $`B/(t+1)+O(t)`$. At $`p=5,\ t=3,\ e=5`$, use $`(778,779,780,782)`$. The universal modulus in that example is $`9375`$.

## The universal modulus and useful carries

The signed total is negative. Positive subset sums are $`Pt\sum_{i\in I} B_i`$, with $`0<\sum_{i\in I}B_i<a`$ for nonempty $`I`$ and $`\gcd(Pt,a)=1`$. Thus no nonempty zero-sum submultiset exists. Primitivity follows from $`\gcd(a,B)=1`$.

In the [universal prime-carry divisor](04-ordered-divisibility.md), the $`p`$-unit type is $`-a`$, with multiplicity $`Pt`$. For any prime $`q\mid t`$, both negative types are $`q`$-units and their multiplicities have minimum $`q`$-valuation $`\nu_q(t)`$. At a prime not dividing $`Pt`$, either $`-a`$ is a unit with unit multiplicity or a positive type is a unit with multiplicity one, using $`\gcd(B,a)=1`$. Consequently the universal divisor is $`C_0=Pt`$.

Modulo $`p`$, the $`Pt`$ raw negative slots of weight $`-a`$ carry to $`t`$ slots of weight $`-aP`$. The $`(p-1)t`$ anchors at that weight combine with these $`t`$ slots to produce $`t`$ slots of weight $`-aPp`$. The terminal gcd is $`P`$, since $`\gcd(a,B)=1`$, $`p\nmid B`$, and $`p\nmid t`$. The normalized low source is

```math
S=(tB_1,\ldots,tB_\ell,(-ap)^{[t]}).
```

Here the bracketed superscript records multiplicity. For $`2\le h\le e`$, the mod-$`p^h`$ carry stops on the raw chain at exponent $`e-h+1`$, with $`tp^{h-1}<p^h`$ slots. The anchors do not carry since $`(p-1)t<p^2`$. The terminal gcd is $`p^{e-h+1}`$. If $`q\mid t`$, write $`f=\nu_q(t)`$. For $`1\le h\le f`$ the mod-$`q^h`$ terminal gcd is at most $`q^f`$. The raw and anchor weights are in different signed $`q`$-chains, since $`P`$ is not a power of $`q`$. In the raw chain, the initial multiplicity has $`q`$-valuation $`f`$, and any successive incoming carry before exponent $`f`$ decreases that valuation by one. Thus a surviving raw type appears by exponent $`f`$.

## Filler profiles and the single repair type

Use all primitive pure fillers. Also use the sign-homogeneous certificate profiles of the [prime-carry theorem](universal-carry-certificate.md#the-universal-modulus-at-a-fixed-target) for $`p^h`$ with $`2\le h\le e`$ and $`q^h`$ with $`q\mid t,\ 1\le h\le\nu_q(t)`$. Such a profile of gcd $`g`$ has increment with valuation below $`h`$ at the relevant prime. All the certificate gcds are less than $`a`$, and all positive types in every certificate remain singleton labels. The latter holds because distinct original positives do not carry, and the certificate only sets aside a slot and carries ordinary equal-weight groups.

Each certificate profile $`s=gS'`$ is safe. Every negative coordinate of $`S'`$ is a multiple of $`a`$. A negative proportional multiplier would require a positive net multiple of $`a`$, forbidden by the positive subset calculation. For a positive multiplier $`j\le g`$ in a full or proper subform, each fresh positive label needs a positive slot, so all original positive slots are used there. Summing the net coefficients at those labels and reducing modulo $`a`$ gives

```math
j(PtB/g)\equiv PtB\pmod a.
```

Since $`PtB/g`$ is a unit modulo $`a`$, this means $`j\equiv g\pmod a`$. Only $`j=g`$ is possible. It requires the complete pure arrangement by absolute weight, so adds only the intended fixed full tuples and no fixed essential proper tuple.

Write $`D(n)`$ for the gcd of the increments from fillers whose gcd divides $`n`$. Using the standing hypotheses $`\gcd(t,a)=1`$ and $`p\nmid t`$, primitive fillers give $`D(n)\mid Pt`$. If $`p^h\mid D(n)`$ for $`h\ge2`$, or if $`q^h\mid D(n)`$ with $`q\mid t`$, the corresponding certificate has to be incompatible. The universal congruence gives the required divisibility at $`n`$ directly. Only the low mod-$`p`$ count, at targets divisible by $`P`$, can need repair. None of the fillers introduces an intended tuple witnessing that type: a strict low witness requires a sign tie and a primary low witness has every net coefficient divisible by $`P`$. These fillers are pure and their profile gcds are below $`P`$.

For a block repairing the source $`S`$ at a positive base, the multiplier again satisfies $`j\equiv P\pmod a`$ by the same positive-label argument. The only possible positive multipliers are $`j=1,P`$, and negative multipliers are impossible. At $`j=P`$, all slots are used purely and there is no competing strict low witness. At $`j=1`$, the positive slot assigned to label $`tB_i`$ must be $`PtB_i`$ by its distinct residue modulo $`a`$. That label ties $`tB_i<P`$ raw negative slots, so cannot use any anchor. Each of the $`t`$ negative labels uses exactly $`p<P`$ raw slots. The entire old context is therefore the anchors and precisely

```math
Pt-tB-pt=t
```

raw slots. In a second strict witness all positive labels and ties stay put. Any alternate negative label needs $`p`$ raw slots at a single value. Because $`t<p`$, the old context cannot furnish one, and the $`t`$ fresh negative labels must all be used. This is the intended source up to permutations of its equal weights. No primary alternative fits the sign tie. The same statements hold for monitored proper subforms by dropping a subset of the old context.

Thus the only included ordered source type introduces no unintended positive-base witness at a fixed site. Its increment is $`t!`$, a unit modulo $`p`$. The [single-source scheduling proof](composite-scheduling.md) gives the common count on all positive targets. The necessary divisor is the universal modulus computed above.

## The full occupancy really does cycle

Consider the pure profile keeping all positive slots separate and grouping the raw negatives into $`t`$ groups of size $`P`$, while keeping the $`(p-1)t`$ anchors separate. It has $`pt`$ negative labels of coefficient $`-aP`$ and therefore profile gcd $`P`$. Its increment is

```math
\frac{(pt)!}{t!}\frac{(Pt)!}{(P!)^t}.
```

Each negative group receives one anchor or $`P`$ raw slots, which gives this exact factorization. The second factor is a $`p`$-unit by the no-carry digit sum or directly by Legendre's formula. The first has valuation $`t`$, since $`pt<p^2`$ and $`t<p`$. If $`e>t`$, this profile has nonzero increment modulo $`p^e`$ and is active in the full occupancy test.

A strict placement of the primitive profile ties $`tB_i`$ raw slots at each positive label and puts one at each of its $`pt`$ negative labels, leaving $`t`$ raw slots old. Exchanging a fresh negative label with one of those old raw slots produces a distinct source of the same type at the same fixed site. Its base grows positively along any strictly positive repair ray because the removed fresh coefficient is negative. This is the genuine occupancy loop bypassed by the certificate fillers.

An exact grouped-count check computed the carry gcds and slot budgets for 116 admissible parameter choices, including 32 with $`e>t`$. The proof above establishes the infinite result. *(Verification campaign: this check and the two below were not bundled; see the Reproducibility section.)*

## Arbitrary fixed complementary factor

The restriction $`t<p`$ can be removed. Fix any prime $`p`$ and any $`t>1`$ coprime to $`p`$. Set $`j=p-1`$, pick a power $`L=p^s>t`$, and set $`\Delta=j(L-1)+1`$. Choose $`e`$ arbitrarily large subject to

```math
e\equiv1\pmod{\mathrm{ord}_q(p)}
\quad\text{for every prime }q\ne p\text{ dividing }t\Delta.
```

Write $`P=p^e,\ a=P-j,\ B=P-jL-1`$. For all sufficiently large such $`e`$, $`0<B<a`$ and $`P/2<a<P`$. Also $`a\equiv1\bmod q`$ at each prime dividing $`t\Delta`$, including $`p`$ if it occurs, and $`\gcd(a,B)=\gcd(a,\Delta)=1`$. Use distinct positive parts $`B_i`$ of $`B`$ with $`tB_i<P`$, which exist by the same construction. Use positive coefficients $`Pt B_i`$, $`Pt`$ raw negative copies of $`-a`$, and $`(L-1)t`$ copies of $`-aP`$.

The same conclusion holds, with universal divisor $`Pt`$ and every sufficiently large multiple attained at all positive targets. This proof applies for arbitrarily large $`e`$ in the progression for *any* fixed $`t`$ coprime to $`p`$. If $`t\ge p-1`$ and $`e>\nu_p((Lt)!)`$, its full occupancy criterion has a same-rank positive feedback loop.

For the proof, the primitivity, zero-subset, and universal modulus arguments are unchanged. At mod $`p`$ the raw weights and anchors become $`Lt`$ copies at $`-aP`$ before the final carries. If $`t=\sum_i\alpha_i p^i`$ is the base-$`p`$ expansion, the terminal gcd is $`P`$ and the normalized negative source groups are $`\alpha_i`$ copies of $`-aL p^i`$. The source is primitive because the positive part sum is $`tB`$, with $`\gcd(a,t B)=1`$ and $`p\nmid t B`$. The total positive multiplicities stay distinct.

For $`2\le h\le e`$, the first raw-chain exponent that retains a nonzero multiplicity after the mod-$`p^h`$ carry is $`e-h+1`$. Its incoming count is $`t p^{h-1}`$, which has nonzero remainder modulo $`p^h`$ even if some of it carries further. It is below the anchor exponent. The terminal gcd is therefore $`p^{e-h+1}`$ as before. For $`q\mid t`$ and $`h\le \nu_q(t)`$, the bound $`g_{q,h}\le q^{\nu_q(t)}`$ follows as before on the raw $`q`$-chain. All these certificate gcds are $`<a`$ for large $`e`$. They give safe fillers with only singleton positives by the argument above, and they remove all nonautomatic congruences except the low mod-$`p`$ one.

For the low source, the positive multiplier is congruent to $`P\bmod a`$. Its only possibilities in $`[1,P]`$ are $`j`$ and $`P`$. The negative-multiplier exclusion still uses $`0<\sum_{i\in I} B_i<a`$. At the strict multiplier $`j`$, each positive source label $`t B_i`$ must use its matching positive slot because their residues $`j t B_i\pmod a`$ are distinct. Its tie has raw size $`tB_i<P`$. Each negative label has raw size $`j L p^i<P`$, for large $`P`$. The omitted raw stock has size

```math
Pt-tB-jLt=t.
```

No alternate negative label can be at an old value because it would need at least $`j L>t`$ raw slots. All alternate groups must exhaust the same $`jLt`$ raw slots on the fresh negative labels. Every such label has positive capacity, so each must be used. The number of groups equals the number of labels, so the use is bijective and matches group sizes. The only other multiplier is the primary one, which cannot occur on a strict tuple because of the sign ties, and conversely. This establishes rigidity also for proper witnesses. The mod-$`p`$ increment $`\prod_i\alpha_i!`$ is a unit. The [single-source scheduling proof](composite-scheduling.md) now supplies the full constant.

For the cycle, use the pure profile with $`Lt`$ negative labels of weight $`-aP`$, allowing each label either one anchor or $`P`$ raw slots. Its increment is $`(Lt)!/t!`$ times $`(Pt)!/(P!)^t`$. By Legendre, the valuation of the latter factor is $`\nu_p(t!)`$, so the total valuation is $`\nu_p((Lt)!)`$. Its strict placement ties $`tB_i`$ at the positive labels and places $`j`$ raw slots at each negative label. As before $`t`$ raw slots remain old. When $`j\le t`$, those old slots can replace a fresh group of size $`j`$ in an alternative witness and give a growing positive base. The profile is active when $`e`$ exceeds the displayed valuation. In particular $`p=2`$ gives this construction and a genuine cycle for every fixed odd $`t`$ and arbitrarily large $`e`$.

Exact grouped-count checks for 46 further parameter choices with $`2\le p\le7`$ and $`2\le t\le17`$ confirmed the progression, the carry gcds at sampled high exponents and all complementary prime powers, and the low negative total.

## Every sufficiently large exponent, without a progression restriction

Fix any prime $`p`$ and any $`t\ge1`$ coprime to $`p`$. Choose a fixed power $`L=p^s>t`$, and set $`M=\mathrm{rad}(t)`$, with $`M=1`$ at $`t=1`$. Given $`e`$ and $`P=p^e`$, use the unique $`j\in[1,pM]`$ satisfying

```math
j\equiv1\pmod p,\qquad j\equiv P-1\pmod M.
```

Set

```math
a=P-j,\qquad B=P-j(L+1).
```

For every sufficiently large $`e`$, we have $`0<B<a`$ and $`P/2<a<P`$. Also

```math
\gcd(a,Pt)=1,\qquad \gcd(a,B)=\gcd(P-j,jL)=1.
```

The first assertion follows from $`a\equiv-1\pmod p`$ and $`a\equiv1\pmod M`$. For the second, $`\gcd(P-j,j)=1`$ since $`p\nmid j`$, and $`L`$ is a power of $`p`$.

Use distinct positive parts $`B_i`$ of $`B`$ with $`tB_i<P`$, then the same positive weights $`PtB_i`$, $`Pt`$ raw negative copies of $`-a`$, and $`(L-1)t`$ copies of $`-aP`$. The conclusion holds for every sufficiently large $`e`$, and this family has a cyclic active full occupancy for all sufficiently large $`e`$, including $`t=1`$.

In the preceding proof, $`B`$ is replaced by $`P-j(L+1)`$, and $`j`$ now depends on $`e`$ but is bounded by the fixed constant $`pM`$. The carry computations and the safe filler congruences are unchanged. At the strict multiplier $`j`$, the source consumes $`tB`$ raw slots in the positive ties and $`jLt`$ in the negative groups. The spare raw stock is now exactly

```math
Pt-tB-jLt=jt.
```

The smallest required negative group has size at least $`jL>jt`$, and every group has size less than $`P`$ for large $`e`$. Hence the larger spare stock does not introduce alternatives to the low mod-$`p`$ witness. At a positive source label, the residue $`jt B_i\bmod a`$ still selects its original positive slot uniquely, since $`jt`$ is a unit modulo $`a`$. These observations give the same rigidity proof, so the [single-source selective repair](composite-scheduling.md) gives $`C_0=Pt`$ and all sufficiently large multiples are attained.

For the cyclic full occupancy profile, the increments and factorial valuation are unchanged, since they depend on $`P,L,t`$ and on the positive weights being distinct. This time $`jt\ge j`$, so the spare raw stock always suffices for an exchange with a fresh group of size $`j`$. This proves the cycle for every $`e>\nu_p((Lt)!)`$ large enough for the slot inequalities. In particular there is no restriction on the odd part of $`2^e t`$, and no residue restriction on $`e`$ after its threshold.

The CRT choice, coprimality, positive split, and spare-slot inequalities were also checked for 790 parameter choices in the no-progression version.

## Prior work and what is new (verification campaign)

The necessary divisor $`C_0`$ is that of the [divisibility note](04-ordered-divisibility.md). The congruence $`L_k^{p^e}\equiv L_{pk}^{p^{e-1}}\pmod{p^e}`$ is the standard lifting of Frobenius, and the affine-block and greedy scheduling technique is that of [Hegarty (2008)](https://arxiv.org/abs/0712.4399) and Nathanson; see [the arbitrary-arity note](05-signed-families.md#prior-work-and-what-is-new-verification-campaign). The universal fixed-target congruence and its converse, the one-positive repair theorem, and the exact large-constant spectrum $`Pt\mathbb N`$ (sufficiently large) for these explicit repeated mixed-sign lists are not in the sources checked: Hegarty 2008, Nathanson 2007/2008, Rué 2013, Rué–Spiegel 2020, Kiss–Sándor 2023/2025, Táfula 2026, and the searches in the [report](../../review/reports/p3f.md). The families are constructed to exhibit sharpness of a composite $`C_0`$; they are not a classification.

## Reproducibility (verification campaign)

The proofs use no computation. The grouped-count checks quoted above (116, 46 and 790 parameter choices) are not bundled in this repository. In their place, `python3 checks/p3f_composite_check.py` (SANITY-ONLY, standard library, about 7 s; see [`checks/REPLAY-P3f.md`](checks/REPLAY-P3f.md)) recomputes, for 10 parameter choices of the first family and 94 of the no-progression family, primitivity, zero-sum freeness, $`C_0=Pt`$, all carry gcds, the slot budgets, the multiplier sets and the cycle valuation, including the stated example. It does **not** cover the progression family of the middle section. It also tests the universal congruence and the one-positive reduction on random finite sets.
