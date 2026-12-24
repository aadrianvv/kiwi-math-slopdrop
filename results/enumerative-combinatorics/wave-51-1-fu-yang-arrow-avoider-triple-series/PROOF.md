> **ID:** `Wave 51.1` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [arXiv:2607.04094](https://arxiv.org/abs/2607.04094)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-arrow-triple-series.py`](checks/check-arrow-triple-series.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Question: Fu–Yang, arXiv 2607.04094v2, §6 (after Table 2). Decomposition: Archer–Laudone, arXiv 2603.04218, Theorem 3.5 (Fu–Yang Lemma 2.2). The same theorem (an exact polynomial-time state recurrence through this decomposition for both occurrence distributions, joint distribution included, with the Catalan and large Schröder specializations) is in Z. He, Zenodo 10.5281/zenodo.24668598 (created 2026-11-30 05:40 UTC). Retained scope beyond that record: the algebraic first-moment system and the asymptotics E[#132] ~ K n^(5/2), E[#312] ~ K' n^(3/2). No closed form for either bivariate series is given.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (known result for the recurrence: the same theorem is in Z. He, Zenodo 10.5281/zenodo.24668598, 30 Nov 2026; first-moment asymptotics retained) — [report](../../../review/reports/wave-51-1.md)

---

# First-moment asymptotics for 132 and 312 occurrences on (12;1→3)-avoiders

**Theorem.** Both bivariate generating functions requested in [Fu–Yang, §6](https://arxiv.org/html/2607.04094v2#S6) are determined by the fixed six-parameter coefficient recurrence below. It simultaneously computes the joint distribution of the two statistics, for every length and without generating the avoidance class. The coefficient arithmetic uses polynomial time and space in the maximum length (coarse worst-case bounds). No algebraic closed form in x and q is asserted or needed for the coefficient calculation.

Let α=(12;1→3). For a nonempty α-avoiding permutation σ of length n, split it as L n R at its maximum. The state a,b,i,l,x,j consists of:
- a and b: occurrences of 132 and 312 not using n;
- i: total inversions, l: length of L;
- x: increasing pairs from L to R, j: increasing pairs inside R.

Write D_n for the multiset of such states, or equivalently their multiplicity table. Its only state at n=1 is (0,0,0,0,0,0), of multiplicity 1. Treat the empty member separately with both pattern statistics zero.

1. For each state (a,b,i,l,x,j) in D_(n−1), add its multiplicity to state (a+x,b+j,i,n−1,0,0) in D_n.
2. For each k=1,...,n−1, set e=n−k. Take a state (a,b,i,l,x,j) in D_k and (A,B,I,L,X,J) in D_e; set r=k−l−1 and R=e−L−1. Add the product of those multiplicities to

```math
\left(a+A+(e-1)x+l(I+L),\
b+B+(e-1)(j+r),\
i+I+(e-1)r+e,\
l+L,\
x+X+l(R+1),\
j+J+r\right).
```

The two required series are $`1+\sum_{n\ge1}z^n\sum_{(a,b,i,l,x,j)}D_n(a,b,i,l,x,j)q^{a+x}`$ and its counterpart with $`q^{b+j}`$. Here z is Fu–Yang's series variable x.

## Why the recurrence works

Use the unique decomposition of Archer–Laudone, Theorem 3.5, as stated in Fu–Yang's Lemma 2.2. Either σ is an avoider followed by a new maximum (step 1), or write τ=U k V, take η of size e and form σ=U η' V k, where η' has values shifted up by k. Both τ and η are α-avoiders and the original pair is recovered by the last value k. In σ the values from η' exceed every value outside it.

The left size in σ is l+L. Across its maximum, an increasing pair from within η' contributes X, one from U to V contributes x, and one from U to the portion of η' right of the maximum or to k contributes l(R+1). The increasing pairs after the maximum come from the right part of η' or from V k, giving J+j+r. On inversions, moving k to the end removes r, and η' adds e(r+1) against V k, besides its own I. These are the fourth through sixth and third coordinates, respectively.

For 132, the triples entirely outside η' contribute a (k is now last and largest, so cannot participate). The triples entirely inside η' contribute A+X. With two entries inside η', their roles must be the last two entries in an inversion, and the first must come from U, giving l I. With exactly one entry in η', it must be the middle and largest, between an increasing pair U→V k, giving e(x+l). Thus the total is $`(a+A+X)+lI+e(x+l)`$. To record a rather than the total, subtract the new x, giving the first coordinate in step 2.

For 312, triples entirely outside η' contribute b, and those entirely inside contribute B+J. With exactly one entry from η' it must be the first, followed by an increase in V k: e(j+r) choices. Two entries from η' would require the one small entry between them in position, which is impossible. Subtract the new j to obtain the second coordinate. Appending a new maximum in step 1 does not add either kind of triple; formerly maximum-using triples enter the recorded counts. This proves both formulas and the joint refinement.

Each record has two coordinates O(n³), three O(n²), and one O(n), hence O(n^13) possible states. The convolutions through n≤N take O(N^28) additions and multiplications by the crude Cartesian-product bound; counts have O(N) bits because the total class counts are large Schröder numbers and grow at most exponentially. This is a fixed-dimensional coefficient algorithm, not a sum over all permutations.

## Table check and prior boundary

Direct Foata-inverse arrow avoidance and occurrence counting independently reproduce every joint state for n≤8. For example, the 312 polynomial at n=5 is $`42+15q+13q^2+10q^3+5q^4+2q^5+3q^6`$, after which coefficients are zero. The arXiv HTML rendering of Table 4 shows extra values after degree six in that row; our claim is about the coefficients, not about whether the extra entries originated in the authors' PDF or its conversion. Both series specialize to the previously known Catalan and large Schröder counts at 0 and 1, respectively. Neither those specializations, nor the Av(321) arrow-occurrence table, are new claims here. The exact all-length distribution recurrences and short independent verifier are the contribution. Targeted searches by title, arXiv ID, named series, and public proof PR registry turned up the posed calculation but no prior matching recurrence; pre-Wave51 internal scan found no target match. *(Verification campaign: a matching recurrence does exist in an earlier record; see "Prior work and what is new" below.)*

## The two expected counts have different powers of n

Here is a further extraction from the recurrence. For each of the six state coordinates, and for the right length r=n−l−1, let the corresponding capital letter denote its total over all avoiders, with generating functions in z and zero constant term. Let $`T`$ count the nonempty avoiders, and write $`\Theta=z\,d/dz`$. Summing the recurrence gives

```math
\begin{aligned}
T&=z+zT+T^2,& (1-2T)R&=T^2,& (1-2T)L&=z\Theta T,\\
(1-2T)J&=TR,& (1-2T)X&=L(R+T),\\
(1-z-2T)I&=R(\Theta T-T)+T\Theta T,\\
(1-z-2T)A&=zX+X(\Theta T-T)+L(I+L),\\
(1-z-2T)B&=zJ+(J+R)(\Theta T-T).
\end{aligned}
```

For example, the factor e−1 on the right operand is marked by $`\Theta T-T`$. The desired total pattern counts are $`A+X`$ and $`B+J`$. These equations in particular give explicit algebraic first-moment generating functions, even without the full distribution recursion.

Put $`\rho=3-2\sqrt2`$, $`D=\sqrt{1-6z+z^2}`$, $`w=\sqrt{1-\rho^2}`$, and $`c=\sqrt2\,\rho`$. Since $`T=(1-z-D)/2`$, we have $`1-z-2T=D`$, $`D\sim w\sqrt{1-z/\rho}`$, $`\Theta T\sim c/D`$, $`R(\rho)=1`$, $`T(\rho)=\sqrt2-1`$, and $`J(\rho)=1+\sqrt2`$. Also $`L\sim c/D`$, $`X=O(D^{-1})`$, and $`I\sim \sqrt2 c/D^2`$. Thus $`A+X\sim\sqrt2 c^2/D^4`$ and $`B+J\sim (2+\sqrt2)c/D^2`$. The functions have convergent Laurent expansions in D near $`\rho`$. There is no competing singularity on $`|z|=\rho`$: the other root of $`D^2`$ is $`1/\rho`$, and a zero of $`1-2T=z+D`$ would satisfy $`z=1/6`$, where the analytic branch gives a positive denominator.

The local square-root coefficient estimate gives $`[z^n]T\sim (w/(4\sqrt\pi))\rho^{-n}n^{-3/2}`$. Transferring the indicated poles and dividing by this count shows that under the uniform law on length-n avoiders,

```math
\mathbb E[\#132]\sim \frac{4\sqrt{2\pi}\, c^2}{w^5}n^{5/2},
\qquad
\mathbb E[\#312]\sim \frac{4\sqrt\pi(2+\sqrt2)c}{w^3}n^{3/2}.
```

In each case the relative error is $`O(n^{-1/2})`$ by the next exponent in the local expansion. This companion contrast comes from the same recurrence and is not scored as a separate slot.

## Prior work and what is new (verification campaign, 2026-12)

The question is Fu–Yang, [arXiv 2607.04094v2](https://arxiv.org/abs/2607.04094v2) (22 Sep 2026), §6: "It might be of independent interest to calculate $`S^{132}(q,x)`$, $`S^{312}(q,x)`$, and investigate the Tables 3 and 4". The decomposition is Archer–Laudone, [arXiv 2603.04218](https://arxiv.org/abs/2603.04218), Theorem 3.5, as restated in Fu–Yang's Lemma 2.2; the specializations at q = 0 (Catalan, Fu–Yang Theorem 3.2) and q = 1 (large Schröder, Archer–Laudone Theorem 3.5) are theirs.

The same theorem is in Z. He, *Classical occurrence counts on arrow avoiders*, Zenodo [10.5281/zenodo.24668598](https://doi.org/10.5281/zenodo.24668598) (record created 2026-11-30 05:40 UTC): Theorem 1 there determines both series coefficient by coefficient by a state recurrence through the same last-value decomposition (state: side lengths, increasing pairs across and right of the maximum, all increasing pairs, and the two occurrence counts; update rule (4) there), notes that the full state gives the joint distribution, counts polynomially many states, and rederives both specializations. The state coordinates differ from this file's (inversions and occurrences not using the maximum here), but the recurrence is the same in substance, and both have been checked against exhaustive enumeration. So the headline recurrence is a known result and this file gives an independent derivation of it.

What this file adds beyond that record: the algebraic system for the six first-moment generating functions and the resulting asymptotics $`\mathbb E[\#132]\sim \frac{4\sqrt{2\pi}\,c^2}{w^5}n^{5/2}`$ and $`\mathbb E[\#312]\sim\frac{4\sqrt\pi(2+\sqrt2)c}{w^3}n^{3/2}`$. No earlier source for these was found (negative search result; queries in the review report). Neither this file nor the record gives a closed form for $`S^{132}`$ or $`S^{312}`$.

## Reproducibility

`python3 checks/check-arrow-triple-series.py` (standard library only; about 0.5 s) compares every joint state of the recurrence with exhaustive enumeration of arrow avoiders for n ≤ 8, prints the 132 and 312 distributions for n ≤ 7 (equal to Fu–Yang's Tables 3 and 4 for n ≤ 6) and the state counts and totals for n ≤ 10 (totals 1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098), and checks the six first-moment recursions against the state totals through n = 10. Computation role: SANITY-ONLY (the recurrence and the moment system are proved in the text).
