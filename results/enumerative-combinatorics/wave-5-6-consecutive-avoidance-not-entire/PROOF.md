> **ID:** `Wave 5.6` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2012
> **Target / Source:** [Elizalde–Noy, arXiv:1210.6061, Q7.2](https://arxiv.org/abs/1210.6061)
> **Verification Status:** ✅ Lean 4 checks the full ranked result and pole conclusions · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Negative answer in the pure u=0 setting of Elizalde–Noy Q7.2 (distinct from Ehrenborg’s meromorphic continuation).
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25035614](https://doi.org/10.5281/zenodo.25035614)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication. The accompanying Lean 4 formalization is original to this project.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-5-6.md)

---

# A negative answer to Elizalde–Noy Question 7.2

**Theorem.** For the consecutive pattern σ=254163, the reciprocal of the exponential generating function counting σ-avoiding permutations is not entire. Its Taylor series at zero has finite radius at most 8, and at its negative real boundary there is a pole. In particular, this is a counterexample for pure avoidance, not a weighted-occurrence specialization.

## Statement and notation

A permutation $`\pi\in S_n`$ contains the *consecutive* pattern $`\sigma\in S_m`$ at position $`i`$ if $`\mathrm{st}(\pi_i\pi_{i+1}\cdots\pi_{i+m-1})=\sigma`$, where st is relative-order standardization; $`c_\sigma(\pi)`$ is the number of such positions. Following Elizalde–Noy ([Adv. in Appl. Math. 49 (2012) 351–374, arXiv:1210.6061](https://arxiv.org/abs/1210.6061)), $`P_\sigma(u,z)=\sum_{n\ge0}\sum_{\pi\in S_n}u^{c_\sigma(\pi)}z^n/n!`$ and $`\omega_\sigma(u,z)=1/P_\sigma(u,z)`$; thus $`P_\sigma(0,z)`$ is the EGF of $`\sigma`$-avoiding permutations. **Question 7.2** of Elizalde–Noy (§7, verbatim): *"Is $`\omega_\sigma(0,z)`$ an entire function for every pattern $`\sigma`$?"* The overlap set is $`O_\sigma=\{d\in[1,m-1]:\mathrm{st}(\sigma_1\cdots\sigma_{m-d})=\mathrm{st}(\sigma_{d+1}\cdots\sigma_m)\}`$ (we call its elements *shifts*). A $`k`$-cluster of length $`n`$ is a pair $`(\pi;i_1<\dots<i_k)`$ with $`\pi\in S_n`$, each $`i_j`$ the start of an occurrence of $`\sigma`$, $`i_1=1`$, $`i_k=n-m+1`$ and $`i_{j+1}-i_j\in O_\sigma`$ (equivalently: consecutive marked occurrences overlap and every entry is covered); $`r(n,k)`$ is their number and $`R_\sigma(t,z)=\sum_{n,k}r(n,k)t^kz^n/n!`$.

The theorem answers Question 7.2 negatively for $`\sigma=254163`$; the later sections give infinitely many further counterexamples (every even length $`m\ge6`$, and a set of lengths of natural density one).

## Proof

Write st for relative-order standardization. By the Goulden–Jackson cluster formula (the [Elizalde–Noy paper](https://arxiv.org/abs/1210.6061), Theorem 1.1, adapting Goulden–Jackson, *Combinatorial Enumeration*, Thm 2.8.6), the reciprocal is

```math
\omega\sigma(0,z) = 1 - z - R\sigma(-1,z), \\
R\sigma(t,z) = \sum_n \sum_k r(n,k) t^k z^n/n!,
```

where r(n,k) counts permutations with a marked cluster of k occurrences, not necessarily all occurrences marked. An n-entry cluster for a pattern of length m has first marked occurrence starting at 1, last ending at n, and successive marked occurrences overlap. A shift d between successive starts must satisfy st(σ[1..m−d]) = st(σ[d+1..m]).

For σ=254163 the shift set is exactly {3,5}. The length-three prefix 254 and suffix 163 both standardize to 132; length one is automatic. The length-two prefix 25 increases while suffix 63 decreases. At length four the prefix and suffix standardize to 2431 and 3142. At length five they standardize to 24315 and 43152. This checks every shift. As both shifts are odd, a cluster with k marks and length n satisfies n−6 ≡ k−1 (mod 2). Thus every cluster of a given length has the same sign at t=−1, and

```math
|[z^n] R\sigma(-1,z)| = (\sum_k r(n,k))/n!.
```

To produce exponentially large normalized coefficients, repeat the eight symbols

```math
3\;6\;5\;2\;7\;4\;1\;8
```

periodically. The six-symbol window starting at the first position and the six-symbol window starting at the fourth both standardize to 254163. For ℓ≥1, take the initial n=8ℓ+1 symbols, and mark the starts at positions 8j+1 and 8j+4 for j=0,…,ℓ−1. These starts have alternating gaps 3,5 and the final marked window ends at n. The repeated symbol at different copies is not an issue: if symbol a is smaller than symbol b, assign all positions carrying a smaller permutation values than every position carrying b, with positions carrying each single symbol ranked arbitrarily. Each marked window contains six distinct symbols and keeps the desired order. If n_i is the number of copies of symbol i, there are exactly ∏_{i=1}^8 n_i! such assignments of the ranks 1,…,n. Every such permutation, with this set of marks, is counted.

Consequently, for every n=8ℓ+1,

```math
|[z^n] R\sigma(-1,z)| \ge (\prod_i n_i!)/n! \ge 8^{-n},
```

the last inequality because the multinomial coefficient n!/∏ n_i! counts just one class of the 8^n words on eight symbols. By Cauchy–Hadamard, the radius of ωσ(0,z) at zero is at most 8. This suffices to answer Question 7.2.

For the pole assertion, the sign parity says that ωσ(0,−z)=1+z+Σ_n (Σ_k r(n,k))z^n/n! has nonnegative coefficients (the coefficient of $`z^n`$, $`n\ge2`$, is $`-(-1)^n\sum_k(-1)^kr(n,k)/n!`$ and $`(-1)^k=(-1)^{n-m+1}=(-1)^{n+1}`$). It has positive radius since the avoidance EGF is analytic near zero and takes value 1 at zero (directly: there are at most $`2^n`$ mark sets, so $`\sum_kr(n,k)\le2^nn!`$ and the radius is at least 1/2). By Pringsheim’s theorem (a power series with nonnegative coefficients and finite radius $`\rho`$ is singular at $`z=\rho`$) its finite positive radius is a real singularity. [Ehrenborg](https://www.ms.uky.edu/~jrge/papers/Ehrenborg_On_the_generating_function_for_consecutively_weighted_permutations.pdf) (Europ. J. Combin. 41 (2014) 262–265, Theorem 1.1 with the weight of §2 at $`u=0`$) shows that the avoidance EGF $`P_\sigma(0,z)`$ continues to a meromorphic function on all of $`\mathbb C`$, and therefore so does its reciprocal (it is not identically zero). A meromorphic function on $`\mathbb C`$ is analytic except at poles, so the singularity must be a pole, giving a pole of ωσ(0,z) at a negative real point and hence a zero of the continued avoidance EGF there. (Ehrenborg's Proposition 2.1 already reduces Question 7.2 to whether $`P_\sigma(0,z)`$ has zeros; the argument above exhibits such a zero.)

## Prior work and what is new

The cluster formula and the periodic bounded-height mechanism are not new. Elizalde–Noy's Proposition 6.5 uses alternating gaps for pattern 2413 to show non-entire behavior for the weight u=2. Its shifts {2,3} have mixed parity, leaving their pure-avoidance case open in Question 7.2. The new ingredient here is the all-odd shift criterion that prevents cancellation, realized simultaneously with a periodic marked cluster by 254163. We make no claim about whether 2413 itself gives a counterexample at u=0, nor about the shortest counterexample.

Initial searches used the exact pattern, the question number, and the equivalent reciprocal/zero formulations. They located classical-pattern appearances of 254163 (different notion) and the earlier weighted counterexample, but no pure-avoidance counterexample or this proof. This is a private proof draft, not certified priority. The argument does not depend on a search, a numerical approximation, or an asymptotic estimate beyond Cauchy–Hadamard. Replay: `python3 check_consecutive_not_entire.py`.

Further credit: the meromorphic continuation and the reduction of Question 7.2 to the existence of zeros of $`P_\sigma(0,z)`$ are Ehrenborg's (2014, Theorem 1.1 and Proposition 2.1); Pringsheim's theorem and Cauchy–Hadamard are classical. Elizalde's survey ([arXiv:1504.07265](https://arxiv.org/abs/1504.07265), §5.1) still lists the entireness of $`\omega_\sigma(0,z)`$ as unknown. The verification campaign repeated the search in December 2026 (arXiv title search for "consecutive patterns" through 2026-12, the survey above, Beaton–Conway–Guttmann arXiv:1704.08839, web search for the question and for "not entire") and found no earlier negative or positive answer. A comparison against public proof-agent repositories could not be repeated from the campaign environment.

Zenodo record (added in the verification campaign, 11 December 2026): the counterexample 254163 is also in Z. He, *A finite-radius reciprocal for avoidance of the consecutive pattern 254163*, Zenodo [10.5281/zenodo.25035614](https://doi.org/10.5281/zenodo.25035614) (record created 10 December 2026), Theorem 1: the Taylor radius $`R`$ of $`\omega_\sigma(0,z)`$ satisfies $`1/2\le R\le8`$ and the continued avoidance EGF has a zero at $`-R`$, which answers Question 7.2 negatively. The proof is the same (shifts 3 and 5 only, sign coherence at $`u=0`$, the periodic word 36527418, Pringsheim's theorem and Ehrenborg's continuation). Specific to this entry: the inflations $`\sigma_b`$, the patterns of every even length $`m\ge6`$ and the density-one set of lengths below. A further record by the same author, [10.5281/zenodo.25063796](https://doi.org/10.5281/zenodo.25063796) (created 10 December 2026), concerns a different family, $`134\cdots(m-1)2m`$, whose reciprocal avoidance EGF is entire; it does not overlap with this entry.

## Reproducibility

[Lean 4](../../../formalization/KiwiLean/Wave5_6Continuation/FullPole.lean) checks the literal 254163 counterexample, including its negative pole at radius at most 8, and the pole family for every even length from six and for the lengths outside the two stated exceptional sequences. The continuation of the actual pure avoidance generating function is proved in Lean; it is no longer an external premise. [Proof scope and replay](../../../formalization/WAVE5-6-POLE-SCOPE.md).

## Lean ranked closure

[`wave5_6_ranked_closure`](../../../formalization/KiwiLean/Wave5_6Closure.lean)
proves the ranked negative answer directly from the actual avoidance counts and
cluster coefficients. It supplies the literal 254163 pattern, radius at most eight,
and no entire function with the reciprocal avoidance germ; it also covers every
even length from six and every length outside the two sparse exceptional sequences.
This direct proof does not use the stronger continuation companion as a premise.

From `formalization/`, run `./replays/check-wave5-6-cold.sh`. The strict
seven-module cold replay passed with source hashes, warnings as errors,
`--error=hasSorry`, and 39 axiom reports using only `propext`, `Classical.choice`,
and `Quot.sound`. See [the ranked verification record](../../../formalization/WAVE5-6-SCOPE.md).


The proof is pure mathematics; every shift set is checked by hand in the text. The bundled [`checks/check_consecutive_not_entire.py`](checks/check_consecutive_not_entire.py) re-verifies the shift sets, the periodic windows and the merge construction for many parameters, and the campaign added [`checks/independent_series_check.py`](checks/independent_series_check.py), which computes the avoidance counts of 254163 by a rank-vector transfer method and checks $`1/P_\sigma(0,z)=1-z-R_\sigma(-1,z)`$, the absence of cancellation and the nonnegativity of the coefficients of $`\omega_\sigma(0,-z)`$ through $`z^{14}`$. Both are `SANITY-ONLY`. Commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).

## Infinite family by uniform inflation

For each odd b≥5, let τ_b=(2,b,1,b−1,b−2,…,3) of length b. Form σ_b of length 6b by replacing each entry of 254163 by a disjoint interval of b consecutive ranks, ordered internally by τ_b; intervals retain the original relative order. Then ω_{σ_b}(0,z) also has finite radius, at most 8b, and has a pole on the negative real axis.

The first two entries of τ_b increase and the last two decrease. Its first triple has consecutive pattern 231 and no subsequent triple does: the possible triples starting at positions 2 and 3 have patterns 312 and 132, and all later triples decrease. Thus τ_b has no proper prefix/suffix overlap of length at least two. Also τ_b is neither a direct sum nor a skew sum of two shorter permutations: no split can put all smaller entries first (the maximum occurs second and the first value is not the minimum); no split can put all larger entries first (once the minimum occurs third this is impossible, and neither of the first two cuts does it).

Consider a proper overlap of σ_b of length at least b. The first b symbols of its prefix standardize to τ_b. A length-b window starting off an interval boundary necessarily crosses between exactly two intervals. Its standardization would be a direct or skew sum since the two intervals have disjoint value ranges, and so it cannot standardize to τ_b. The overlap therefore starts at a boundary, having length a multiple of b. At such alignment, comparing the inflated blocks is equivalent to comparing the underlying uninflated prefix and suffix. Thus the aligned positive shifts are 3b and 5b. Every overlap of length less than b compares the prefix and suffix of τ_b; the only possibility is length one. The complete shift set is {3b,5b,6b−1}, entirely odd.

Inflate the periodic 36527418 construction in the same way, using a distinct b-symbol rank interval for each of its eight symbols. The two occurrence starts per period now lie at offsets 0 and 3b, giving alternating gaps 3b,5b. Every cluster marked through a whole number ℓ≥1 of such pairs has length b(8ℓ+1). Every window of length 6b contains distinct symbols from the periodic alphabet of size 8b. Arbitrary permutations of ranks within the positions of the same symbol again give a coefficient lower bound (8b)^(−n) for the corresponding normalized cluster counts. The all-odd shift criterion prevents cancellations, and the same positivity and meromorphic-continuation argument gives the pole statement.

This proves infinitely many counterexamples of distinct lengths, unbounded and including length 6 by the original uninflated construction. It makes no claim that these are all counterexamples or that every larger length occurs. Initial targeted searches for uniform inflation with odd overlap shift parity in this problem did not identify this family.

## Stronger length result: even lengths from six, and a density-one set of all lengths

Let m−1=2^s a with a odd and a≥5. Put d=2^s, h=2d+1, p=m−h, q=m−1. Since a≥5, m≥2h. Define a pattern of length m by the list

```math
\sigma = (2, m-1,m-2,\ldots,h+1, 1, m, h,h-1,\ldots,3).
```

Its only ascents are the first comparison and the first comparison of its length-h suffix. Any proper overlapping suffix of length at least two must start with an ascent to match the prefix, so its length must be h. This overlap really occurs: prefix and suffix of length h each consist of a smallest entry followed by a strictly decreasing list of the other entries (m≥2h ensures the prefix is entirely inside the first descending run after the initial 2). The possible positive shifts are precisely p and q. Both p and q are congruent to d modulo 2d. Consequently n−m is a multiple of d, and in every n-entry cluster the number k of marked occurrences satisfies

```math
k-1 \equiv (n-m)/d \pmod{2}.
```

Thus the signed terms again cannot cancel at a fixed degree.

For periodic feasibility, use residues 1,…,p+q on a circle. Prescribe σ on the m-symbol window starting at 1 and on the m-symbol window starting at p+1, wrapping the second one around to end at 1. The intersection consists of the length-h suffix of the first window (the length-h prefix of the second), and residue 1. The orders of the shared suffix/prefix agree. In the first window the extra shared residue 1 has value 2 and is between the smallest and the second smallest of the h suffix entries (1 and 3). In the second window the extra residue 1 is the last position of σ, with value 3, between the smallest and second smallest of the h prefix entries (2 and a value ≥h+1). The prescribed orders therefore agree on the entire intersection. Merge the two chains by listing the common positions in their shared order and interleaving their private positions separately in the gaps. Relabel the merged order by distinct symbols 1,…,p+q. Since $`p+q=2m-h-1\ge m`$, every window of $`m`$ consecutive positions of the periodic word carries $`m`$ distinct symbols, so its standardization is determined by the symbol order. Repeating this symbol block gives occurrences at offsets 0 and p of each period; successive marked starts have gaps p,q. Prefixes ending at the last mark of each full pair have length n=ℓ(p+q)+1, since p+m=(p+q)+1. The rank assignment argument for the six-letter example now gives normalized cluster counts at least (p+q)^(−n), and hence a finite Taylor radius at most p+q.

For the singularity, set ζ=exp(iπ/d). The congruence implies ζ^n(−1)^k=−ζ^m for every cluster. Therefore

```math
\omega\sigma(0,\zeta z) = 1 - \zeta z + \zeta^m R\sigma(1,z).
```

The cluster series on the right has nonnegative coefficients and finite positive radius (the normalized number of marked clusters of length n is at most 2^n, since there are at most 2^n possible sets of marks and n! permutations). Pringsheim and Ehrenborg’s meromorphic continuation give a pole of ωσ(0,z) on the ray ζ times the positive real axis. For d=1 this is the negative real ray.

Setting s=0 covers **every even m≥6** and recovers 254163 at m=6. More generally the only lengths m≥2 not covered by this argument are those of the form 1+2^s or 1+3·2^s; the number of these up to M is O(log M). Thus the construction works for a set of lengths of natural density one. We do not settle the remaining sparse lengths here. This generalizes the previous inflation family, and uses the same prior ingredients plus congruence of shifts after dividing by their shared power of two and an overlap-compatible merge of two prescribed windows. Initial targeted searches did not locate this length theorem.
