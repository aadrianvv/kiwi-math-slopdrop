> **ID:** `Wave 42.1` · **Category:** Self-Posed Follow-Up
> **Field:** Algebra and coding · **Source Year:** —
> **Target / Source:** Self-posed
> **Verification Status:** ✅ `KiwiLean.Wave42_1.wave42_1_ranked_closure` fully verifies the prescribed-size actual-set packing guarantee and sharpness of one third. The strict two-module cold replay passed with 11 allowed-axiom reports. [Exact scope and replay](../../formalization/WAVE42-1-SCOPE.md)
> **Scope & Prior-Work Credit:** Prescribed-size sharp one-third theorem (parent near-logarithmic MO 481931 already solved and credited).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; see checked scope above.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-42-1.md)

---

# Exact-size translate packings: one third is the sharp universal constant for solvable groups

**Theorem.** Let (G) be a finite group containing a solvable subgroup (H) of order at least an integer (s ≥ 1). There exist (A,B ⊆ G) with (|A|=s), pairwise disjoint left translates (bA) for (b ∈ B), and (|BA| ≥ |G|/3). The constant (1/3) is best possible uniformly over all pairs ((G,s)) with G solvable and (1 ≤ s ≤ |G|).

This is an exact prescribed-size result with a sharp density constant, not a second credit for [Sahay's published approximate logarithmic-size question](https://mathoverflow.net/questions/481931), whose (O(log log |G|))-tolerance existence statement has a Lean-accepted proof in [public PR 143095](https://lefttosolve.com/p/mo-481931) (merged 2026-12-03; as of 2026-12-11 the Left to Solve page still lists its formal statement as awaiting a fidelity check). Sahay's application is Rodgers–Sahay, *The VC-dimension of random subsets of finite groups*, [arXiv:2506.14219](https://arxiv.org/abs/2506.14219), whose Lemma 5 (greedy) gives, for **every** k-set U, at least N/k² disjoint left translates, i.e. density at least 1/k.

## Construction

A composition series of H has subgroups (K_0=1 ⊂ ⋯ ⊂ K_ℓ=H) with (K_i◁ K_{i+1}) and each quotient cyclic of prime order. If s is the order of a subgroup on the chain, use that subgroup as A and all its left cosets to tile G exactly. Otherwise take consecutive (K◁ L) with (h=|K|<s<|L|=ph), and let (r=⌈ s/h⌉). We have (2 ≤ r ≤ p).

In (L/K ≅ ℤ/pℤ), take the preimage U of the interval ({0,…,r-1}), and choose any subset A of U of exact size s. Translating by lifts of (0,r,2r,…,(t-1)r), with (t=⌊ p/r⌋), gives disjoint translates of U and therefore of A. Since (s>(r-1)h), (p ≤ (t+1)r-1) and (t ≥ 1 and r ≥ 2) respectively,
```text
(ts)/(ph)>
 (t(r-1))/((t+1)r-1) ≥ 1/3,
```
where the final inequality follows from ((2t-1)r-3t+1 ≥ t−1 ≥ 0). Repeat this construction independently in all left cosets of L in G, using the same A and multiplying the set of translating lifts by a left-coset transversal. This yields the result for the ambient group; normality of L in G is not required.

## Sharpness and the logarithmic regime

Take (G=𝔽_3^d), (N=3^d) and (s=N/3+1). If two distinct translates of A were disjoint, then (A ∩ (g+A)=∅) for a nonzero g. On each three-point orbit of translation by g, any two distinct chosen points make that intersection nonempty. Thus (|A| ≤ N/3), impossible. The optimal packing density for this exact s is therefore (s/N=1/3+1/N), which tends to (1/3).

As a corollary, by Pyber's theorem that every group of order N has an abelian subgroup of order at least 2^{c√(log N)} (L. Pyber, [*How abelian is a finite group?*](https://link.springer.com/chapter/10.1007/978-1-4614-7258-2_25), The Mathematics of Paul Erdős I, Springer 1997; 2nd ed. 2013, pp. 409–423; sharp up to c by Ol'shanskii), for a universal (c>0) every finite group of sufficiently large order N has one-third packings at *every exact* tile size (s ≤ exp(c√(log N))), in particular at either integer rounding of (log_2 N). The proof of sharpness refers to all tile sizes up to a solvable subgroup, not to the logarithmic-size subproblem only.

## Prior work and what is new

The group chain and quotient-interval tools are standard (a finite solvable group has a composition series with cyclic factors of prime order; the interval construction is the cyclic-group example in Sahay's question). The bound |A| ≤ ⌊p/2⌋|G|/p for A ∩ (g+A) = ∅ in 𝔽_p^d is the independence number of a disjoint union of p-cycles. The claimed addition is the calibrated exact-size density and the matching worst-case obstruction, not the existence of some approximate logarithmic-size tile. Searches on prescribed size and the universal density did not locate the same formulation and sharp bound; priority remains provisional.

## Exact dependence on the allowed composition primes

The construction gives (1/2) for a section of index 2 (then (r=2,t=1)), and ((p-1)/(2p)) for every odd section prime p. For the latter, (p ≤ r(t+1)-1) implies
```text
 2(r-1)t-(p-1) ≥ (r-2)(t-1) ≥ 0.
```
It follows that for solvable groups with composition primes in a nonempty allowed set P, the best uniform constant is (1/2) when (P={2}), and ((p_0-1)/(2p_0)) when (p_0) is the smallest allowed odd prime. This applies in an ambient group when the sufficiently large solvable subgroup has the stated prime restriction. For sharpness take (G=𝔽_p^d) for the extremizing allowed p and (s=⌊ p/2⌋ |G|/p+1). Each nonzero translation splits G into p-cycles, and (A ∩ (g+A)=∅) means that A is independent on each such cycle, so (|A| ≤ ⌊ p/2⌋ |G|/p). Thus only one translate fits at the indicated s, establishing the sharp limit. These checks also cover p=2.

## Reproducibility

No computation is used. The ranked theorem (existence for every s ≤ |H| with H solvable, and sharpness of 1/3 on 𝔽_3^{d+1} at s = 3^d+1) is checked in Lean: `formalization/KiwiLean/Wave42_1.lean`, theorems `exact_card_translate_packings` and `one_third_is_sharp_for_sets`, replay `formalization/replays/check-wave42-1.sh`. The prime-restricted constants and the Pyber corollary are not formalized.
