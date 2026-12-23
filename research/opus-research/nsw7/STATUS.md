# nsw7 — Nagy–Schütt–Werner, Problem 7: status

AI-generated research draft; not peer reviewed. **Verdict: solved affirmatively for all s ∈ [−∞,1] and all d; see PROOF.md.**

## Source text, verbatim (arXiv:1809.10925; line breaks and formula layout restored from the PDF text)

- **Problem 7 (p. 38):** "Do the floating bodies of all centrally symmetric s-concave measures with full-dimensional support exist?"
- **Preceding text (p. 38):** "Though, under the additional assumption of central symmetry of P, similar properties have been investigated by Meyer and Reisner [122] for convex bodies (see Proposition 13 above), and extended to certain probability measures by Bobkov [18, Section 6]. In the latter paper, it is shown that all P_[δ] exist for centrally symmetric s-concave measures with s ≥ −1. As far as we are aware, the following theorem from [18, Theorem 6.1] is, up to date, the most general result on the existence of floating bodies of measures P ∈ P(R^d)."
- **Theorem 30 (p. 38):** "Let P ∈ P(R^d) be a centrally symmetric s-concave measure with s ≥ −1 such that Supp(P) is a d-dimensional subset of R^d. Then P_[δ] exists for all δ ∈ (0, 1/2]." Then: "As remarked by Bobkov [18], it is not known whether the restriction s ≥ −1 can be dropped."
- **Floating body of a measure (p. 33):** "let P ∈ P(R^d) and δ > 0. We say that the nonempty convex set P_[δ] ∈ K^d is the floating body of P if for each supporting halfspace H⁺ of P_[δ] we have P(H⁻) = δ."
- **Convex floating body (p. 34):** "For δ ≥ 0, the convex floating body of P with index δ is defined as the intersection of all closed halfspaces whose defining hyperplanes cut off a set of probability content at most δ from P". It always exists as a set.
- **Halfspace depth (3):** "hD(x; P) = inf{P(H⁻) : H ∈ H, x ∈ H⁻}." Central regions P_δ are its upper level sets; "under the assumption of the contiguity of the support of P, P_δ = P_δ^FB".
- **s-concave measure (p. 14):** "We say that P ∈ P(R^d) is an s-concave measure for −∞ ≤ s < ∞, if P(λA + (1−λ)B) ≥ min{P(A), P(B)} for s = −∞; P(A)^λ P(B)^{1−λ} for s = 0; (λP(A)^s + (1−λ)P(B)^s)^{1/s} otherwise, for all non-empty Borel sets A, B ⊆ R^d and λ ∈ [0,1]. As noted by Bobkov [18], if P is not a Dirac measure, then s ≤ 1. Further, a measure P ∈ P(R^d) is s-concave with s ≤ 1/d if and only if P has a density f that is supported on an open convex subset U of R^d and that is s_d = s/(1−ds)-concave" (f^{s_d} is convex for s_d<0).

**Attributions checked.** Meyer–Reisner [122] is credited for uniform measures on symmetric convex bodies, not for general log-concave measures. Bobkov is credited with s ≥ −1. So the open range was s < −1, including s = −∞. The task's formula is right: in R^d, f=g^{−β} gives s=−1/(β−d), and s<−1 iff d<β<d+1.

## Which inequality governs existence

- Existence for level δ is equivalent to convexity of the quantile function q_δ, a two-dimensional property. Planar marginals of s-concave measures are s-concave, so the answer cannot depend on d ≥ 2.
- Near δ=1/2 the condition is that 1/∫_0^∞ f(rx)dr is a norm in the plane (Ball/Bobkov with exponent 1). For homogeneous tails and δ→0 it is Berck's convexity of (∫_K|u·x|^p dx)^{1/p}, p=β−2>0. Neither fails for β>2, which pointed to a positive answer.
- The full condition is J ≥ 0 in PROOF.md, Step 5. Exploratory minimisation over piecewise-linear a found no negative value for β from 2.05 to 3.5.

## Novelty search (23 Dec 2026)

- arXiv API: floating bodies with s-concave, symmetric measures, convex measures, halfspace depth; Busemann with convex measures. Nothing on Problem 7.
- arXiv:2610.26108 (Molchanov–Nagy): only the abstract and introduction were read, plus a text search. It concerns depth from translates of a convex body and mentions neither s-concave measures nor Problem 7.
- OpenAlex: titles of the 64 works citing the survey and of the 46 citing Bobkov 2010 were scanned; no title answers the problem. S. Nagy, "Halfspace Depth" (WIREs 2025, 10.1002/wics.70038) cites both; abstract only seen.
- Zenodo API, two queries: nothing relevant. Web searches, one restricted to hexagonmath.org and one to hexagonmath.org, zenodo.org and arxiv.org: nothing on Problem 7. The hexagonmath.org /search page was not queried.
- **Not reached:** Bobkov 2010 (author's page returned HTTP 503 twice; not pursued elsewhere). zbMATH and Crossref were not searched.

## Files

PROOF.md (proof), verify.py and verify.out (numerical illustration).
