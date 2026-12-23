# Referee report on `kleek13/PROOF.md` (Klee K13, Valentine)

**Theorem 1 (compact X ⊂ R²⁷, no point of visibility, every U_x has a least element): CORRECT.** No gap found and no repair needed.
It answers K13 negatively for every n ≥ 27, in the reading that Klee himself spells out.
**Theorem 2 (countably many closed convex sets of visibility covering X force a point of visibility): CORRECT** (X nonempty is tacit).
**Caveat on the reading, not an error:** under a different reading that Klee's text excludes, the example does not work; see 1 below.
Dimensions 3 ≤ n ≤ 26 stay open, as the write-up says.

AI-generated referee report; not a human peer review. Nothing in `kleek13/` was edited. Each step below was rederived by hand.

## 1. Source and reading

Opened: the retyped edition, K13, printed p. 37 (PDF p. 41). Verbatim:

> PROBLEM: Suppose X is a compact subset of Eⁿ such that each point of X lies in a unique minimal convex set of visibility. Must X include a
> point of visibility?
> We say that a point of X is visible (in X) from the point p of X provided X contains the entire segment [x, p]. The point p is a point of
> visibility of X provided each point of X is visible from p. […] A set of visibility is a subset V of X such that each point of X is visible
> from some point of V. If we denote by U_x the family of all convex sets of visibility which contain the point x, the above problem asks
> whether X must be starshaped from some point if for each point x of X there is a unique member of U_x which contains no other member of U_x.

* The write-up quotes and reads this correctly. A convex set of visibility is a subset of X. "Closed" is not said; both versions are treated.
* The hypothesis needs, for every x, U_x ≠ ∅ and exactly one minimal member. A least element M_x ∈ U_x gives both: any other member
  contains M_x properly, so it is not minimal.
* **Other reading.** "x lies in exactly one *inclusion-minimal* convex set of visibility" (minimal among all of them, not only those containing x).
  Here the inclusion-minimal sets are exactly the V_s, and they do not cover X: E₀ contains points outside cl V₀ (`fibre_vs_V.py`, numerical
  separation). So X is **not** a counterexample in that reading. Klee's last sentence rules the reading out. The survey "Starshaped sets" (2020)
  describes Valentine's paper with the words "minimal (with respect to inclusion) sets of visibility", and Valentine's own definition could not be
  read. The claim should therefore stay "K13 as stated by Klee", not "Valentine's question" without qualification.

## 2. Section 1: the set X and the visibility criterion

* w_u(pu+q) = (1−ε|q|²)u + 2εp q and κ_u(pu+q) = c[2p u·Gq + q·Gq + (u·Gu)(1−|q|²)]: the p² terms cancel. So y_{u,ζ} is affine on chords parallel to u and
  ρ_u is constant there. |κ_u| ≤ c at the chord's ends (on the sphere), hence inside. ‖K_u‖² ≤ 0.65 < 0.97².
* (1.1): D is convex, so the first two coordinates of a segment stay in D. The third differs from the product by λ(1−λ)(β'−β)(s'−s). So the segment lies in
  the graph iff (β'−β)(s'−s) = 0.
* D is the hull of a compact set in finite dimension and X its continuous image, so both are compact. Dimension 3 + 18 + 6 = 27.

## 3. Section 2: Lemmas 1 and 2

* **Lemma 1.** Rederived: ρ_u − w_{u'}·u = (1−cos θ)μ with μ ≥ 1−3ε (from p²+2|pq₁| ≤ 2(p²+q₁²) ≤ 2); cross term ≤ k sin ψ sin θ; the final bound is
  m(1−cos(ψ−θ)) + (m−k) sin ψ sin θ. Zero forces ψ = θ ∈ {0, π}, and ψ ≤ π/2 leaves 0. The sign change (u',ζ') → −(u',ζ') is legitimate because
  y_{−u,−ζ} = y_{u,ζ}. The case ζ·ζ' = 0 is covered.
* **Lemma 2.** Finite convex combination, Lemma 1, concavity of ρ_u. Equality forces y_{u_k,ζ_k}(s_k) = y_{u,ζ}(s_k) and equal Π_u s_k, so all s_k lie on one
  chord parallel to u, where y_{u,ζ} is affine. Correct.
* Adversarial minimisation (150 and 40 BFGS starts, half of them near equality): deficit/dist² ≥ 0.046 for Lemma 1; deficit/|β−y|² ≥ 0.0019 for Lemma 2
  with three-point hulls. No violation and no unlisted equality case.

## 4. Section 3: V_s (V_s is defined as the convex hull)

* **V_s sees all of X.** For s' ≠ s and u = (s'−s)/|s'−s|: |β'u| ≤ ρ_u(s') = ρ_u(s), and {βu : β ∈ V_s} contains the sphere of radius ρ_u(s) in Z, hence the ball. Points
  over s itself are seen because (β'−β)·0 = 0. For |s| = 1 every s' ∈ B, s' ≠ s, gives u·s ≠ 0, so u ∈ U_s.
* **V_s is forced.** The point (s', y_{u,ζ}(s')) can be seen from the fibre over s only by a β with βu = ρ_u(s)ζ, and Lemma 2 gives β = y_{u,ζ}(s).
* The graph over a fixed s is affine in β and E_s is a convex slice of D, so convex subsets of a fibre are convex subsets of X.
* **No point of visibility:** {p} would be a convex set of visibility inside a fibre, so V_s ⊂ {p}, but V_s has more than one point. This argument needs only
  Sections 1–3, not Proposition 4.

## 5. Section 4: every convex set of visibility W lies in one fibre

* **4.1** βσ = 0 on T; polarising with (0,δ) gives δ|_P = 0, so β|_P = A(s) with A affine on Q. (4.a) is a quadratic identity valid near 0, hence everywhere. OK.
* **4.2** For s' ∈ (H∩B)∖Q every β' ∈ E_{s'} would make β'|_P − A(s') non-injective, which confines β' to a proper algebraic set as d ≤ 3 < 6. E_{s'} has interior:
  a normal v would satisfy v w_u(s') = 0 for all u, and the w_u(s') span S because w_n·n = ρ_n > 0. So Q = H∩B. OK.
* **4.3 (d = 3)** Trace formula rederived and checked exactly; tr₁ < 0 on E_{±e₁}, tr₁ > 0 on E_{±e₂} (bound ∓159/400), against A(e₁)+A(−e₁) = A(e₂)+A(−e₂). E_{±e_i} is the hull
  of generators over ±e_i because ±e_i is an extreme point of B. OK.
* **4.4 (limit argument)** D is compact, so (s_k,β_k) has a limit in cl W ⊂ D and β_*|_P = A(s_*) by continuity. v_k stays in the closed space Ru + P.
  Case s_* ≠ s₀: v ∥ s₀−s_* ∈ P, and (4.a) replaces A(s_*) by A(s₀). Case s_* = s₀, v = αu+τ: α = 0 is direct; for α ≠ 0 the hypothesis on ζ gives ζ·(y−A)τ = 0, so
  ζ·β_*u = ρ_u(s₀) and Lemma 2 gives β_* = y. All cases are covered.
  Consequence: dim R ≤ 2 + 3 = 5 < 6, so η₀ exists; Aa − K_uΠ_u a lies in R and is a multiple of ζ ∉ R, so it is 0. OK.
* **4.5** The ranks 0, 1, 2 of A for d ≤ 2 are exhausted.
  - A = 0 and d = 1: correct.
  - d = 2, A injective: if b_u ∦ a_u then u·a_u ≠ 0 and u is one of the two unit vectors of span(a_u, A₂a_u) orthogonal to A₂a_u. That is a smooth image of a
    1-manifold, so a null set in S². No measurable choice of a_u is needed, because the bad u are contained in this fixed image. If b_u ∥ a_u then u·a_u = 0, since otherwise
    u ∈ P. Three pairwise non-parallel eigenvectors make A₁ scalar, so κ_u(s₀) is constant on an open set. This is impossible as |s₀| < 1.
  - d = 2, rank 1: u(φ) is admissible, β = 0 is excluded since Π_u a₀ = a₀, and A₂a₁ would have a₁-component η cos²φ for all small φ. OK.

## 6. Section 5: every point is covered

The convex sets of visibility are exactly the convex sets W with V_s ⊂ W ⊂ E_s for some s. For x over s the least element of U_x is **conv({x} ∪ V_s)**, not V_s; that is
also what the write-up states. It lies in E_s by convexity, so U_x ≠ ∅ for every x, including x over the boundary of B. Closed version: conv({x} ∪ cl V_s) is compact, and a
closed W ⊃ V_s contains it. The passage to n > 27 is trivial.

## 7. Theorem 2

Checked line by line. Chains: each y sees a nonempty compact subset of each member, so Zorn applies in 𝒰 and in U_x. (a) V ∩ V' ⊃ M(x). (b) The two hulls meet L, and each other,
only in z, so {z} ∈ 𝒰. F_V is closed; the F_V cover X and are pairwise disjoint; each C ∈ 𝒰 lies in one F_V, so countably many F_V cover X. X is a continuum, so Sierpiński leaves
one F_V, and every point of V then sees X. Correct. (It is a Sierpiński argument, not Baire category.)

## 8. Attempts to break Theorem 1

* Another convex set of visibility across fibres. `search_4b.py` optimises (P, s₀, A) so that every sampled admissible u satisfies (4.b). The best values stay positive:
  0.043 (d=1), 0.021 (d=2, rank 2), 0.012 (d=2, rank 1), for |s₀| ≤ 0.9. Local search, not a proof.
* `transversal.py` takes the largest W over a chord or disc with A constant and looks for a point of W seeing given test points.
  In the four cases that finished, some test point stays at a positive distance from being seen, at every s on a coarse grid (sampled lower bounds, so only
  evidence). Two d=2 cases with random A did not finish. In the control runs (points visible by construction) the iteration stops at about 1e-3, not at 0.
* A point in no convex set of visibility, or two minimal members of one U_x: excluded by section 6 above.

## 9. Scripts (run with python, numpy, scipy)

| script | what | result |
|---|---|---|
| `exact_checks.py` | rational arithmetic, 400 random configurations: chord affinity, y u = ρζ, Lemma 1 inequality, trace formula and signs, segment defect | all pass |
| `adversarial.py` | Lemmas 1, 2 (optimised), Lemma 3(i) on 20000 random points | 0.04594; 0.00195; defect 8.5e-16 |
| `search_4b.py` | attack on (4.b) | 0.04312; 0.02092; 0.01183 |
| `fibre_vs_V.py` | E₀ ≠ cl V₀ | separated |
| `transversal.py` | attack on Proposition 4 | lower bounds 0.035, 0.247, 0.163 (d=1) and 0.043 (d=2, A=0); stopped by its 850 s limit before the two d=2 cases with random A |

The first version of `adversarial.py` also contained a (4.b) search and hit its time limit there; that part was rewritten as `search_4b.py`, and both files were then run to the end.
Run `transversal.py` with a limit above 15 minutes to get its last two cases.
The author's `verify.py` was rerun from a copy: `ALL CHECKS PASSED`. The exact script tests identities at random rational points; the proofs are the hand derivations.

## 10. Priority search

Searched: web (general, with "2026", and restricted to hexagonmath.org), arXiv API, OpenAlex (phrase search and works citing Valentine 1953), Crossref, Zenodo. No earlier solution found.
The 2020 survey (d-nb.info copy, opened) says of Valentine's result: "The analogous problems for closed sets or higher dimensional analogues are posed as open questions."

## 11. Not checked

* Valentine, Proc. AMS 4 (1953), doi 10.1090/S0002-9939-1953-0058996-7: ams.org answered 403 with a bot check; not pursued. So the planar theorem and his definition are cited, not verified.
* zbMATH was not searched. The citing works were screened by title only.
* No formal proof. No attempt to lower 27 or to settle 3 ≤ n ≤ 26. The write-up's "Dead ends" in STATUS.md were not checked.

## 12. Optional edits for the author

1. State the reading caveat of section 1 in the write-up.
2. In 4.4, spell out "in which 4.1 persists": β_*|_P = A(s_*) by continuity.
3. In Theorem 2 say X ≠ ∅.
