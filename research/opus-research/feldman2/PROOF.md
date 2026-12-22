# Feldman's Question 2 has a negative answer

*AI-generated research draft. It has not been peer reviewed.*

**Source.** N. S. Feldman, *Pointwise multipliers from the Hardy space to the Bergman space*, Illinois J. Math. 43 (1999), 211–220
([author PDF](https://feldman.academic.wlu.edu/files/pdffiles/Multipliers.pdf), p. 8; [doi:10.1215/ijm/1255985210](https://doi.org/10.1215/ijm/1255985210)):

> **Question 2** If G is a region such that H²(G) ⊆ L²ₐ(G), then must there exist an analytic function φ on D with φ′ a multiplier and φ(D) = G? That is, is the converse of Corollary 2.8 true?

**Definitions and results in the source.** D is the open unit disc and G is a region in ℂ.

* "The Bergman space Lᵖₐ(G) is the space of all analytic functions f on G so that |f|ᵖ is integrable with respect to area measure on G." "The Hardy space Hᵖ(G) is the space of all analytic functions f on G so that |f|ᵖ has a harmonic majorant."
* "Unless otherwise stated, whenever we say multiplier we mean an analytic function on the unit disk that multiplies H²(D) into L²ₐ(D)."
* Theorem 1.3(a): "If f is a multiplier of H²(D) into L²ₐ(D), then f ∈ L²ₐ(D) and there is a constant C such that (1 − |z|²)|f(z)|² ≤ C for all z in D."
* Corollary 2.8: "Suppose φ is an analytic function on D and G = φ(D). If φ′ is a multiplier, then H²(G) ⊆ L²ₐ(G)."
* The paper notes that Question 2 has an affirmative answer when G is simply connected.

**Verdict: DISPROVED (the answer to Question 2, as worded, is no).**

> **Theorem.** There is a relatively closed, discrete set E = {e₁, e₂, …} ⊂ D \ {0} with the following properties.
>
> **(A)** Let G = D \ E. Every positive harmonic function u on G satisfies ∫_G u dA ≤ π u(0). Hence Hᵖ(G) ⊆ Lᵖₐ(G) for all 1 ≤ p < ∞.
>
> **(B)** There are radii εⱼ > 0 such that the closed discs B̄(eⱼ, εⱼ) are disjoint subsets of D, and for G′ = D \ ⋃ⱼ B̄(eⱼ, εⱼ) every positive harmonic function u on G′ satisfies ∫_{G′} u dA ≤ 10π u(0). Hence Hᵖ(G′) ⊆ Lᵖₐ(G′) for all 1 ≤ p < ∞.
>
> **(C)** Let φ: D → D \ E be analytic with |φ′(z)| ≤ C(1 − |z|)^{α−1} for some C < ∞ and 0 < α ≤ 1. Then φ(D) is contained in a compact subset of D.

**Corollary.** G and G′ are regions with H² ⊆ L²ₐ, and neither is φ(D) for an analytic φ on D with φ′ a multiplier.

*Proof of the corollary.* If φ′ is a multiplier, Theorem 1.3(a) gives |φ′(z)| ≤ C(1−|z|)^{−1/2}. This is the hypothesis of (C) with α = 1/2. If φ(D) = G or φ(D) = G′, then φ maps into D \ E, since G′ ⊂ G. So φ(D) has compact closure in D. But G and G′ contain points arbitrarily close to ∂D: no circle |w| = r < 1 lies in the removed set. (Only finitely many of the disjoint closed discs, or points, meet the circle. If they covered it, one of them would contain it, since the circle is connected. A disc containing a circle around 0 contains 0, but 0 ∈ G′.) Contradiction. ∎

G shows the mechanism with punctures. G′ shows that punctures are not essential: its complementary components in the sphere are nondegenerate, and its boundary is ∂D together with disjoint circles.

**Not claimed.** No characterisation of the regions with H²(G) ⊆ L²ₐ(G) is given. Nothing here contradicts the positive answers for simply connected G (Feldman) or for finitely many complementary components (an earlier unrefereed note in this repository): E is infinite and accumulates at ∂D.

**Idea.** A fine net of punctures is invisible to H² and to area, but it is a barrier for analytic maps of the disc. By Schwarz–Pick, crossing the net costs a large hyperbolic length. So φ(z) gets past the net only when 1−|z| is extremely small, and then the bound on φ′ leaves φ no room to move further.

---

## 1. The set E

For n ≥ 1 let

  sₙ = 2^{−n−3}, δₙ = 4^{−n}/16, Rₙ = {w : 1 − 2^{−n} ≤ |w| ≤ 1 − 2^{−n−1}}.

The ring Rₙ has width 2^{−n−1} = 4sₙ. Let Eₙ = δₙ(ℤ + iℤ) ∩ Rₙ, a finite set, and E = ⋃ₙ Eₙ. Every compact subset of D meets only finitely many Rₙ, so E is relatively closed and discrete in D. Also |e| ≥ 1/2 for e ∈ E. So D \ E is a region containing 0.

Note that √2 δₙ < 0.09 · 4^{−n} < sₙ.

## 2. Proof of (C)

**Hyperbolic metric.** Let λ_Ω(w)|dw| be the hyperbolic metric of curvature −1 of a region Ω with at least two finite boundary points; so λ_D(z) = 2/(1−|z|²). If Ω₁ ⊂ Ω₂ then λ_{Ω₁} ≥ λ_{Ω₂}. If φ: D → Ω is analytic, then λ_Ω(φ(z))|φ′(z)| ≤ λ_D(z) (Schwarz–Pick). Put

  c₀ = min{ λ_{ℂ\{0,1}}(ζ) : |ζ| ≤ √2, ζ ≠ 0, 1 }.

This is a positive number, because λ_{ℂ\{0,1}} is continuous and positive and tends to ∞ at 0 and at 1.

**Claim.** If w ∈ D \ E and 1 − 2^{−n} + sₙ ≤ |w| ≤ 1 − 2^{−n} + 2sₙ, then λ_{D\E}(w) ≥ c₀/δₙ.

*Proof.* The point w lies in a closed square of side δₙ with vertices in δₙ(ℤ + iℤ). The vertices are within √2 δₙ < sₙ of w, so all four lie in Rₙ, hence in E. Let p, q be two adjacent vertices. Then D \ E ⊂ ℂ \ {p, q}, and with ζ = (w−p)/(q−p) we have |ζ| ≤ √2 and

  λ_{D\E}(w) ≥ λ_{ℂ\{p,q}}(w) = λ_{ℂ\{0,1}}(ζ)/δₙ ≥ c₀/δₙ. ∎

Now let φ be as in (C). Let n be so large that |φ(0)| < 1 − 2^{−n}, and suppose that some z ∈ D has

  |φ(z)| ≥ 1 − 2^{−n} + 3sₙ.  (1)

Follow φ along the segment [0, z]. Let z₂ be the first point with |φ(z₂)| = 1 − 2^{−n} + 2sₙ, and let z₁ be the last point of [0, z₂] with |φ(z₁)| = 1 − 2^{−n} + sₙ. Between z₁ and z₂ the values of φ lie in the annulus of the claim, and the image curve has length at least sₙ. By the claim and Schwarz–Pick,

  log((1+|z₂|)/(1−|z₂|)) = ∫_{[0,z₂]} λ_D |dz| ≥ ∫_{[z₁,z₂]} λ_{D\E}(φ)|φ′||dz| ≥ c₀ sₙ/δₙ = 2c₀ 2ⁿ.

Hence 1 − |z₂| ≤ 2 exp(−2c₀2ⁿ). The points 0, z₂, z lie on one radius, so by the bound on φ′

  sₙ ≤ |φ(z) − φ(z₂)| ≤ ∫_{|z₂|}^{1} C(1−t)^{α−1} dt = (C/α)(1−|z₂|)^α ≤ (C/α) 2^α exp(−2αc₀2ⁿ).

With sₙ = 2^{−n−3} this is false for all large n. So for one such n no z satisfies (1), that is, |φ| < 1 − 2^{−n} + 3sₙ < 1 on D. This proves (C). ∎

## 3. Proof of (A)

Let u be positive and harmonic on G = D \ E. By Bôcher's theorem, near each e ∈ E we have u(w) = c_e log(1/|w−e|) + (harmonic function) with c_e ≥ 0. So u extends to a superharmonic function U on D. By the super-mean value inequality on circles, (1/2π)∫₀^{2π} U(re^{iθ})dθ ≤ U(0) = u(0) for 0 < r < 1. Multiply by 2πr and integrate over r; as E has area 0,

  ∫_G u dA = ∫_D U dA ≤ π u(0).

If f ∈ Hᵖ(G) and u is a harmonic majorant of |f|ᵖ, then either f = 0 or u > 0, and ∫_G |f|ᵖ dA ≤ ∫_G u dA < ∞. ∎

## 4. Proof of (B)

g_Ω(z, w) is the Green function of Ω, normalised by g_Ω(z,w) = log(1/|z−w|) + O(1). So g_D(z,0) = log(1/|z|). All discs B(e,d) are open.

**Choice of the radii.** For each j choose dⱼ > 0 such that dⱼ ≤ (1−|eⱼ|)/4 and dⱼ is at most one quarter of the distance from eⱼ to E \ {eⱼ}. The discs B̄(eⱼ,dⱼ) are then disjoint, lie in D, and do not contain 0, because dⱼ ≤ 1/8 and |eⱼ| ≥ 1/2. Only finitely many of them meet a given compact subset of D. Let

  Kⱼ = sup{ g_D(z,eⱼ)/g_D(z,0) : z ∈ D \ B(eⱼ,dⱼ), z ≠ 0 }.

This is finite and positive: the quotient is continuous, tends to 0 at 0, and tends to the Poisson kernel (1−|eⱼ|²)/|ζ−eⱼ|² at ζ ∈ ∂D. Put cⱼ = 2^{−j−1}/Kⱼ, and choose εⱼ ∈ (0, dⱼ) so small that

  cⱼ g_D(z,eⱼ) ≥ g_D(z,0) for z ∈ B̄(eⱼ,εⱼ).  (2)

This is possible since the left side tends to ∞ at eⱼ and the right side is bounded near eⱼ. Let G′ = D \ ⋃ⱼ B̄(eⱼ,εⱼ). It is open because the discs are locally finite in D. It is connected: a path in D between two points of G′ meets finitely many of the discs, and can be rerouted along slightly larger concentric circles. Its boundary is ∂D ∪ ⋃ⱼ ∂B(eⱼ,εⱼ), and 0 ∈ G′. Write g = g_{G′}(·,0).

**Step 1: g(z) ≥ ½ g_D(z,0) for z ∈ G′ \ ⋃ⱼ B(eⱼ,dⱼ).** Let S(z) = Σⱼ cⱼ g_D(z,eⱼ). Off ⋃ⱼ B(eⱼ,dⱼ) and for z ≠ 0 we have

  S(z) ≤ Σⱼ 2^{−j−1} g_D(z,0) = ½ g_D(z,0).

Near a given compact subset of D all but finitely many terms are covered by the same termwise bound (near 0, use the bound on |z| = 1/4 and the maximum principle). So the series converges locally uniformly on G′, and S is harmonic there. Let

  h = g − g_D(·,0) + S.

The singularities at 0 cancel, so h is harmonic on G′. It is bounded below: near 0 it is bounded, and elsewhere h ≥ −g_D(·,0). At ∂D, g_D(·,0) → 0 while g, S ≥ 0, so lim inf h ≥ 0. At a point of ∂B(eⱼ,εⱼ), (2) and continuity give lim inf h ≥ lim (cⱼ g_D(·,eⱼ) − g_D(·,0)) ≥ 0. By the minimum principle h ≥ 0, so g ≥ g_D(·,0) − S. This gives Step 1.

**Step 2: the torsion function.** Let T(w) = (1/2π)∫_{G′} g_{G′}(z,w) dA(z). We show

  T ≤ 5g on G′ \ {0}.  (3)

*Outside the discs B(eⱼ,dⱼ).* By domain monotonicity of the Green function, T(w) ≤ T_D(w) = (1−|w|²)/4 ≤ ½ log(1/|w|) = ½ g_D(w,0) ≤ g(w), using Step 1.

*Inside.* Fix j, write e, d, ε for eⱼ, dⱼ, εⱼ, and let A = {ε < |z−e| < d} and ℓ(z) = log(|z−e|/ε)/log(d/ε). So ℓ is harmonic in A, with values 0 and 1 on the inner and outer circle. Let m and M be the minimum and maximum of ½ g_D(·,0) on |z−e| = d. On that circle g ≥ m by Step 1. As g ≥ 0, the minimum principle gives

  g ≥ mℓ on A.

On the same circle T ≤ T_D ≤ M. Also T ≤ T_{D\B̄(e,ε)}, which is the classical solution of −Δv = 1 with zero boundary values on a smooth domain, so T → 0 at the inner circle. The function

  τ(z) = (d² − |z−e|²)/4 − (d² − ε²)(1 − ℓ(z))/4

satisfies −Δτ = 1 in A and vanishes on both circles. As −ΔT = 1, the function T − Mℓ − τ is harmonic in A, with boundary limits ≤ 0. So, using |z−e| ≥ ε,

  T ≤ Mℓ + τ ≤ Mℓ + (d² − ε²)ℓ/4 ≤ (M + d²/4)ℓ ≤ ((M + d²/4)/m) g.

It remains to bound the quotient. Let x = 1−|e| ≤ 1/2; so d ≤ x/4 ≤ 1/8. On |z−e| = d we have |z| ≥ 3/8 and ¾x ≤ 1−|z| ≤ (5/4)x. By 1−|z| ≤ log(1/|z|) ≤ (1−|z|)/|z|, we get m ≥ (3/8)x and M ≤ ½·(5/4)·(8/3)x = (5/3)x. Hence M/m ≤ 40/9, and d²/(4m) ≤ (x²/64)·(8/(3x)) = x/24 ≤ 1/48. The sum is below 5. This proves (3).

**Step 3: positive harmonic functions are integrable.** Let u be positive and harmonic on G′. Take open sets Ω₁ ⊂ Ω₂ ⊂ … exhausting G′, with 0 ∈ Ω₁ and Ω̄ₖ a compact subset of G′. Let uₖ be the regularised reduced function (balayage) of u relative to Ω̄ₖ in G′. By standard potential theory (for example Armitage–Gardiner, *Classical Potential Theory*, Chapter 5), uₖ is superharmonic on G′, 0 ≤ uₖ ≤ u, uₖ = u on Ωₖ, uₖ is harmonic on G′ \ Ω̄ₖ, and uₖ is a potential since Ω̄ₖ is compact in G′. So uₖ(z) = ∫ g_{G′}(z,w) dμₖ(w) with a positive measure μₖ carried by ∂Ωₖ, which does not contain 0. By Tonelli's theorem, the symmetry of g_{G′}, and (3),

  ∫_{Ωₖ} u dA ≤ ∫_{G′} uₖ dA = 2π ∫ T dμₖ ≤ 10π ∫ g_{G′}(0,w) dμₖ(w) = 10π uₖ(0) = 10π u(0).

Let k → ∞. This gives ∫_{G′} u dA ≤ 10π u(0). The inclusion Hᵖ(G′) ⊆ Lᵖₐ(G′) follows as in Section 3. ∎

---

## Remarks

1. **More than Question 2 asks.** By (C), no map with φ′ a multiplier covers G or G′ even approximately: φ(D) stays away from ∂D. The same holds for every φ into G in any Hölder class of the closed disc.
2. **The sufficient condition holds too.** Feldman's introduction points out that the inclusion holds if every positive harmonic function is area-integrable. G and G′ satisfy this stronger condition. So replacing "H²(G) ⊆ L²ₐ(G)" by that condition does not rescue the converse of Corollary 2.8.
3. **Where the covering map fails.** The universal covering π: D → G is analytic with π(D) = G. By (C), π′ is not a multiplier.
4. **Other places of accumulation.** The accumulation at ∂D is a convenience. It should be possible to use rings shrinking to an interior point instead; this is not worked out here and nothing depends on it.
5. **All p.** By Section 0 of the source, |φ′|²dA is a p-Carleson measure for Hᵖ(D) for one p if and only if it is for every p. So the Hᵖ version of Question 2, with this condition on φ, fails for the same regions.

## Steps most likely to be wrong, and what was checked

* **φ(0) and the boundary values of φ.** φ(0) is arbitrary in G, so n is taken large depending on φ. The argument does not assume that φ maps ∂D into ∂G, which need not hold for a non-injective φ. It only compares two points on one radius.
* **The claim in Section 2.** All four vertices of the lattice square must be in E. This is why only the part of Rₙ at distance ≥ sₙ from its edges is used; sₙ > √2 δₙ.
* **Step 1 of (B).** The sum over infinitely many holes must be controlled up to ∂D. This is why g_D(·,eⱼ) is compared with g_D(·,0), and not with a constant.
* **Step 3 of (B).** This uses the standard facts on reduced functions. Part (A), which alone answers Question 2, needs only Bôcher's theorem and the super-mean value property.
* `check.py` (floating point, a sanity check and not part of the proof) tests: c₀ with the elliptic-integral formula for λ_{ℂ\{0,1}}; the lattice claim at random points; the constants 40/9 and 1/48 (as the bound 5); the formula and the bound for τ; and T_D ≤ ½ g_D(·,0). It does not compute g_{G′} or T. Command: `python3 check.py` (needs numpy, mpmath); expected last line `all checks passed`.

## Literature search (22 December 2026)

No published answer to Question 2 was found. Searched: web (two queries); arXiv (four queries); OpenAlex (three) and the 23 works it lists as citing Feldman (1999), judged by title; Crossref (three); zbMATH Open (four; one returned nothing and one gave an error); Zenodo (two); hexagonmath.org (four). The texts of arXiv:2612.07107, 2607.17845 and 2504.04207 contain neither "Feldman" nor "infinitely connected". Not searched: MathSciNet, Google Scholar, theses. The proof is short, so a specialist may already know it: describe it as "no earlier solution found", not as "new".

---

## Remarks added after the review

An independent AI referee rederived every step and found no gap and no required fix
([report](../feldman2-review/REPORT.md)); the coordinating session had also checked parts (A), (B) and (C) line by line
(the lattice claim, the crossing cost 2c₀2ⁿ, the constants 3/8, 5/3, 40/9 and the balayage step). Verdict: **(A), (B),
(C) and the conclusion "Question 2 as worded has a negative answer" are correct.** This is not human peer review.

1. **Wording of the question.** The quotations match Feldman's PDF. In Corollary 2.8 and Question 2, φ is an arbitrary
   analytic function and G = φ(D) is meant exactly; the paper puts no condition on the boundary components of a
   "region", so punctures are allowed. G′ removes the "removable set" objection: it equals the interior of its closure
   and its complementary components are nondegenerate.
2. **What the corollary uses.** Only φ(D) ⊆ D \ E and sup|φ| = 1; neither injectivity nor surjectivity.
3. **A shorter route to (A) for p = 2.** Isolated points are removable for H², so H²(D \ E) = H²(D) ⊂ L²ₐ(D).
4. **Constants.** The hyperbolic density of ℂ \ {0,1} in curvature −1 at −1 is 4π²/Γ(1/4)⁴ ≈ 0.2285 (referee, from
   theta functions); c₀ ≈ 0.1606 on a grid, and Hempel's lower bound gives c₀ ≥ 0.1497. Only c₀ > 0 is needed.
5. **Consistency.** No conflict with the simply connected case, with the repository's finite-connectivity note (which
   draws no conclusion for infinitely many components), or with the fact that D \ {0} is the image of the disc under a
   map with multiplier derivative: (C) needs infinitely many rings.
6. **Priority.** No earlier answer found (web, arXiv, OpenAlex including the 23 citing titles, Crossref, zbMATH Open,
   Zenodo, hexagonmath.org). Nearest work: Hardy and Bergman numbers of plane domains (arXiv:2210.12190, 2409.09150,
   2504.04207, 2607.14265), a different question. MathSciNet, Google Scholar and theses were not reached. The argument is
   short, so a specialist may already know it: "no earlier solution found", not "new".
7. **Not checked:** Remark 4 of this document (marked by its author as not worked out); the proofs of the cited
   classical theorems.
