# Bárány–Reitzner two-scale cap conjecture, d = 3, 4, 5: STATUS

*AI-generated research notes. Not peer reviewed. Nothing here is a proof unless marked as one; nothing is marked as one.*

**Verdict: NOT SOLVED for d = 3, 4 and 5.** No proof and no counterexample. What follows: the exact statement, a check of
the d ≥ 6 draft at the level of exponents, a table of mechanisms, the obstruction that stops every construction tried in
d ≤ 5, and one side result about the single-cap version (heuristic computation, not written as a proof).
An earlier version of this file, written in the first minutes, stated "beliefs" (d = 4, 5 false; d = 3 true). **Both are
withdrawn**: the coarse-weight gain they relied on is wrong (see §4).

## 1. Statement worked on

Source: I. Bárány, M. Reitzner, Adv. Math. 225 (2010) 1986–2001, p. 1998 (https://www.renyi.hu/~barany/cikkek/121.pdf).
**The 2010 PDF could not be opened**: renyi.hu answered 403 Forbidden to the automated request, and I did not try another route.
So I worked from the restatement in I. Bárány, W. Steiger, Comput. Geom. 46 (2013) 173–180, Conjecture 2.3 (PDF p. 3,
https://people.cs.rutgers.edu/~steiger/comgeo1160-1.pdf), which I did open:

> For every d ⩾ 2 there are T₀ > 0 and q ∈ (0,1) such that for all convex bodies K ⊂ R^d of volume one, all T ∈ (0,T₀] and all
> t ∈ (0,qT]: if D_1..D_{m(T)} and C_1..C_{m(t)} are the covering caps of K(v⩽T) and K(v⩽t) from Proposition 2.2, then
> Σ_i V(K(v⩽t)∩D_i) ≪ Σ_i Σ_j V(C_j∩D_i) ≪ Σ_i V(K(v⩽t)∩D_i).

Definitions as printed there: v(z) = min{V(K∩H) : H a closed halfspace containing z}; K(v⩽t) is the wet part. A system X on
K(v = t) is *saturated* if it is maximal with the Macbeath regions M(x,1/2) pairwise disjoint. Put C_i = C^{16}(x_i), where
C(x_i) is a minimal cap and C^λ scales its width by λ; also t₀ = (16d)^{-2d}. ≪ hides constants that depend on d only, with
"n₀" as in their Vinogradov convention. X is not unique, so the claim is for **every** saturated system at each scale. A
counterexample must therefore defeat all choices, as the draft's does: its bounds go through multiplicities, inequality (2)
there.

**q.** The task text and the scouting file say the 2010 paper prints q > 1 and the 2013 paper prints q ∈ (0,1). With q > 1, t
could exceed T and the "small" caps would be larger than the big ones. The proof that the conjecture implies the variance
bound uses t ≤ T. I use q ∈ (0,1). Under both readings, all constructions here have t ≪ T.

Known: d = 2 is Bárány–Steiger Theorem 1.4 (even the single-cap form). The draft `research/two-scale-cap-overlap/PROOF.md`
claims failure for d ≥ 6.

**Literature search** (Dec 2026). arXiv API: "economic cap covering", "cap covering" + "random polytopes",
variance + random polytopes + convex. OpenAlex: all works citing either paper (about 50 and 9). Zenodo; zbMATH Open API; web
search, including a search restricted to hexagonmath.org, zenodo.org and arxiv.org. arXiv:2611.29013 contains no
"conjecture" or "Reitzner" relevant to this question. **Nothing settles d ≥ 3.** Not reached: the 2010 PDF (403).

## 2. Check of the d ≥ 6 draft (exponent level only)

Use multiplicities M_u(y) = #{caps of the u-covering containing y} ≍ V_u(y)/u, the draft's (2). Then
I := ΣΣV(C_j∩D_i) = ∫ M_T M_t and J := ΣV(W_t∩D_i) = ∫_{W_t} M_T. The draft has two layers.
- **Fine funnel.** The body is round in x ∈ R³ and conical in z near the apex (k = 3 "ball variables"), times thin flat
  variables. Small caps reaching height ℓ run from the apex to ℓ: their depth is linear in z and vanishes at ℓ. A point at
  height r and depth ≈ σ/ℓ lies in ≈ ℓ/r of them. Such points make up a fraction r/ℓ of the t-wet layer at height r. Each
  dyadic ℓ ∈ [r,1] therefore adds the same amount: ∫_{shell r} M_t ≈ wet(r)·log(1/r), with wet(r) ∝ r².
- **Coarse weight.** On the funnel, M_T ≈ r^{-a} with a = (d−2)/2: these are the T-caps of the half-cone along generators.
  J ≈ Σ_r r^{2−a}, while I ≈ Σ_r r^{2−a} log(1/r). The ratio is unbounded (≈ log(1/T)) iff a ≥ 2, that is d ≥ 6.

I re-derived both exponents independently, by a visibility computation (M_T(p) ≲ |W_T ∩ (p+K)/2|/T) and by explicit caps; they
agree with the draft's (4), (19), (20) and (10). I did **not** recheck the draft line by line: the fixed-T integrability (14),
the reverse-Fatou step and the regularisation in §6 are unchecked here.

## 3. Mechanism table

The fine funnel is a cone over a base with k − 1 tangential directions of profile exponents m_i; put S = Σ1/m_i. Small caps
of length ℓ have depth ∝ ℓ^{-(k−S)/(1+S)}. At height r, the contribution of length-ℓ caps relative to the wet layer is
(ℓ/r)^E with E = (−1 + (k−1)S − S²)/(1+S).
- k = 2 (d = 3 funnel): E < 0 for every S. The sum over ℓ converges, so there is no funnel gain at all.
- k = 3: E ≤ 0, with equality only for the round profile (S = 1). This is the draft's log.
- k ≥ 4: E > 0 near round. That gives a power gain per shell, but it requires a ≥ (k+1)/2.

Gain condition for a separated two-scale construction: coarse exponent a ≥ (k+1)/2 at funnel points, with k ≥ 3.

Coarse exponent a in M_T ≈ r^{-a} near an apex, by the visibility computation (r = height):
| coarse body near the apex | a |
|---|---|
| round cone in R^d (smooth base) | (d−2)/2 |
| cone over a smooth base with any power profile x^m in one direction | that direction contributes 1/2, independent of m (curvature cancels: affine invariance) |
| half-cone (draft), at the ridge | (d−2)/2 |
| kinked base (lens, ridge of two smooth pieces) | (d−2)/2: the degree-1 kink term drops out of the visibility condition |
| flat or polytopal direction (cylinder B³×I, cone over a cylinder) | 0, up to a log factor: M_T ≈ log(1/τ)/r for the cone over B³×I in R⁵ |
| products with an interval | M_T^{A×I} ≈ Σ_{dyadic ω} M^A_{T/ω}: logs only |
| polytope vertex | log^{d−1}(T/v(y)), with no r-dependence |

Same-scale variant (t = qT): the funnel supplies its own coarse factor (a = 1 for k = 3), and two more round directions are
needed. Again d ≥ 6.

## 4. Obstruction in d ≤ 5 (why every construction tried fails)

In all the cases above, a ≤ (d−2)/2 up to logarithms. With k = 3 we need a ≥ 2, so the power-law mechanism needs d ≥ 6.
In d = 5 the deficit is a factor r^{1/2} per shell, and Σ_r r^{1/2} log(1/r) converges. In d = 4 we have a ≤ 1.
My withdrawn first guess gave a direction with profile x^m the exponent (m−1)/m, from counting normals. That count is wrong
because curvature varies along x^m. The correct equal-volume count gives 1/2.

Remaining loophole, not explored to the end: a **polylog** boost of M_T localised at small r. If M_T ≈ Λ·r^{-3/2} for
r ≤ r₁ and r^{-3/2} above, with Λ r₁^{1/2} ≫ 1, then I/J ≈ log(1/r₁), which is unbounded but only of order log log(1/T).
I found no convex geometry that produces such a localised boost:
- Polytopal far regions have *less* wet volume than smooth ones.
- Corner logs log(T/v(y)) depend on depth, not on r. With t ≪ T they are uniform in the funnel.

Unproved general claim that would kill all power-law constructions in d ≤ 5: for the cone over B ⊂ R^{d−1} and b ∈ ∂B,
|W_u(B) ∩ (b + (B−b)/(1+ρ))| ≲ u ρ^{-(d−2)/2}·polylog(1/u). Even with this claim, a proof of the conjecture would still need
to control polylog correlations, and that is not done.

## 5. Side result (heuristic computation; not proved here): single-cap version vs dimension

Bárány–Steiger (p. 4) say their single-cap Theorem 1.4 fails for d ≥ 3, citing a "truncated cone", details left to the reader.
For the round cone K = {|x| ≤ z ≤ 1}, x ∈ R^{d−1}, with D = {z ≤ h}, the same funnel count gives
Σ_j V(C_j∩D) ≈ σ' h^{(d)/2} Σ_{ℓ∈[h,1]} ℓ^{(d−4)/2}, while V(W_t∩D) ≈ σ' h^{d−2}.
- d = 3: both ≈ σ'h, so **no** failure.
- d = 4: ratio ≈ log(1/h) ≈ ¼ log(1/T).
- d ≥ 5: ratio ≈ h^{-(d−4)/2}.

So the cone refutes the single-cap form only for d ≥ 4. I also found no single-cap failure in d = 3 from cube corners or edge
slabs, by explicit cap counting. The single-cap form in d = 3, which would imply the conjecture in d = 3, is still open here.
This remains a computation; I have not written it as a proof.

## 6. Positive direction, d = 3 (not done)

The single-cap inequality in d = 3 is consistent with every example in §§3–5: for k = 2, E < 0 always. A proof would need
a d = 3 analogue of Bárány–Steiger §§3–5: their Lemmas 3.4 and 3.6 control how a small cap crosses the boundary line of D.
Their remark that "a different proof idea is needed" for d ≥ 3 applies. I have no such proof.

## 7. Files and computations

There are no scripts. All computations in §§2–5 are by hand, with order-of-magnitude constants. **No numerical
experiments were run**, so the table above is unverified by computation. A successor should check it numerically first.
