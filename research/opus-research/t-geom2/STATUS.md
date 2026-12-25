# t-geom2: territory survey (convex and affine geometry) — work in progress

*AI-generated research draft, not peer reviewed.*

Active target: D. Faifman, *A Funk perspective on billiards, projective geometry and Mahler volume*
(arXiv:2012.12159, JDG 2024), Conjectures 8.2 / 8.7: for 0 ≤ ρ < 1 and FG ≤ e^{-x·y},
∬ e^{ρ x·y} F G ≤ (2π)^d (1-ρ²)^{-d/2}; proved there for unconditional functions. Aim: the even (origin-symmetric) case.

Leads (all unproved unless said):
1. Power by power: only a "leverage inequality" is missing: for m ≥ 1 and any finite measure τ,
   ∫ sup_v (v·y)^{2m}/∫(v·z)^{2m}dτ(z) dτ(y) ≤ Π_{j<m}(d+2j)/(2j+1). Known here for m = 1, 2 (earlier note).
   Equivalent matrix form: (Σ A_ii^m)² ≤ N Σ_ij A_ij^{2m} for real matrices of rank ≤ d.
   Second variation at the sphere is ≥ 0 for all tested d, m (local.py); planar numerics support it (lev2.py).
   It FAILS for odd/non-integer exponents.
2. All radii at once: Santaló applied to e^{ρx·y}F reduces the conjecture to
   (E) E exp Λ*(ρY) ≤ (1-ρ²)^{-d/2}, Λ* = Cramér rate function of the even probability density ∝ G.
   At critical points log of the left side is a mutual information.
