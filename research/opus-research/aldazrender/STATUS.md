# STATUS (working file): Aldaz–Render, entire Dirichlet data on nonhyperbolic quadrics

*AI-generated research draft, not peer reviewed.* Target: arXiv:2404.16735, question after Theorem 2.

- Class: q = Σ a_j² x_j² + Σ b_j x_j + c, some a_j ≠ 0. Remaining class confirmed: (paraboloid or parabola) × ℝ^l, l ≥ 1.
- Plan (new route, does not use the repository notes):
  1. Confocal-paraboloid coordinates x = A(r)y, z = (|y|²−r²)/2. With flat frequency ζ the operator Σ(∂_i²+ζ²y_i²)
     commutes with everything, so the equation separates to an equation on (0,∞)×S^{p−1} with parameters (λ, ζ), λ = κ².
  2. Instead of circles in κ (which cross resonances λ<0), use a Hankel contour in λ: |arg λ| ≤ 2π/3, |λ| ≥ C K²,
     factor e^{λ/K}. There the form is coercive for ALL complex |ζ| = K: no spectral avoidance needed.
  3. Weighted (analytic) estimates in spherical degree, exterior continuation by Gronwall, then double contour + polarization.
- To do: sympy checks, literature search, write PROOF.md.
