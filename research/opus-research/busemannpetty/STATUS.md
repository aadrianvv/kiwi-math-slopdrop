# Busemann–Petty problems: status (AI-generated research draft, not peer reviewed)

Source: H. Busemann, C. M. Petty, Problems on convex bodies, Math. Scand. 4 (1956), 88–94,
https://journals.msp.org/mscand/article/download/2869/2868/2900

Verdict so far: NOT SOLVED (work in progress).

Problem chosen: **Problem 9** (p. 92): "Can the ratio P(u)/A(u) be constant for K that are not ellipsoids?"
Here p is a boundary point, H(u) the central plane for which the cone with apex p over K∩H(u) is largest,
P(u) the area of the projection of K to H(u) along p. It is not treated in the earlier notes.
Reformulation: P/A at p equals h_{ΠK}(p)/h_{IK}(p) (projection body over intersection body), so the question is
whether ΠK = c·IK with c>1 has a non-ellipsoidal centrally symmetric solution.
Any reflection symmetry of K (linear) forces c=1, hence an ellipsoid. So look for K without reflections.
Plan: Ad-invariant bodies in su(3)=R^8 (reduces to a one-variable equation by Harish-Chandra's formula).

## Working notes (exploration, unproved unless stated)
* Near the ball h=1+εf (f even, no degree-2 part): P/A(p)-1 = (ε²/2)|S^{n-2}|-normalised Q_f(p)+O(ε³), with
  Q_f(p)=avg_{v⊥p}(∂_p f(v))² − (n−1)|avg_{v⊥p} ∂_p f(v) v|². So one first needs f with Q_f constant.
* Ad-invariant f on the Lie algebra of a compact rank-two group (dihedral order 2g, g=3,4,6; n=2+2g; θ = angle in the
  Cartan plane, walls at multiples of π/g, s=sin gθ): with R = Funk transform of f, b=R', m=f',
  (∂²+1)(s² m²) = (2g+1) s (∂²+(g+1)²)[ s(1+A[b²]) ], A = inverse Funk transform (local differential operator, shift π/2).
* Obstruction for g=3,4: w=s²m² solves (∂²+1)w = (2g+1)s(...) on the circle of length π/g (π/3); evaluating the periodic Green
  function at a wall gives w(wall)=positive constant + positive·R''², so a C² solution with w(wall)=0 cannot exist. The rank-two
  adjoint route to Problem 9 near the ball is dead (g=6 not decided; dimension count overdetermined by 2).
* Problem 10 (r-flats, 3≤r≤n−2, still open per Goel Dec 2026): every polytope norm is a subspace of ℓ_∞^J, so the convexity
  question is equivalent to: is G(N)=1/|{x∈R^r: |<n_j,x>|≤1, j≤J}| (N=(n_1..n_J)) the restriction of a norm on Λ^r R^J.
  A finite rational certificate ΣΛ^rN_i=Λ^rN, ΣG(N_i)<G(N) would disprove it. Searching.
* Problem 10 numerics: for r=3, J=5,6,7 and symmetric targets the cutting-plane LP always finds a calibration (no counterexample).
* Problem 6 candidate route (affine invariant): averaging h_K(u)A_K(u) against the cone measure of K° shows Problem 6 follows from
  (A)  density at 0 of <X,Y> (X uniform in K, Y uniform in K°, independent) >= its value for the ball,
  i.e. ∫ h^{-(n-1)} A du >= (κ_{n-1}/κ_n)|K| ∫ h^{-n} du. Second variation at the ball is strictly positive in all degrees ≥4. Testing.
* Problem 6 reductions (all proved by short Hölder arguments, to be written up):
  Problem 6 <= (*) |IK| >= (κ_{n-1}/κ_n)^n |K|^n |K°|  <=  (D) |K°| det((n+2)Cov K)^{1/2} <= κ_n
  ((n+2)Cov K = I for the unit ball). (D) has strict positive second variation at the ball modulo linear maps. 
  Plan: test whether |K°|² det Cov K increases under Steiner symmetrization.
* STRONG LEAD (Problem 6, all n): (D) is numerically monotone under Steiner symmetrization (0 violations in 3500 random tests, n=2,3).
  Functional form: for even log-concave probability f, (D_f): log((2π)^n/∫f°) >= relative entropy D(f || Gaussian with same covariance);
  for f=c·exp(-||x||_K²/2) this is exactly (D). Heat-flow proof idea (Nakamura–Tsuji / Cordero-Erausquin et al.): with f_t=f*γ_t,
  f_t=e^{-V}, W=V*, Y~e^{-W}: d/dt log∫f_t° = ½E_Y[tr(D²W)^{-1}-|Y|²], d/dt D = -½[J(f_t)-tr Cov(f_t)^{-1}], so it suffices that
  (H)  E_Y[tr (D²W)^{-1} - |Y|²] >= J(X) - tr Cov(X)^{-1}.  True to second order at Gaussians (factor k-2 on Hermite degree k).
