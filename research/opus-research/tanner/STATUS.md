# Tanner's Conjecture 1 (equal intersection volume): STATUS (work in progress)

AI-generated research draft, not peer reviewed. **Verdict so far: NOT SOLVED (work started 2026-12-22).**

Source: R. M. Tanner, Pacific J. Math. 52 (1974), p. 615, <https://msp.org/pjm/1974/52-2/pjm-v52-n2-p31-p.pdf#page=6>.
S arbitrary simplex, S^ regular simplex centred at the origin, s(r) = mu_{n-1}{X in S : |X| = r}, s^ likewise.

- Conjecture 1. If int_0^{r0} s^(r) dr = int_0^{r0} s(r) dr then s^(r0) <= s(r0).
- Conjecture 2 (both simplices formed by hyperplanes all at the same distance d from the origin): s^(r) <= s(r) for all r.

Conjecture 2 is proved in arXiv:2612.06442 (Jin, Li, Tan, Wang, Cor. 4.5), which says explicitly that Conjecture 1 is different.
No proof of Conjecture 1 found so far.

## Progress log
- Numerics (d=3): no counterexample; constrained minimisation always returns the regular tetrahedron.
- Strategy for d=3 (looks closed on paper, being checked): Lagrangian J = s - kappa v, kappa = kappa(b0) from the regular simplex.
  Decompose J over the cones on the 4 facets: J = sum_i int_{Delta_i} G_{b_i}, G=-kappa R^3/3 (R=b/cos phi<1), 1-kappa/3 (R>=1).
  Cell claim: int_Delta (lambda - G_b) <= value at the regular face, for EVERY spherical triangle Delta and every b (numerically true).
  Reduction to right triangles with leg h, angle alpha: function Phi(b,h,alpha); convex duality in the multiplier tau of alpha;
  uniqueness of the critical regular triangle becomes monotonicity in beta of
  c^2 = (q^2/3)[tan^2 b (1-k/kappa)+4 sin^2 b k/kappa], k(b)=2(pi/3-b)/(pi/3-b+sin b cos b), q=1-k sin^2 b/3.
  Case 0 not in P: use the nearest point z of P to 0 as centre, only <=3 cells occur; needs a separate inequality (kappa,t).
- d>=4: idea = reflection/Borell-Brascamp-Lieb proof of arXiv:2612.06442; for unequal offsets the chart stays convex (Lorentzian form),
  stationarity gives rank-one ridge matrix with weight 1-kappa(1-|x|^2)/2, but this weight has the wrong monotonicity for BBL.
- d=3 proof found on paper (being certified/written): for fixed b a maximising triangle Delta has every edge containing its full chord of the cap
  (first variation: int_edge g(p) p dt = 0 and one sign change is impossible), hence circumcentre u; the edge equation at fixed circumradius has
  one solution when kappa<=2 (identity r-(1-kappa/3)^2 >= (kappa/3)(1-y)^2(2-(kappa/3)(1+2y))), so Delta is regular; kappa in (2,3) by crude bounds;
  then the 2-variable maximum over (b,h) has a unique critical point (1-D monotonicity). Remaining computations are 1-D/2-D interval checks.
