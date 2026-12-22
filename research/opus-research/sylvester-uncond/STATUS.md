# Status (AI-generated research draft, not peer reviewed)
Aim: remove the October 2026 preprint from Theorem 3 of ../sylvester/PROOF.md.
Plan (both cases appear to work on paper; not yet verified):
* (b): sections r(z)*triangle, r concave. J = b^2 v/a^4 (a=int r^2, b=int r^4, v=variance of density r^2/a).
  1. Straightening one end (nested level intervals) increases v: r may be taken nonincreasing.
  2. b=int f^2 is convex in f=r^2; perturbations f = (f1+f2)/2 with sqrt(f_i) concave, same mass/mean/variance, exist
     as soon as -r'' has 2 points in its support. So the maximiser is affine or has one kink.
  3. Remaining polynomial inequality in 3 shape parameters.
* (a): Cov=I, V=|K|. Longest chord 2M through 0 gives V >= 2M/0.15 (Ball's body in the plane + planar symmetric bound 1/12);
  sqrt(3) <= rho <= M and E rho^5 = 5 E rho^3 give V >= 34.8 if M <= 2.6. Needed: V > 33.89.
