# STATUS (in progress): Klee K22, xi^{s,f}(n,r), n >= 3 (convex bodies, similarity)

*AI-generated research draft, not peer reviewed.*

N = r+1, sigma = n(n+1)/2, D(d) = (n+1)d - sigma + 1 = dimension of the conformal affine maps R^n -> R^d. Naive bound: D(d) >= nN.

Findings so far (proofs being written out):
* The conjecture "naive bound always attained" is FALSE. If N <= d and D(d) = nN exactly, then d is not enough: the N supporting
  hyperplanes along the facets have a common point or a common direction, so dilating/translating the flat does not change the section to first order;
  the derivative of the (Lipschitz) section map is singular a.e., area formula => null image. First case: n=3, N=5, d=5, so xi^{s,f}(3,4) >= 6.
* n = 3, expected complete answer: xi(3,r) = ceil((3r+8)/4) for r != 4, xi(3,4) = 6; tetrahedra: 5.
  Upper bound: no transversality of the whole (flat -> polytope) map is needed. Solve the linear relations between slack coordinates EXACTLY
  (blocks of n+1 facets, as in kleek22-sim Lemma 6; circuits and signs fixed on finitely many strata), use the implicit function theorem only
  for the conformality condition on the remaining scale factors.
* n >= 6: there are cases (first n=6, N=8,9) where polyhedral charts need more dimensions than the count but the area-formula argument does not apply.
