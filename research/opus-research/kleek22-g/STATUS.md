# Status: Klee K22, affine case, exceptional values N = k(n+1), 2 <= k < (n-2)/2 (slug kleek22-g)

*AI-generated research draft, not peer reviewed.* Works on top of `../kleek22-high/PROOF.md` (not yet refereed when this was started).

**Verdict: OPEN, work in progress.**

Notation: hat u = (1,u), e = (1,0,...,0), K non-archimedean ordered field, bar = standard part, W = 2n+2 finite points.
Condition (5): 0 in int conv(bar W) (equivalently e = sum gamma_w hat w with all gamma_w positive units).
Claim G as understood: W satisfies (5) and is in convex position ==> there is a partition W = B + T, |B|=|T|=n+1, B a bar-basis, with
T K-dependent, or some x in B with finite coordinates over T and e not in cone_K(B - x).

Plan: (1) adversarial computer search for counterexamples of Claim G, exact incidences, several scales; (2) proof by weighted matroid
potentials; (3) tensor reformulation: a chart is a choice of R_i in Q^k with sum lambda_i R_i (x) hat u_i = f (x) e, lambda finite > 0;
type I iff the R_i positively span Q^k (Sarkaria/Tverberg form).
