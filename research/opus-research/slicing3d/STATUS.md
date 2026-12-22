# Sharp slicing for symmetric convex bodies, geometric routes: status

AI-generated research draft, not peer reviewed. **Verdict so far: NOT SOLVED (work in progress).**

Question: for K=-K convex in R^n, is L_K=(det Cov K)^{1/(2n)}/|K|^{1/n} <= 1/sqrt(12)?

## Key observation (to be written out in PROOF_LOCAL form)
Scale so that Q=[-√3,√3]^n (Cov=Id). If K ⊂ Q and ∫_{Q\K}(|x|^2-(n+2)) dx >= 0 then L_K <= L_Q
(AM-GM for det Cov + Bernoulli for v^{1+2/n}). If the facet centres of Q are in K (true for the least-volume circumscribed
parallelepiped) and K ⊃ Q/(1+δ), then on every facet G=‖·‖_K-1 is convex, >=0, G(0)=0, and
∫_facet G(z)(|z|^2-(n-1))dz >= (2/(n+2))∫G  (sign averaging + Harris inequality + one-dim. convexity).
This gives local maximality of the cube with explicit neighbourhood, all n.

## Plan
1. write that proof; 2. numeric search on symmetric polytopes; 3. polytopes with n+1 pairs of facets.
