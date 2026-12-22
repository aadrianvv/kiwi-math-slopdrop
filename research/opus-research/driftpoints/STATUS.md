# STATUS (work in progress) - driftpoints
AI-generated research draft, not peer reviewed. Nothing below is proved yet; this is the working plan.

Source: Moerters-Peres, Brownian Motion, Selected Open Problem 1(d), p. 383.
Modulus sqrt(h) L(h), L(h)=(log e/h)^p. CONJECTURED TEST: drifts of this modulus can create double points
iff  int_0 L(h)^{-5} dh/h < infinity, i.e. critical p = 1/5, and p = 1/5 is harmless.

Construction (p>1/5): f1 = plane Peano/Hilbert curve amplified by L at each scale in coordinates 1,2, f2 the same in
coordinates 3,4. Near pairs at time scale h, distance <= sqrt h: probability (1/L) (being near the boundary of a cell)
* L^-2 (first arm) * L^-2 (second arm) = L^-5, better than L^-4 for independent increments.

Lower bound: energies E(r,d) = iint theta((z-z')/d) phi_{r^2}(g-g') dmu dmu, theta = chi*chi smooth compact support.
 A_r = E(kr, r^2); A_{2r} = A_r - Loss_r + Cross_r; sum(Loss+Cross) <= C * energy (theta flat to 2nd order at 0
 makes the polynomial tails absorbable). A_r >= c L^-4 by volume. Claim Loss+Cross >= c A/L per scale (geometrically
 weighted average over scales): follow the "time label" of points on a straight segment of length R >> L sqrt(d).
 If bad events at scale r have probability << 1/L, the label moves by << (R/L)^2 along the segment, but the image of
 a time cell of size d has diameter <= L sqrt d, contradiction.

UPDATE: full argument found on paper for both sides, exact test sum L(4^-j)^-5 (under L(h^2)<=C L(h) for the
negative side). Writing PROOF.md. Tracking is done per time-sheet, with thresholds eps_r = eps*min(r/r1,r1/r)^(1/8), so no log loss.
