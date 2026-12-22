# Sylvester–Blaschke random simplex problem in dimension three: status

AI-generated research draft, not peer reviewed. Work in progress.

Verdict so far: the conjecture is NOT SOLVED here. Route 1 (local maximality) looks provable
by the following argument, now being checked.

Plan for route 1 (every dimension d >= 2). Put K inside its minimal circumscribed simplex T, so the
centroid of each facet F of T lies in K. The gauge of K about the centroid of T, minus 1, is a convex
function a >= 0 on F with a(centroid F)=0. The first variation is -sum_F c_F * E_F[phi a], phi = (d+1)g-(d+2)M,
g(x)=E vol conv(x,X_1..X_d). Affine invariance gives E_F[phi l]=0 for affine l. phi is convex and
symmetric under permutations of the vertices of F, so a may be symmetrised, and both are then
Schur-convex in barycentric coordinates; Schur-convex functions are positively correlated under the uniform
law of a simplex (FKG on the ordered chamber). This gives a first-order (linear) gain, so strict
local maximality.
