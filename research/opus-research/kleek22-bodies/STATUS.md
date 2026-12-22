# STATUS: Klee K22, xi^{s,f}(n,r), n >= 3 (convex bodies, similarity)

*AI-generated research draft, not peer reviewed.*

**PARTIAL: n = 3 solved for all r, see PROOF.md (awaiting independent review).**
* xi^{s,f}(3,r) = ceil((3r+8)/4) for r >= 3, r != 4; xi^{s,f}(3,4) = 6. Tetrahedra: 5.
* The dimension-count lower bound beta(n,r) is NOT always attained: xi > beta for every n >= 3 at r = n(n+1)/2 - 2.

Open: every n >= 4 (PROOF.md, Section 7, explains the two obstacles: possible "fractal" bodies in the lower bound, and degenerate strata such as
polygon x tetrahedron in the upper bound). S^v(n,r), r > n: not attempted.

Dead end: asking the whole map (flat -> polar tuple) to be a submersion at every polytope; it fails for large N when many facets pass through one point.

Files: PROOF.md; check_bodies.py (`python3 check_bodies.py all`; numpy, scipy, python-flint).
