# Sharp slicing for symmetric convex bodies, geometric routes: status

AI-generated research draft, not peer reviewed.

**Source question** (https://arxiv.org/abs/2407.01353, (1.2)): is L_K ≤ 1/√12 for every convex K = −K in R^n?
**Verdict: PARTIAL. The conjecture is NOT SOLVED for any n ≥ 3, and no counterexample was found.**

## Proved (see PROOF.md)
1. The cube is a strict local maximiser among symmetric bodies, every n ≥ 2, explicit neighbourhood (route 2 of the task).
2. The simplex is a strict local maximiser among all bodies, every n ≥ 2, explicit neighbourhood.
3. Symmetric polytopes in R³ with at most 8 facets satisfy L_K ≤ L_cube (exact computer algebra).
4. The octahedron is a strict local maximiser among symmetric bodies in R³, with L_O/L_cube = (243/250)^{1/6} = 0.99528.
5. Criterion: K ⊂ P, Cov P = Id, ∫_{P∖K}(|x|²−(n+2)) ≥ 0 implies L_K ≤ L_P (no smallness needed).

## Why route 1 does not close dimension three
* In the plane, shadow systems leave only parallelograms as local maximisers. In R³ this is false (item 4), so a proof must compare values and cannot only exclude local maxima.
* Known necessary conditions: no boundary point of positive curvature (Meyer–Reisner, arXiv 1512.02927); indecomposability under symmetric shadow movements, and a cross-polytope if there is a simplicial vertex
  (Kipp, 2407.01353); polar body with few Minkowski summands (2411.08722). None bounds the number of facets; Meyer–Reisner list even "is a maximiser a polytope?" as open.
  The polar of a simple polytope is simplicial, hence indecomposable, so simple polytopes with any number of facets pass the last test.
  **Missing step: a bound on the number of facets of a maximiser (or a stability estimate good enough to replace it).**
* 10 facets (6 parameters): not treated. Two caps that overlap give many combinatorial cases with rational functions of high degree, and the margin near the octahedron is only 2.8 % in L^6. Lemma 1 plus Theorem 3 settles those K = P ∩ slab
  with ∫_{P∖K}(q_P−5) ≥ 0, P having 8 facets.

## Dead ends
* Treating the 8 octants of K independently inside an inscribed octahedron/circumscribed cube: false. Taking conv(simplex, (1,1,1)) in every octant gives E|x|² = 0.70 against the needed (1/2)^{2/3} = 0.63 (in [−1,1]³); convexity across octants is needed.
* Using only the least-volume parallelepiped Q (no further linear map) and E|x|²: false globally, already for the affine regular hexagon in the plane (5/3 against 3/2). The determinant is needed away from the cube.

## Numerics (floating point, exploration)
`search.py n N trials seed`: about 110 ascents with n = 3, N = 4–9 and n = 4, N = 5–7 facet pairs. Every run ended at the cube value or (n = 3) the octahedron value, (n = 4) the value of octahedron × segment (6 log(L_cube/L) = 0.0283995 in R³), up to unfinished convergence of 1e-5.
L/L_cube: octahedron 0.99528, cross-polytope in R⁴ 0.98985, 24-cell 0.95877, dodecahedron 0.96827, cuboctahedron 0.97394, [−1,1]⁴∩{|Σx_i| ≤ 1} 0.99402.
The cross-polytope in R⁴ also looks like a local maximiser (3000 random perturbations of its 16 facets; not proved).

## Next steps for a successor
1. Bound the number of facets of a maximiser in R³, or find a global choice of position replacing Lemma 2.
2. Polytopes with n+1 facet pairs in R^n for all n. Useful identity: with X uniform on [−1,1]^n, T = b·X, v = P(|T| ≤ 1), u_i = (1−X_i²)/2, g = 1_{[−1,1]}: 3E[X_iX_j g(T)] = vδ_ij + b_ib_j(3−2δ_ij)E[u_iu_j g''(T)]. The claim is det N ≤ v^{n+2} for this matrix N.

## Commands
    python verify_eight_facets.py      # exact, about 20 s, < 1 GB
    python checks_float.py; python checks_simplex_cross4.py     # exploration, seconds
Expected output of the first (the two `boxes` lines are the certificates):
    I : degrees [4, 4, 4] R(2,2,2) = 112/10125
        boxes, max depth, lower bound: 1 0 112/10125
        octahedron: gradient [0, 0, 0] Hessian [[-15/32, 5/32, 5/32], [5/32, -15/32, 5/32], [5/32, 5/32, -15/32]]
    II: degrees [4, 4, 10] value at (1,1,0) = 28/30375
        boxes, max depth, lower bound: 1 0 28/30375
        octahedron: gradient [0, 0, 0] Hessian [[-15/32, 5/32, 5/32], [5/32, -15/32, 5/32], [5/32, 5/32, -15/32]]
