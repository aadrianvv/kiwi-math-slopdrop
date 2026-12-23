# Affine surface area is not quasi-concave under Minkowski addition (an obstruction, not a solution)

*AI-generated research draft, not peer reviewed.*

**Verdict: PARTIAL.** This file does **not** settle Bárány's uniqueness conjecture ([Böröczky's survey, Conjecture 9, p. 130](https://real.mtak.hu/86263/)) or [Sheng–Trudinger–Wang](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf), Remark (3), in any dimension. It proves one negative statement that rules out the most direct route. See STATUS.md for everything else.

## Statement
Let n ≥ 3 and Ω(C) = ∫_{∂C} κ^{1/(n+1)} dH^{n-1}. For every δ > 0 there is a convex body K in R^n with smooth boundary of positive curvature, within Hausdorff distance δ of the unit ball B, such that

  Ω((K + (−K))/2) ≤ (2^{1−n(n−1)/(n+1)} + δ) Ω(K),  Ω(−K) = Ω(K).

The constant is at most 2^{-1/2}. Hence Ω is not quasi-concave under Minkowski combination of smooth uniformly convex bodies, and no power Ω^α, α > 0, is concave under it.

Sheng–Trudinger–Wang, Remark (2), say it is open "whether the functional A in (1.1), or A^α for some small α > 0, is concave for general convex hypersurfaces". If "concave" is read with respect to Minkowski addition, the answer is no for closed hypersurfaces in every R^n, n ≥ 3. Other readings of the remark are not addressed.

## Proof
Put N = n−1, p = n/(n+1), S the unit sphere, |S| its area. For a convex body C let A_C(u) be the restriction to u^⊥ of the Hessian of h_C at u, defined for a.e. u (Alexandrov). We use the standard formula Ω(C) = ∫_S (det A_C)^p du, and that (det A_C) du is the absolutely continuous part of the surface area measure, so ∫_S det A_C ≤ H^{n−1}(∂C).

**Construction.** Let H⁺ be the closed upper hemisphere of S. Let F_j be a finite 1/j-net (geodesic distance, j ≥ 2) of S∖H⁺, contained in S∖H⁺. Let P_j = conv(H⁺ ∪ F_j) and K_j = P_j° (polar body). So h_{K_j} is the gauge of P_j.

*(a) K_j → B.* An open spherical cap of radius > 1/j has a centre v that lies in H⁺ or within 1/j of a point of F_j, so it meets H⁺ ∪ F_j. Therefore cos(1/j)B ⊂ P_j ⊂ B, and B ⊂ K_j ⊂ B/cos(1/j).

*(b) A_{K_j} = I on the interior of H⁺.* Rays through interior points of H⁺ leave P_j ⊂ B at the point of H⁺ itself, so h_{K_j}(x) = |x| near them.

*(c) A_{K_j} = 0 a.e. on {u : dist(u,H⁺) > 2/j}.* Let y be the boundary point of P_j in the direction u and take a supporting hyperplane of P_j at y. The open cap of S beyond it contains no point of H⁺ ∪ F_j, so by (a) its radius is at most 1/j. The point y is a convex combination of points of H⁺ ∪ F_j in the hyperplane. These points and u all lie in the closed cap, so the points are within 2/j of u and belong to F_j. This holds for all directions near u. Since F_j is finite, only finitely many faces occur, and the gauge of P_j is piecewise linear near u.

**The three areas.** Let E_j = {u ∈ S∖H⁺ : dist(u,H⁺) ≤ 2/j}, and M_j = (K_j − K_j)/2. Then σ(E_j) → 0. By Hölder, for every body C,

  ∫_{E} (det A_C)^p ≤ σ(E)^{1−p} H^{n−1}(∂C)^p.  (1)

- By (b), Ω(−K_j) = Ω(K_j) ≥ |S|/2.
- A_{M_j}(u) = ½(A_{K_j}(u) + A_{K_j}(−u)) a.e. For a.e. u outside E_j ∪ (−E_j), one summand is I and the other is 0, so A_{M_j} = I/2 and (det A_{M_j})^p = 2^{−Np}.
- By (1), with surface areas bounded because M_j → B, Ω(M_j) ≤ 2^{−Np}|S| + o(1).

So limsup Ω(M_j)/Ω(K_j) ≤ 2^{1−Np}, where Np = n(n−1)/(n+1) ≥ 3/2 for n ≥ 3.

**Smoothing.** Every convex body C is a Hausdorff limit of smooth bodies C_ε of positive curvature with Ω(C_ε) → Ω(C). A proof is in ../../lattice-affine-area/UNIQUENESS-3D.md, "Passage to arbitrary convex bodies": the averaging over random matrices, Fatou, and upper semicontinuity argument there does not use the dimension. Apply this to K_j. Upper semicontinuity of Ω gives limsup_ε Ω((K_{j,ε} − K_{j,ε})/2) ≤ Ω(M_j). Take j large, then ε small. ∎

## Not claimed
- Nothing about bodies that are maximisers. The K above are not claimed to be maximisers in any container, so the statement is compatible with uniqueness.
- Novelty: not found in the searches in STATUS.md. The example is elementary and may be folklore.

## Steps to check first
(c); and the use of A_{M_j} = average of the two Hessians a.e., which is correct for support functions but would not be for surface area measures.

## Credits
The smoothing lemma is from the earlier draft cited above. The support representation is standard (e.g. Schneider; Zhao, arXiv:1509.05485).
