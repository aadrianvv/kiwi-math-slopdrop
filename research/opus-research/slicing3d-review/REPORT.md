# Referee report on `research/opus-research/slicing3d` (PROOF.md, STATUS.md, verify_eight_facets.py)

AI-generated referee report, not peer reviewed. The folder does not claim the sharp slicing conjecture, and nothing below supports such a claim.

## Verdicts

| Claim | Verdict | New? (limited search) |
|---|---|---|
| 1. Cube, strict local maximiser among symmetric bodies, all n ≥ 2, explicit η_n | **Correct** | n = 2 known (global planar result). No earlier source found for n ≥ 3 |
| 2. Simplex, strict local maximiser among all bodies, explicit neighbourhood | **Correct** | n = 2 known. For all n the statement **follows from Theorem 1.1 of the OpenAI preprint of 5 October 2026** (simplices are the unique global maximisers), if that preprint is right. What remains is a short independent proof |
| 3. Symmetric polytopes in R³ with ≤ 8 facets | **Correct** (computer-assisted, exact; reproduced independently) | No earlier source found |
| 4. Octahedron, strict local maximiser among symmetric bodies in R³; ratio⁶ = 243/250 | **Correct** (existence of ε only) | No earlier source found |
| 5. Criterion (Lemma 1 / Corollary 5) | **Correct** | Elementary; the finite form of Rademacher's derivative formula, see below |

No mathematical error was found. The fixes requested are to the prior-work paragraph and some wording.

## What was rederived by hand

**Criterion (5).** Normalisation: L_K^{2n} = det Cov K / |K|², with Cov about the centroid of K and M_K the second moment about 0.
- With v = |K|/|P|, tr(M_P^{-1}M_K) = n − |P|^{-1}∫_{P∖K} q_P ≤ n − (n+2)(1−v) ≤ n v^{1+2/n}, then AM–GM gives det M_K/|K|^{n+2} ≤ det M_P/|P|^{n+2}.
- "Centred" is needed only for P (so that the right side is L_P^{2n}). K need not be centred, because det Cov K ≤ det(M_K/|K|). Theorem 2 uses this. Equality forces v = 1, so K = P.

**Lemma 2.** The first variation of volume under ℓ_1 → ℓ_1 + tℓ is ∫_{F_1} ℓ/|∇ℓ_1|, and K stays inside P_t.
- For small t the perturbed body is again a parallelepiped (simplex, member of the family P_a), so the minimiser has the right type.
- Existence is by compactness: K contains a ball, and bounded volume then bounds the diameter. PROOF.md says this for Theorem 1 but not for Theorem 2; it is the same argument.
- Lemma 2 needs only a local minimiser, which is what 5b supplies.

**Lemma 3.** The cone decomposition, the constant E|y|² = m(d+2)/d on every facet, the symmetrisation over the facet's group (whose only fixed point is the centre), the monotonicity of H(s)/s and the single sign change were all rechecked; 1+c_d = (d+1)(d+2)/(d(d+3)) is right.
- The induction uses only the weak form E[φ|t|²] ≥ Eφ·E|t|², so c_0 being undefined does no harm.
- The constant is sharp: G = gauge of T gives equality.

**Formulas (1), (2)** hold as stated.

**Theorem 1.**
- Position step: the two pyramids give 1+s/n ≤ (1+η)^n ≤ 1+δ_n/n, so Q ⊂ (1+δ_n)K.
- Constants: κ = 2/(n+2), δ_n = 4/((n+3)((n+2)²+2)), η_n = δ_n/(2n²) = 2/(n²(n+3)((n+2)²+2)). This agrees with the claim.
- Affine normalisation: hypothesis, volume minimisation and conclusion are all invariant under linear maps, and Q is mapped to [−√3,√3]^n only after it has been chosen. There is no interaction.

**Theorem 2.** All steps rechecked: σ ≤ (1+η)^n−1 ≤ δ/(2n+1); c ∈ int S₁; S−c ⊂ (1+δ)(K−c); R² = n(n+2), h²+m = n+2, κ = 2/n, δ'_n = 4/((n+3)(n²+2n+2)).

**Theorem 3, reduction.** A symmetric polytope has an even number of facets, so 3 or 4 pairs.
- The linear dependence among four normals, scaled so that its largest coefficient is 1, gives every case with 1 ≥ b ≥ c ≥ d ≥ 0. Degenerate cases: a repeated normal, or τ ≤ 0, gives the cube; d = 0 gives λ = 1 in case II.
- τ ≤ 2c and τ ≤ 2b hold, so a cap can cross only the face y₃ = 2. Cases I and II are therefore exhaustive, and the parameter boxes contain all of them. No combinatorial type is missed.
- L_K^6 = det N/(1728 v⁵) is right, and positivity of R_I, R_II is exactly the inequality needed. The script works in rational arithmetic throughout, and positive Bernstein coefficients do imply positivity on the closed box.

**Theorem 4.** The missing ε is not a gap: the theorem asserts existence, and the contradiction argument proves it, including the equality case.
- 5a: the two analytic branches have the same value, zero gradient and the same negative definite Hessian at (1,1,1). Each branch is therefore < L_O near that point, whichever is active.
- 5b: B must be small enough that P_a determines a. That is what "small" has to mean and should be said. The limit argument is then complete, the minimiser is interior and all 8 facets are present.
- 5c: split vertices are handled correctly. New edges of F lie on planes that touch T only at a vertex, and ∂F → ∂T, so these edges shrink to vertices; the cones over them have |y−c|² → 20/3. The bounds 5+1/3 (triangles) and 22/3 (remaining cones) are right.
- 5d: directly, |O| = 4/3 and Cov = I/10 for conv(±e_i), so 1728·(1/1000)/(16/9) = 243/250.

## Independent computations

`ref_exact.py` (exact; imports nothing from the author) derives the cap moments differently, by inclusion–exclusion of corner simplices.
- They equal a direct exact facet triangulation of K at 141 random rational (b,c,d) (60 in case I, 81 in case II).
- The minimal Bernstein coefficients are 112/10125 (I) and 28/30375 (II), at the octahedron corner; the value 243/250, the zero gradients and both Hessians also agree with the author's.

The author's `verify_eight_facets.py` was rerun and prints the output stated in STATUS.md.

`ref_numeric.py`, `ref_facet.py` (floating point, exploration only):
- Random bodies in the stated neighbourhoods of cube and simplex, n = 2, 3, 4, and in neighbourhoods 20 and 100 times wider: L never exceeds the claimed maximum beyond 4e-15.
- The integral criterion for the cube: minimum of avg_{Q∖K}|x|² − (n+2) is 0.289 (n = 3) and 0.249 (n = 4) at δ = δ_n, but negative (−0.005, −0.157) at δ = 0.1. So the argument is not wastefully weak, and it cannot be pushed to large δ unchanged.
- 1500 random parallelepipeds (6 facets, as expected L = L_cube to 5e-9) and 20000 random symmetric 8-facet polytopes: none above the cube.
- 15000 perturbations of the octahedron (moved vertices with extra vertices, moved facets with extra facets, bodies between), size up to 0.15: none above L_O.
- Lemma 3 for d = 2 as a linear programme over **all** discrete convex G on a grid (169 points in the square, 91 in the triangle): the minimiser has the value of the gauge function on that grid (1.2101, 1.2169; the excess over 1.2 is discretisation). For d = 3, 4, random piecewise linear G never beat the bound, apart from sampling error of 4e-4 for the gauge itself.
- 5c with P having up to 12 vertices: avg q_P − 5 on P∖K is at least 0.319 at δ = 0.003 (limit 1/3, proof uses 1/6).

## Prior work

- **OpenAI, "A sharp entropy bound and the simplex inequality for isotropic constants", 5 October 2026** (github.com/openai/math). I read the abstract and introduction, not the proof. Theorem 1.1: for every n and every convex body, L_K ≤ L_simplex with equality only for simplices. This contains Theorem 2 without its explicit radius, which no longer matters. It says nothing about the symmetric bound with the cube.
  Klartag–Lehec (arXiv 2611.32328) state that they do not assess that proof; arXiv 2611.41211 treats it as a solution but reports not having managed to digest it. The sharp symmetric bound is still quoted there as conjectural.
- **Kipp, arXiv 2411.08722**, Section 7: for n ≥ 3 "no local maximizers seem to be known (in particular, it seems to be unknown whether simplices are actually local maximizers)". PROOF.md quotes this correctly.
- **Kipp, arXiv 2407.01353**: Theorem 1.3 (a symmetric polytopal local maximiser with a simplicial vertex is a cross-polytope) and Theorem 1.4 (zonotopes with a cubical zone) are necessary conditions only; Section 6 says it is unclear whether such maximisers exist. Theorem 4 shows that the cross-polytope case occurs for n = 3.
  Section 6 also finds the maximisers among zonotopes with ≤ n+1 generators. That is an analogue of Theorem 3 for another class; neither contains the other.
- **Rademacher (1404.5662), Meyer–Reisner (1512.02927), Campi–Colesanti–Gronchi**: necessary conditions for maximisers, plus the planar case. No overlap with Claims 1, 3, 4 for n ≥ 3. Rademacher's derivative formula (d/dt of ∫_{K_t}(|x|²−n−2), quoted as (1.3) in Kipp, arXiv 2303.18033) is the infinitesimal version of Lemma 1.
- **n = 2**: the bound for all planar bodies is due to Campi–Colesanti–Gronchi, with triangles the only local maximisers (Saroglou), as quoted by Kipp. The symmetric planar bound with parallelograms is due to Bisztriczky–Böröczky (Mathematika, "About the centroid body and the ellipsoid of inertia"); I saw this only in search summaries, not in the paper.
- The scheme (least-volume circumscribed body, then a first-order estimate) resembles the known proofs that the cube and the simplex are local minimisers of the volume product (Nazarov–Petrov–Ryabogin–Zvavitch; Kim–Reisner). This is from memory; a citation would be fair.

## Requested changes (none affects a proof)

1. "Prior work" in PROOF.md: replace "is reported to prove" by the actual statement of the preprint's Theorem 1.1, and say that Theorem 2 is superseded if that preprint is correct. Say that n = 2 is known in Theorems 1 and 2.
2. Theorem 4, last sentence ("no argument that uses only local conditions … can prove the conjecture"): this is a remark, not a theorem. Better: any condition necessary for local maximality is also satisfied by the octahedron, so such conditions alone cannot single out the cube.
3. Theorem 2, Step 1: state that the least-volume simplex exists. Section 5b: say that B is small enough for a ↦ P_a to be injective with all P_a bounded.
4. Lemma 3: say that the induction uses only the inequality without c_d, since c_0 is undefined.

## Not checked

- The proof in the OpenAI preprint.
- The remarks in STATUS.md on dead ends, its `search.py` ascents and its table of values for other polytopes (cross-polytope in R⁴, 24-cell, dodecahedron and so on).
- The literature search was web and arXiv only; absence of an earlier source for Claims 1, 3, 4 is not proof of novelty.

## Rerun

With PY = a Python that has numpy, scipy and sympy:

    PY ref_exact.py      # exact, about 30 s
    PY ref_numeric.py    # about 4 min, floating point, seed 11
    PY ref_facet.py      # about 80 s, floating point

Expected output of `ref_exact.py`:

    cap formulas = direct integration, exact, cases I/II: [60, 81]
    I  degrees, #coeffs, min Bernstein coeff, index: [4, 4, 4] 125 112/10125 (4, 4, 4)
    II (1+l)-power 8 ; degrees, #coeffs, min Bernstein coeff, index: [4, 4, 10] 275 28/30375 (4, 4, 0)
    I value 243/250 gradient [0, 0, 0] Hessian [[-15/32, 5/32, 5/32], [5/32, -15/32, 5/32], [5/32, 5/32, -15/32]]
    II value 243/250 gradient [0, 0, 0] Hessian [[-15/32, 5/32, 5/32], [5/32, -15/32, 5/32], [5/32, 5/32, -15/32]]

Expected from `ref_numeric.py`: every "max" for Theorems 1, 2 and 4 is ≤ 1e-14; the 8-facet maximum is about 0; LP minima are 1.21012 (square) and 1.21692 (triangle), equal to the gauge values.
Expected from `ref_facet.py`: minima 0.320, 0.320, 0.319, 0.288, 0.200, −0.099.
