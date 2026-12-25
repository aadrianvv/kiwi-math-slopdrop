# Territory: symmetric slicing, Hutchcroft–Münch, Tanner (n ≥ 4) — survey and leads

AI-generated research draft, not peer reviewed. Survey notes; the only theorem claimed is in [../slicing-axial/PROOF.md](../slicing-axial/PROOF.md).
Riesz bases and Sylvester–Blaschke were moved to other agents. I had no live idea on either.

| Candidate | New mechanism seen? |
|---|---|
| Sharp symmetric slicing | **Yes.** Slice along one axis and prove the one-variable inequality exactly. This finishes the plan left open in ../slicing/STATUS.md ("Lemma (L)"). Result: all 1-symmetric bodies in every dimension, all K = −K in R³ with a rotation of order ≥ 4. Written up in ../slicing-axial. |
| Hutchcroft–Münch | No idea. The missing step (a local antisymmetric divergence-free edge function in limit graphs) is as recorded in ../hutchmunch2/STATUS.md. The transitive case is known, but without a claim of a sharp constant. |
| Tanner, n ≥ 4 | No idea. The low end needs a coupling between cells, the high end a quantitative n = 3 theorem; see ../tanner-high/STATUS.md. |

## Next lead: unconditional bodies in R³ (not proved)

Claim to prove: K ⊂ R³ invariant under the three coordinate reflections has L_K ≤ 1/√12.
* **Numerics** (`python search_unconditional.py 3 4 1 12`, floating point, 12 ascents over unconditional polytopes with up to 4 random facet orbits and 3 coordinate facets): every run ended at the cube, at (diamond × segment), which is a linear image of the cube, or at the octahedron. All of these are Hanner polytopes.
* **Why slicing alone fails.** With N_j(t) = ∫_{K_t}x_j², the planar theorem gives N_1(t)N_2(t) ≤ |K_t|⁴/9, but ∫N_1∫N_2 ≥ (∫√(N_1N_2))². The relaxed problem that keeps only this and the concavity of N_j(t)^{1/4}, |K_t|^{1/2} is false:
 N_1 constant, N_2 ∝ (1−t)⁴, |K_t| ∝ 1−t violates it by a factor 1.6. Nestedness of the sections must be used.
* **A second-variation fact.** Let K_+ = {0 ≤ z ≤ g(x,y)}. For β with g±sβ concave and nonincreasing for small s, F = Σ log N_i − 5 log|K_+| has at g the second derivative 2∫gβ²/N_z + 5(∫β/V)² − (three squares of linear functionals of β), up to an extra term where g = 0. So for a local maximiser among unconditional bodies the
 space of such β should have dimension ≤ 3. It contains 1, g, and also x and y if no part of the boundary has a normal with zero x- (y-) component. Heuristically this excludes everything but g affine (the octahedron) when all facets have strictly positive normals. Bodies with facets orthogonal to the axes, where x and y are not admissible,
 are not treated; there the first-order conditions E_F q = E_F xq = 0 (q = |x|²−5, Cov K = I) and the solid-angle test of ../../major-open-problems-2026-12-16/slicing/slicing-3d-ribbon.md are the natural tools.
* **The group T_h** (unconditional and invariant under x→y→z→x) would complete "all K = −K ⊂ R³ with an irreducible symmetry group". There all N_i are equal, so the claim is ∫_{K_+}|x|² ≤ |K_+|^{5/3}. A relaxation that uses only the section areas V(t), the planar body K ∩ {z = 0} = {y ≤ c(x)}, and
 the bound N_y+N_z ≤ (c(t)²+c^{-1}(t)²)(V(t)/2 − c(t)c^{-1}(t)/6) on the section x = t has numerical supremum about 1.05 instead of 1, so it is not enough. Something coupling neighbouring sections is missing.

## Remarks on sources
* The sharp simplex theorem for the isotropic constant (preprint of 5 October 2026 in github.com/openai/math) was partly read. Its first-chaos argument has no evident even analogue: the cube corresponds to a pure second-chaos field, for which the supporting matrix of the determinant is a sum over pairs of indices. Kipp–Milman also report that they could not reach the even constant this way. It was not used.
