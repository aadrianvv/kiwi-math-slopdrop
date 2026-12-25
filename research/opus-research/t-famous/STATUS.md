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

## Final state of the leads (25 December 2026, work stopped here)

**1. Entropic slicing bound for 1-symmetric log-concave densities. Complete argument found on paper, NOT written up as a proof file, not refereed, script not run, no literature search.**

Candidate statement: if f is a log-concave density on R^q, invariant under coordinate permutations and sign changes, with covariance σ²I, then h(f) ≥ (q/2)log(12σ²) (the uniform density on a cube gives equality). Steps, for whoever writes it up:

* *Reduction.* ψ(r) = |{f ≥ e^{−r}max f}|^{1/q} is concave and nondecreasing. By Corollary 1 of `slicing-axial` on the level sets, it is enough that
 (1) log V + T/V − 1 ≥ (q/2)log(Y/V), with V, T, Y the integrals over (0,∞) of e^{−r}ψ^q, re^{−r}ψ^q, e^{−r}ψ^{q+2}.
* *Extremals.* Truncate ψ, reverse r, and use the argument of `slicing-axial` Section 1a (finite measure: an atom at 0 plus e^t dt; constraints V, T; maximise Y). This leaves φ(τ) = 1−κτ on [0,ℓ], κℓ ≤ 1, for the measure δ_0 + e^τdτ. This adaptation is the step to check most carefully.
* *Path in ℓ.* Put u = 1−κℓ, h(z) = e^{(1−z)/κ}z^q/κ, and with integrals over [u,1]: V = 1+∫h, G = ∫h/z, Y = 1+∫z²h. The derivative of twice (1) in ℓ has the sign of Ê = 2−V+2uG−u²V²/Y, which is 0 at u = 1. As u decreases, Ê' = N = hx²+2uV²/Y−2G, with x = 1−u²V/Y. With H = uh/V and g = u/κ−q:
 u²N'/V = Hx²(g−2) − 2(1−x)(1−Hx)², so N decreases once g ≤ 2. While g ≥ 2, N > 0: if H ≤ 1 use h ≥ 2G; if H > 1 use W = 2uh(V−uG)−V² > 0, since W' = 2h(g−2)(V−uG) ≥ 0. So (1) first increases, then possibly decreases, along the path, and only u = 0 is left.
* *End family* ψ = min(r,L). With S = ∫_0^L e^{−r}r^q dr and y = L−qS/V, the derivative in L has the sign of
 Q = (q+2+2y)(L(L+1)−(q+1+L)y)−qL², and L·y' = L−(q−L)y−y². On the positive root of Q in y, L·dQ/dL is positive near L = 0 and negative near ∞. The product of its values at the two roots is a positive factor times
 4L⁴−4(q−2)L³−3q(q+4)L²+2(q−4)(q+1)²L+(q−2)(q+1)²(q+2), which has at most two positive zeros (Descartes), so there is exactly one sign change. Only L = ∞ is left.
* *Cone.* C(q) = logΓ(q+1)+q−(q/2)log((q+1)(q+2)) has C(0) = 0 and C' ≥ (6X²−4X−1)/(12X²(X+1)) > 0, X = q+1.

The resultant and the expansions at 0 and ∞ were computed with sympy; the derivative identities were done by hand. In floating point, (1) held on 12,000 random profiles, and the sign pattern of N was +,− in 1,500 of 1,500 cases.

**2. Two-block inequality I_{p,q}** (would give the sharp slicing bound for all bodies with B_p×B_q symmetry): [(p+2)∫r^{p+1}ψ^q]^p·[p∫r^{p−1}ψ^{q+2}]^q ≤ [p∫r^{p−1}ψ^q]^{p+q+2}, ψ concave nonincreasing. **Open.** Lead 1 is its limit p → ∞; p = 1 is proved in `slicing-axial`. No counterexample in floating point.
Failed: monotonicity in p (false numerically); excluding interior critical points from the algebraic relations and the Hessian alone (many algebraically admissible points survive); concavity of log-moments with the multinomial normalisation (false).
*Most promising next step:* repeat the N-argument of lead 1 with weight r^{p−1}. With w = r^{p−1}ψ^q, unnormalised integrals V, X, Y of w, r²w, ψ²w, μ = h²V/X, ν = ψ²V/Y and slope −1, the quantity is N = w[2+p(μ−1)²+q(1−ν)²]+2V²(qψ/Y−ph/X). Its sign pattern has not been tested.

**3. Unconditional bodies in R³:** open; the experiments above support the cube, and no mechanism was found. **Hutchcroft–Münch** and **Tanner in dimension ≥ 4:** no idea; the 38 doubling notes were not read.
