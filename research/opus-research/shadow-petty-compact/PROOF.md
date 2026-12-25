# Affine quermassintegrals of compact sets: Gardner's Problem 9.4, partial

*AI-generated research draft. Not peer reviewed.*

## Source question and verdict

Gardner, *Geometric Tomography* (2nd ed.), Problem 9.4, as described by
[Milman–Yehudayoff, §8.1](https://arxiv.org/pdf/2005.04769) and in
[Gardner's update 3.0, p. 48](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=48): do the sharp
lower bounds for affine quermassintegrals, known for convex bodies, extend to arbitrary compact sets? (The book was not
available; the wording is taken from these two sources.) For compact `K ⊂ R^n`, `|K|>0`, put

    A_k(K) = ( ∫_{G(n,k)} |P_F K|^{-n} dF )^{-1/n}   (Haar probability; |P_F K| is the measure of the shadow itself).

The question is whether `A_k(K) ≥ A_k(B_K)`, where `B_K` is a ball with `|B_K|=|K|`.

**Verdict: PARTIAL.** The cases `2 ≤ k ≤ n−2` remain open.

| part | statement | status |
|---|---|---|
| A, B | weighted shadow inequality; case `k=n−1`, with equality | **not new**: proved by O. Abas, [arXiv:2612.37526](https://arxiv.org/abs/2612.37526), Theorems 5 and 6 (December 2026). The transport proof here is different and shorter |
| C | equality characterised in the line case `k=1`, every `n ≥ 2` | the inequality is Milman–Yehudayoff's, who leave its equality case "for another occasion" (Remark 8.2); no solution found for `n ≥ 3`; `n=2` is in Abas |
| D | one convex body dominates all hyperplane shadows of `K` | not found in the literature |
| E | for every `k`, the inequality with the exponent `−(k+1)` in place of `−n` | consequence of B and Jensen; not found stated for compact sets |

Notation: `κ_j` is the volume of the unit ball of `R^j`; `ψ_K(u)=|P_{u^⊥}K|_{n−1}`, `u ∈ S^{n−1}`. For compact `K`, `ψ_K` is
upper semicontinuous, and `ψ_K ≥ |K|/diam K`. For a finite Borel measure `μ` on `S^{n−1}` not carried by a great
subsphere, `Z_μ` is the convex body with support function `h(x)=∫|x·u|dμ(u)`.

## Theorem A (weighted shadows)

For compact `K ⊂ R^n`, `n ≥ 2`, `|K|>0`:

    2 ∫ ψ_K dμ ≥ n |K|^{(n−1)/n} |Z_μ|^{1/n}.                                   (1)

If `μ` has a density that is positive a.e. on the sphere, equality forces `K ⊃ C` and `|K∖C|=0` for a translate `C` of a
dilate of `Z_μ`, with `ψ_K=ψ_C` a.e.

**Proof.** *Target.* Let `σ(t)=t/√(1+t²)`, `H(ξ)=∫√(1+(ξ·u)²)dμ(u)`. Then `∇H(ξ)=∫σ(ξ·u)u dμ` and
`D²H(ξ)=∫σ'(ξ·u) u⊗u dμ` is positive definite. `∇H` is a bijection of `R^n` onto `int Z_μ`: it is injective by strict
convexity; `∇H(ξ)·v < h(v)` for `v≠0`; and for `x ∈ int Z_μ` the function `H(ξ)−x·ξ ≥ h(ξ)−x·ξ` tends to infinity, so it
has a critical point. Hence `∫det D²H = |Z_μ|`.

*Transport.* By Brenier–McCann there is a convex lower semicontinuous `ψ:R^n→(−∞,∞]` with `∇ψ` pushing `1_K/|K|` to
`det D²H/|Z_μ|`. For a.e. `x∈K`, `ψ` is twice differentiable at `x` in Aleksandrov's sense and (McCann)

    det D²H(∇ψ(x)) det D²ψ(x) = |Z_μ|/|K|.

Put `p_u(x)=σ'(u·∇ψ(x)) u·D²ψ(x)u ≥ 0`. By the arithmetic–geometric mean inequality for `P^{1/2}QP^{1/2}`,
`P=D²H(∇ψ(x))`, `Q=D²ψ(x)`,

    ∫ p_u(x)dμ(u) = tr(PQ) ≥ n (|Z_μ|/|K|)^{1/n}      for a.e. x∈K.                (2)

*Lines.* Fix `u` and a line `ℓ` parallel to `u` that meets `K`, such that a.e. point of `ℓ∩K` is a point as above (true for
a.e. `ℓ`, by Fubini). On `ℓ`, `ψ` is a one-variable convex function `w`, finite on an interval `I`. Almost every point of
`ℓ∩K` lies in `int I`. At an Aleksandrov point `w` has a second-order Taylor expansion, so the monotone function `w'` is
differentiable there with derivative `u·D²ψ u`. So `p_u=(σ∘w')'` a.e. on `ℓ∩K`. The function `σ∘w'` is nondecreasing with
values in `(−1,1)`, and the integral of the a.e. derivative of a monotone function is at most its increase. Therefore
`∫_{ℓ∩K}p_u ≤ 2`, however many components `ℓ∩K` has, and `∫_K p_u ≤ 2ψ_K(u)`. Integrating (2) over `K` and this over
`μ` gives (1).

*Equality.* Assume equality and `μ=f du`, `f>0` a.e. Let `Ω=int dom ψ`, an open convex set containing a.e. point of `K`.

1. For a.e. `u` and a.e. line `ℓ ∥ u` meeting `K`, `∫_{ℓ∩K}p_u=2`. The total variation of `σ∘w'` is thus exhausted by the
   absolutely continuous part inside `K`. Hence on `int I` the measure `w''` has no singular part, and its density vanishes a.e.
   off `K`.
2. On `Ω` write `D²ψ=M ν`, with `ν=tr D²ψ` a Radon measure, `M ≥ 0` and `tr M=1`. Let `Σ` be a Lebesgue-null set carrying the
   singular part of `ν` and put `A=(Ω∖K)∪(Σ∩K∩Ω)`. Let `G_u` be the union of the lines parallel to `u` that meet `K`. The
   measure `D²_{uu}ψ` disintegrates into the measures `w''` on lines, so by step 1 `D²_{uu}ψ(A∩G_u)=0` for a.e. `u`. By
   Fubini, for `ν`-a.e. `x∈A` we have `u·M(x)u=0` for a.e. `u` in `Θ_x={u: x+Ru meets K}`. `Θ_x` has positive measure because
   `|K|>0`. A quadratic form that vanishes on a subset of the sphere of positive measure is zero, contradicting `tr M=1`.
   So `ν(A)=0`: `D²ψ` is absolutely continuous on `Ω`, with density zero a.e. off `K`.
3. `T=∇H∘∇ψ` is therefore in `W^{1,1}_loc(Ω)`. Equality in (2) gives `PQ=cI`, `c=(|Z_μ|/|K|)^{1/n}`, a.e. on `K`, so
   `DT=c 1_K I` on `Ω`. For `i≠j`, `∂_iT_j=0`, hence `c∂_i1_K=∂_i∂_jT_j=∂_j∂_iT_j=0`. As `n ≥ 2`, `1_K` is a.e. constant on
   the connected set `Ω`; so `K=Ω` up to a null set and `T(x)=cx+b`.
4. `∇ψ` pushes `1_K/|K|` to a positive density on `R^n`, so `cΩ+b` has full measure in `int Z_μ`; both are open and convex, so
   they coincide. `K` is closed and `|Ω∖K|=0`, so `K ⊃ C`, the closure of `Ω`. Equality in (1) holds for `C` as well
   (Minkowski), and `ψ_K ≥ ψ_C`, so `ψ_K=ψ_C` a.e. ∎

## Theorem B (case k=n−1; Abas's theorem, second proof)

`∫_{S^{n−1}}ψ_K^{−n}du ≤ n (κ_n/κ_{n−1})^n |K|^{−(n−1)}`, the value for a ball. Equality holds iff there is an
ellipsoid `C ⊂ K` with `|K∖C|=0` and `ψ_K=ψ_C` a.e.

**Proof.** Take `dμ=ψ_K^{−n−1}du` and `A={ru: 0≤r≤1/ψ_K(u)}`, so `∫ψ_K dμ=n|A|` and
`h_{Z_μ}(x)=(n+1)∫_A|x·y|dy`, i.e. `Z_μ=(n+1)|A|ΓA`. The Busemann–Petty centroid inequality
`|ΓA|^{1/n} ≥ (2κ_{n−1}/((n+1)κ_n))|A|^{1/n}` holds for star bodies, and passes to the bounded Borel radial function
`1/ψ_K` by approximation in `L^{n+1}`. Insert in (1): `|A||K|^{n−1} ≤ (κ_n/κ_{n−1})^n`, as claimed. Equality implies equality
in (1), hence `K ⊃ C` convex with `|C|=|K|` and `ψ_C=ψ_K` a.e.; then `C` is an ellipsoid by the equality case of Petty's
inequality. The converse is immediate. ∎

## Theorem C (equality for lines)

Let `K ⊂ R^n`, `n ≥ 2`, be compact with `|K|>0`. Then `A_1(K)=A_1(B_K)` if and only if there is an ellipsoid `C ⊂ K` with
`|K∖C|=0` and `|P_θK|=|P_θC|` for a.e. `θ`.

**Proof.** "If" is clear, since `A_1(C)=A_1(B_C)` for ellipsoids. For "only if", Milman–Yehudayoff put
`K̃=∩_θ{x: |x·θ| ≤ |P_θK|/2}` and prove `|K̃| ≥ |K|`, `|P_θK̃| ≤ |P_θK|` for every `θ`, and
`A_1(K) ≥ A_1(K̃) ≥ A_1(B_{K̃}) ≥ A_1(B_K)`. Equality gives `|P_θK̃|=|P_θK|` for a.e. `θ`, `|K̃|=|K|`, and `K̃` is an ellipsoid by
the convex equality case. Apply a volume-preserving linear map taking `K̃` to a ball `rB^n`. Line shadows of `K` and `K̃` change
by the same factors, so now `|K|=κ_n r^n` and `|P_θK|=2r` for a.e. `θ`. By Fubini, for a.e. `u` we have `|P_θK|=2r` for a.e.
`θ ∈ S^{n−1}∩u^⊥`. The set `P_{u^⊥}K` has those same line shadows, so the inequality for lines in dimension `n−1` (trivial if
`n=2`) gives `ψ_K(u) ≤ κ_{n−1}r^{n−1}` for a.e. `u`. With `μ` uniform, this is the value of a ball of the same volume, so
equality holds in (1). By Theorem A, `K` contains a ball `C` of radius `r` with `|K∖C|=0`; also `|P_θC|=2r=|P_θK|` a.e. Undo the
linear map. ∎

## Theorem D (domination)

For compact `K`, `|K|>0`, there is an origin-symmetric convex body `L` with `|L|=|K|` and `|P_{u^⊥}L| ≤ |P_{u^⊥}K|` for **every** `u`.

**Proof.** Let `a=(n−1)/n` and let `g_j` be even continuous functions decreasing pointwise to `ψ_K`. Among origin-symmetric
convex bodies with `ψ_L ≤ g_j` let `L_j` have maximal volume. It exists: the constraint bounds the surface area, and a symmetric
body of volume `≥ε` and surface area `≤M` has inradius `≥ε/M` and hence bounded diameter. In terms of even surface area measures
`S` the constraint `½∫|u·v|dS(v) ≤ g_j(u)` is linear, `|L|^a` is concave (Kneser–Süss), and small balls satisfy the constraint
strictly. So there is a Lagrange multiplier: a finite even measure `μ ≥ 0` with

    |L_j|^a ≥ |L|^a − ∫(ψ_L−g_j)dμ = |L|^a − ½∫h_{Z_μ}dS_L + ∫g_j dμ      for all L.

`μ` is not carried by a great subsphere `v^⊥`: let `L` be a symmetric cylinder with axis `v`, cross-section a ball of radius
`t` and length `t^{−(n−2)}`. For `u⊥v` its shadow is of order `t^{n−2}t^{−(n−2)}=1`, while `|L|` is of order `t`, so letting
`t→∞` would contradict the displayed inequality (`μ=0` is excluded in the same way). Now let `L` be the dilate of `Z_μ` with `|L|=|K|`. Then `½∫h_{Z_μ}dS_L=(n/2)|K|^a|Z_μ|^{1/n} ≤ ∫ψ_K dμ ≤ ∫g_j dμ` by (1), so
`|L_j| ≥ |K|`. By compactness a subsequence of `L_j` converges to a symmetric body `L_∞` with `|L_∞| ≥ |K|` and
`ψ_{L_∞} ≤ lim g_j=ψ_K`. Shrink it. ∎

## Theorem E (weaker exponent, all k)

For compact `K`, `|K|>0` and `1 ≤ k ≤ n−1`: `∫_{G(n,k)}|P_FK|^{−(k+1)}dF ≤ ∫_{G(n,k)}|P_FB_K|^{−(k+1)}dF`.

**Proof.** Downward induction on `k`; `k=n−1` is Theorem B. For `k<n−1` choose `G∈G(n,k+1)`, then `F⊂G`. Theorem B in `G`, applied to
`P_GK`, bounds the inner integral by `c|P_GK|^{−k}`. By Jensen `∫|P_GK|^{−k}dG ≤ (∫|P_GK|^{−(k+2)}dG)^{k/(k+2)}`, and the
induction hypothesis applies. All steps are equalities for balls. ∎

## What is not claimed

The inequality with exponent `−n` for `2 ≤ k ≤ n−2` is open here. Priority for A and B is Abas's. For mean shadows (uniform `μ`)
the inequality is due to Karasev, Petrunin and Plakhov (cited by Abas). Novelty of C, D, E rests on a short web search.

Steps to check first: the disintegration in step 2 of the equality case; the use of McCann's Monge–Ampère equation for a target
density on all of `R^n`; the multiplier argument in Theorem D.

`check_shadows.py` is a floating-point sanity check only (minimum ratio 1.2055 in (1) over 400 random unions of balls).

## Remarks added after the review

An independent AI referee rederived every step and found **no mathematical error**
([report](../shadow-petty-review/REPORT.md)). The PARTIAL label is right (2 ≤ k ≤ n−2 stays open). The repairs are
attributions, and they shrink the novelty claims. Not human peer review. The edits below have not been carried
out in the text above.

1. **A, inequality:** known in full generality: Abas, Proposition 11.1, covers all finite even measures not
   carried by a great subsphere (the text cites only his Theorem 5). **A, equality for densities positive a.e.:**
   Abas has it for positive continuous densities, so this is a modest extension. **B:** known (Abas, Theorem 6).
2. **C (equality for lines):** not found stated for n ≥ 3, but a three-line corollary of earlier preprints:
   Milman–Yehudayoff's Remark 8.2 with Karasev–Petrunin–Plakhov, arXiv:2606.10608, Corollary 1.2 and the equality
   case of Theorem 1.1. State this and credit their equality case.
3. **D (domination):** not found for n ≥ 3; for n = 2 it is Milman–Yehudayoff's body K̃; it is equivalent by
   duality to inequality (1). This is the most original part; it could be in older convexity literature under
   another name (the weakest part of the search).
4. **E (weaker exponent):** essentially known: Milman–Yehudayoff, Remark 7.7, formula (7.7), has the same exponent
   and proof for convex bodies; the compact case swaps in Abas's Theorem 6. Drop the novelty suggestion.
5. **Gardner's Problem 9.4.** The book's text was not available; his update 3.0 (p. 48 and its summary list)
   counts i = 1 as solved by the inequality alone. On that evidence, equality for k = 1 is only
   Milman–Yehudayoff's Remark 8.2 question, not an open part of Problem 9.4.
6. **The three steps the author doubted hold:** the disintegration and Fubini argument in the equality case (it
   uses only lines that meet K, as it must); McCann's equation needs no support condition on the target density
   (recalled, not reopened); in D a strict Slater point exists and the cylinder test and limit are correct.
7. **Numerics by the referee** (floating point): C on a ball plus a point, a ball plus a segment, a ball with a
   cavity, two balls; D for two unit balls in ℝ³ (the ellipsoid with semi-axes 1, 1, 2 fits under all shadows,
   with contact); inequality (1) with ratio exactly 1 for eight cubes with atoms on the axes; E for two balls in
   ℝ⁴ with k = 2 (exponent −3, and also the open exponent −4).
8. **Not checked:** the full proofs in Abas and in Karasev–Petrunin–Plakhov (both unrefereed preprints).
