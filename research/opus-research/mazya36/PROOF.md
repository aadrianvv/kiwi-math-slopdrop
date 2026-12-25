# Maz'ya's Problem 36 (§5.15): the normal derivative of a harmonic function at a boundary point

*AI-generated research draft. Not peer reviewed.*

**Source.** V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*
(2018), [§5.15, p. 20](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=20):

> Let a δ-neighborhood of the origin O ∈ ∂Ω be given by the inequality x_n > ϕ(x′), where ϕ is a Lipschitz function of the variable x′ ∈ R^{n−1}, ϕ(0) = 0. We assume that the function
> ω(r) = sup_{|x′|<r}|∇ϕ(x′)| satisfies ∫_0^δ ω²(r)/r dr < ∞. (5.14) Consider also the condition ∫_{|ξ|<δ} ϕ(ξ) dξ/|ξ|^n < ∞, (5.15) where the integral is improper. The following property
> […]: if a harmonic function takes its minimum value at O, then its inner normal derivative at O is strictly positive.
> **Problem.** Prove that under the a priori requirement (5.14), the condition (5.15) is necessary and sufficient for the validity of the just formulated property of harmonic functions.

He adds: "One possible approach is to use the asymptotic formula for harmonic functions near the Lipschitz boundary established in [30]"
(V. Kozlov, V. Maz'ya, Ann. Mat. Pura Appl. 184 (2005), 185–213).

**Verdict: SOLVED, with the meaning of (5.15) made precise.** Put I(r) = ∫_{r<|ξ|<δ} ϕ(ξ)|ξ|^{−n}dξ. The property holds if and only if
**limsup_{r→0} I(r) < ∞**, that is, (5.15) with "< ∞" read as "bounded above". If (5.15) is read as "the improper integral converges", it is sufficient but not necessary: when I(r) → −∞ the normal derivative is +∞. Convergence is
exactly the condition for a finite positive derivative (Theorem, part 3).

**What is new and what is not.** The key asymptotic formula (1.1) is due to Kozlov and Maz'ya; the survey arXiv:1010.0480, §4.1, displays it for polyharmonic functions under ∫κ²dρ/ρ < ∞. Given that formula,
the answer is a short corollary (§1), as Maz'ya's remark suggests. We found no place where the corollary is drawn. We also give an independent, self-contained proof of (1.1) for the Laplacian (§§2–5),
so nothing depends on the unread 2005 paper.

## 1. Statement and reduction

n ≥ 2, |S^{n−1}| is the area of the unit sphere. (5.14) and monotonicity give ω(r) → 0, so e_n is the inner normal at O. "The inner normal derivative of u at O is strictly positive" means
D(u) := liminf_{t→0+}(u(te_n) − u(O))/t > 0 (the derivative itself need not exist, since u is arbitrary on ∂Ω∖{O}).

**Theorem.** Assume (5.14).
1. If limsup_{r→0} I(r) < ∞, then D(u) > 0 for every non-constant harmonic u in Ω, continuous on Ω ∪ {O}, with u ≥ u(O).
2. If limsup_{r→0} I(r) = ∞, there is a non-constant harmonic u ≥ 0 in Ω, continuous near O up to ∂Ω, with u(O) = 0 and D(u) = 0.
3. For positive harmonic v in Ω∩B_δ vanishing on ∂Ω∩B_δ, the derivative lim v(te_n)/t exists as a finite positive number iff I(r) has a finite limit; it is +∞ iff I(r) → −∞, and 0 iff I(r) → +∞.

**Proposition (Kozlov–Maz'ya formula, m = 1).** Assume (5.14). For v as in part 3 there is C_v > 0 with

(1.1) v(te_n)/t = (C_v + o(1)) exp( −(2/|S^{n−1}|) I(t) ), t → 0+.

*Proof of the Theorem.* Part 3 is (1.1). *Part 1.* By the strong maximum principle u > u(O) in Ω. Let ρ < δ be small, g ≥ 0 a non-zero continuous function on ∂(Ω∩B_ρ) supported in a compact subset of ∂B_ρ∩Ω, v the harmonic function in Ω∩B_ρ with data g. Then
u − u(O) ≥ cv on supp g for some c > 0, and hence in Ω∩B_ρ by the maximum principle (cv has boundary values 0 off supp g and u − u(O) ≥ 0). So D(u) ≥ c·liminf v(te_n)/t > 0 by (1.1). *Part 2.* Let u be the bounded harmonic function in Ω with
continuous boundary data ≥ 0, non-zero, vanishing in B_δ (for Ω regular; in general take the Perron solution, which is continuous at the Lipschitz part near O). By (1.1), liminf u(te_n)/t = 0. ∎

*Example.* ϕ(ξ) = −|ξ|/log(1/|ξ|) near 0 satisfies (5.14), I(r) → −∞, and the property holds with derivative +∞. So plain convergence of (5.15) is not necessary.

**Check of the constant.** For ϕ = ε|x_1|, n = 2, the angle is π − 2ε + O(ε³) and v ~ r^λ, λ = π/(π−2ε) = 1 + 2ε/π + O(ε²). In (1.1), I(t) = 2ε log(δ/t), 2/|S¹| = 1/π, so v/t ~ t^{2ε/π}, as it should be.

The rest proves the Proposition. C denotes constants depending on n only (C(Λ) also on Λ); r is always small enough that ω is small.

## 2. The slope function

Extend v by 0 below the graph. Then v is continuous and subharmonic near O; let μ = Δv, a measure on ∂Ω. By Carleson's estimate and Harnack, for each fixed K:
v ≤ C_K v(re_n) on B_{Kr}, and v ≥ c_K v(re_n) where r/K ≤ |x| ≤ Kr, x_n ≥ |x|/4. Let

m(r) = ∫_{S^{n−1}} v(rθ)θ_n dθ, κ = ∫_{θ_n>0}θ_n²dθ = |S^{n−1}|/(2n), s(r) = m(r)/(κr).

Where v ≠ 0 and θ_n < 0 we have |θ_n| ≤ ω(r), so m(r) ≥ c v(re_n), and

(2.1) v ≤ C_K r s(r) on B_{Kr}.

Testing with a cutoff and Caccioppoli, μ(B_r) ≤ C r^{n−1}s(r). Let F(r) = ∫_{B_r}x_n dμ. As |x_n| = |ϕ| ≤ rω(r) on ∂Ω∩B_r,

(2.2) |F(r)| ≤ ∫_{B_r}|x_n|dμ ≤ C r^nω(r)s(r).

**Slope equation:** κ r^{n+1}s′(r) = F(r) for a.e. r (s is locally Lipschitz). For radial ψ, constant near 0, supported in |x| < δ, Δ(x_nψ) = x_n(ψ″+(n+1)ψ′/r). So ∫x_nψ dμ = ∫vΔ(x_nψ)
= κ∫ s (r^{n+1}ψ′)′dr, while ∫x_nψ dμ = −∫Fψ′dr; and ψ′ is an arbitrary test function on (0,δ). By (2.2)

(2.3) |s′(r)| ≤ Cω(r)s(r)/r.

## 3. Closeness to a linear function

Let E(r) = sup{|v(x) − s(r)x_n|/(r s(r)) : x ∈ Ω, r/2 ≤ |x| ≤ 2r}; it is bounded by (2.1).

**Lemma 1.** There are Λ = Λ(n) and C such that E(r) ≤ (1/8)(E(Λr) + E(r/Λ)) + Cω(4Λr) for small r.

*Proof.* Scale to r = 1, s(1) = 1; write ω̄ = ω(4Λr). In what follows y ∈ Ω, |y| ≤ 3Λ, |ϕ| ≤ 3Λω̄.

(a) *v ≤ C(Λ)ω̄ at points with y_n ≤ C(Λ)ω̄.* Let p ∈ ∂Ω. Near p, Ω lies in the cone 𝒦 = p + {y_n > −ω̄|y′|}. The positive homogeneous harmonic function in 𝒦 vanishing on ∂𝒦 has degree λ ≥ 1 − Cω̄ (the first Dirichlet eigenvalue of a spherical cap is a smooth function of its angle). Let V be harmonic in
𝒦∩B(p,2), equal to sup v on the spherical part and 0 on ∂𝒦. Then v ≤ V, and V ≤ C(Λ)|y−p|^λ in B(p,1) by the boundary Harnack principle in uniformly Lipschitz domains. With p directly below y, v(y) ≤ C(Λ)d^{1−Cω̄}, d = y_n − ϕ(y′). If d ≤ C(Λ)ω̄ this is ≤ C(Λ)ω̄, because ω̄^{−Cω̄} is bounded.
By interior estimates also |∇v(y)| ≤ C(Λ)d^{−Cω̄}.

(b) Let z = v − y_n, ω_1 = 6Λω̄, e = ω_1e_n, H = {y_n > ω_1, Λ^{−1} < |y−e| < Λ} ⊂ Ω. By (a), |z| ≤ C(Λ)ω̄ on the flat part of ∂H. By (2.3), |s(ρ)−1| ≤ C(Λ)ω̄ for ρ ∈ [Λ^{−1}/2, 2Λ], so on the outer spherical part |z| ≤ 2ΛE(Λ) + C(Λ)ω̄ and on the inner one |z| ≤ 2Λ^{−1}E(Λ^{−1}) + C(Λ)ω̄
(E at the scaled radii). Write z = b + z_0 in H, b harmonic with the flat data of z and zero on the spherical parts; |b| ≤ C(Λ)ω̄. z_0 is harmonic and vanishes on the flat part, so it expands in the harmonics of degree j ≥ 1 on the half sphere around e that vanish on the equator.

(c) *First mode.* For ρ = Λ^{±1}, ∫_{θ_n>0}v(e+ρθ)θ_ndθ = ∫v(ρθ)θ_ndθ + O(C(Λ)ω̄): where ρθ_n ≥ 2ω_1 the difference of the integrands is at most C(Λ)ω̄θ_n^{−Cω̄} by (a), which is integrable, and the remaining set has measure C(Λ)ω̄. Since ∫v(ρθ)θ_ndθ = κρs(ρ) = κρ + O(C(Λ)ω̄), the first coefficient of z_0 at both ends is
O(C(Λ)ω̄). It has the form αρ+βρ^{1−n}, so it is O(C(Λ)ω̄) in between.

(d) *Modes j ≥ 2* behave like ρ^j and ρ^{−(j+n−2)}. By orthogonality and local estimates up to the flat boundary, for 1/3 ≤ |y−e| ≤ 3 their sum is at most C(Λ^{−2}sup_{outer}|z_0| + Λ^{−n}sup_{inner}|z_0|) ≤ CΛ^{−1}(E(Λ)+E(Λ^{−1})) + C(Λ)ω̄.

(e) Points y ∈ Ω with 1/2 ≤ |y| ≤ 2 and y_n ≤ ω_1 have |z| ≤ C(Λ)ω̄ by (a). So E(1) ≤ C_1Λ^{−1}(E(Λ)+E(Λ^{−1})) + C(Λ)ω̄. Take Λ = 8C_1 (or larger). ∎

**Corollary 2.** E(r) → 0 and Σ_jE(2^{−j})² < ∞.
*Proof.* Let e_k = E(Λ^{−k}r_*), f_k = Cω(4Λ^{1−k}r_*), r_* fixed, M ≥ sup e_k. The sequence h_k = 2Σ_j2^{−|k−j|}f_j + 2M2^{−k} satisfies h_k ≥ (h_{k−1}+h_{k+1})/8 + f_k (for g_k = 2^{−|k|}, g_k − (g_{k−1}+g_{k+1})/8 is 7/8 at k = 0 and 11/16 otherwise), and h_0 ≥ e_0. So sup(e−h)_+ ≤ (1/4)sup(e−h)_+, that is e ≤ h.
As ω is monotone, (5.14) gives Σ_kω(4Λ^{1−k}r_*)² < ∞ uniformly for r_* in a compact interval; so h ∈ ℓ², which gives the claim for finitely many r_* that cover all dyadic radii up to a factor 2. Enlarging the range of |x| in E by a fixed factor changes E(r) by at most the sum of a few neighbouring values and Cω, by (2.3). ∎

## 4. Replacing μ by s dx′

Let t_j = 2^{−j}, N_j = {t_j/2 < |x| < 2t_j}, s_j = s(t_j), ω_j = ω(4t_j), and let E_j be E at scale t_j with a slightly enlarged range.

**Lemma 3.** Let Ψ(x) = ϕ(x′)a(|x|), a Lipschitz, supported in the range of N_j, |a| ≤ A, |a′| ≤ A/t_j. Then
|∫Ψ dμ − s_j∫_{R^{n−1}}Ψ(x′,ϕ(x′))dx′| ≤ C A s_jt_j^n ω_j(E_j+ω_j).
*Proof.* ∫Ψdμ = −∫_Ω∇v·∇Ψ = −∫_Ω∇w·∇Ψ − s_j∫_Ω∂_nΨ with w = v − s_jx_n, and −∫_Ω∂_nΨ = ∫Ψ(x′,ϕ(x′))dx′. Here |∇Ψ| ≤ CAω_j. The function w + s_jϕ(x′) vanishes on ∂Ω; testing Δw = 0 with η²(w+s_jϕ) gives
‖η∇w‖_2 ≤ C t_j^{n/2}s_j(E_j+ω_j), so ∫_{N_j∩Ω}|∇w| ≤ C t_j^ns_j(E_j+ω_j). ∎

## 5. Proof of (1.1)

Fix a small R, let 0 < ρ < R and W_ρ(t) = ∫_{max(t,ρ)}^R dr/(r^{n+1}s(r)) for t ≤ R, W_ρ(t) = 0 for t ≥ R. By the slope equation and Fubini

log s(R) − log s(ρ) = κ^{−1}∫_ρ^R F(r)dr/(r^{n+1}s(r)) = κ^{−1}∫W_ρ(|x|)x_n dμ.

By (2.3), for small R, s(t)/s(r) ≤ (r/t)^{1/2} if t < r, so 0 ≤ W_ρ(t) ≤ C t^{−n}/s(t) and |W_ρ′(t)| ≤ t^{−n−1}/s(t). By (2.2) the part of the integral over |x| < ρ is O(ω(ρ)).
Take a dyadic partition of unity η_j(|x|) subordinate to N_j. On ∂Ω, x_n = ϕ(x′), so Lemma 3 applies to a = W_ρη_j, A = C t_j^{−n}/s_j. The error is Cω_j(E_j+ω_j), which is summable by (5.14) and Corollary 2. For t > ρ, W_ρ does not depend on ρ; so, as ρ → 0,

(5.1) log s(R) − log s(ρ) = κ^{−1}Σ_js_j∫(ϕW_ρη_j)(x′,ϕ(x′))dx′ + const + o(1),

where the sum may be restricted to |x′| > ρ with error O(ω(ρ)). (The terms with t_j comparable to ρ tend to 0; the others form an absolutely convergent series independent of ρ.) Replacing s_j by s(|x′|) and |x| by |x′| changes the j-th term by O(ω_j²), by (2.3), again summable. Finally, for t < R,

s(t)W_0(t) = ∫_t^R r^{−n−1}(s(t)/s(r))dr = t^{−n}/n − R^{−n}/n + O(t^{−n}ω̃(t)), ω̃(t) = ∫_t^R(t/τ)^{n−1/2}ω(τ)dτ/τ,

because |s(t)/s(r) − 1| ≤ C(r/t)^{1/2}∫_t^rω(τ)dτ/τ. As |ϕ(x′)| ≤ |x′|ω(|x′|), the last error contributes at most C∫_0^Rω(t)ω̃(t)dt/t ≤ C∫_0^Rω²dt/t < ∞ (Schur), and the term R^{−n} a finite constant plus o(1). So

log s(ρ) = −(1/(nκ))∫_{ρ<|ξ|<R}ϕ(ξ)|ξ|^{−n}dξ + const + o(1), 1/(nκ) = 2/|S^{n−1}|.

Since v(te_n)/t = s(t)(1+O(E(t))) and E(t) → 0, this is (1.1). ∎

## 6. Cited facts

Carleson's estimate, the Harnack and boundary Harnack principles in Lipschitz domains with uniform constants, the Caccioppoli inequality, the expansion of harmonic functions in a half annulus, and smooth dependence of the first Dirichlet eigenvalue of a spherical cap on the angle.

## 7. Not claimed

- The asymptotic formula (1.1) is not claimed as new, and the answer is a corollary of it. The 2005 paper itself was not read, only the display in the survey.
- Priority (25 December 2026): arXiv, a web search, a web search restricted to hexagonmath.org, zenodo.org, preprints.org, arxiv.org and ssrn.com, and the survey of Apushkinskaya and Nazarov on the normal derivative lemma (arXiv:2206.08043, searched by keyword) gave no paper that states this criterion. The survey says that
  such a condition "apparently" can be deduced from related Kozlov–Maz'ya asymptotics for variable coefficients. Two of three OpenAlex queries and both zbMATH queries failed or returned nothing. Safonov (arXiv:0810.0522) has different geometric criteria for general operators; only its introduction was read.
- No numerical experiment was run beyond the hand check of the constant for a planar angle.

## Remarks added after the review

An independent AI referee rederived every step ([report](../mazya36-review/REPORT.md)): **claims 1–4 are correct
and no gap was found, but this should not be counted as an open problem solved.** This is not human peer review.
The changes below have not been carried out in the text above.

1. **Status (required change to the verdict line).** Claim 1 is an immediate corollary of the Kozlov–Maz'ya
   formula, which the list itself points to ("Prove that…" with the route named); the formula with the right
   constant is displayed in arXiv:1010.0480, §4.1, and §1 above then suffices. Suggested label: "an exercise set
   by Maz'ya, carried out by his route, with a self-contained proof of the known formula for the Laplacian". That
   proof is the part with some independent value; it is not certified as new.
2. **Meaning of (5.15).** The list writes "< ∞, where the integral is improper", not "converges". If (5.15) means
   "the limit exists in [−∞, ∞)" and the property means "the derivative exists in (0, +∞]", the printed statement
   is literally true (sufficiency for general u under this reading is only sketched in the report). If it means
   "bounded above", it is claim 1. So claim 2 does not show that the list is wrong and must not be described so.
3. **Prior art to cite.** Kozlov–Maz'ya 2003 (Ann. Sc. Norm. Super. Pisa, pp. 552–553, on Numdam): under the
   square-Dini condition, solutions near a smooth boundary with variable coefficients are Lipschitz at O iff a
   one-sided liminf condition holds; flattening the boundary turns this problem into theirs. The
   Burdzy–Carroll–Gardiner theorem (1986–91; read in Carroll 2002 and Hirata 2005) settles, without (5.14), every
   case where ∫ϕ⁺|ξ|^{−n} or ∫ϕ⁻|ξ|^{−n} is finite, including the counterexample of claim 2; only the case where
   both are infinite (cancellation) goes beyond it. Verzhbinskii–Maz'ya 1967 has a necessary and sufficient Dini
   condition for paraboloid-type domains (according to the Apushkinskaya–Nazarov survey).
4. **Checks.** Lemma 1(a),(c), Lemma 3 and the §5 bookkeeping were rederived (the errors converge to a constant
   plus o(1), not just O(1)). The constant 2/|S^{n−1}| passes four checks: Hadamard's first variation for all n,
   the planar angle, the cone in n = 3, and consistency for |ξ|^{1+α}. The example of claim 2 satisfies (5.14).
   A small non-rigorous finite-difference test in the plane agrees in sign and constant.
5. **Not reached.** The 2005 Kozlov–Maz'ya paper (it has a section of further corollaries and may contain this
   exact criterion: a human should open it before any priority claim); the originals of Burdzy, Burdzy–Williams,
   Carroll 1988, Gardiner, Verzhbinskii–Maz'ya; MathSciNet.
