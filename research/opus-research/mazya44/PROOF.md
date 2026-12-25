# Maz'ya's Problem 44 (§5.23): the maximum principle for the Lamé system fails for every ν in (1/2, 1)

*AI-generated research draft. Not peer reviewed.*

**Source.** V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*
(2018), [§5.23, p. 24](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=24):

> Let Ω be a domain with compact closure and whose boundary ∂Ω is smooth outside one point. We assume that near this point ∂Ω coincides
> with a cone, not necessarily a Lipschitz graph. We consider the Dirichlet problem Δu + (1−2ν)^{-1}∇ div u = 0 in Ω, u = g on ∂Ω, where ν < 1. The case ν = 1/2 corresponds
> to the Stokes system, when the condition div u = 0 becomes explicit. By [81] for n = 3 […] and [13] for n ≥ 3, the generalized maximum principle
> ‖u‖_{C(Ω)} ≤ C‖g‖_{C(∂Ω)} (5.19) holds provided ν ≤ 1/2. The proof fails for ν > 1/2, which gives rise to the following
> **Problem.** Prove (5.19) under the assumption 1/2 < ν < 1.

**Verdict: DISPROVED.** The requested statement is false, and no ν in (1/2, 1) can be saved for the whole class of domains.

- **Theorem 1.** Let ν = 3/4 and n ≥ 2. Then (5.19) fails for *every* bounded domain Ω ⊂ R^n that has one boundary point near which ∂Ω is C², with Ω on one side.
  In particular it fails for every Ω in Maz'ya's class, whatever the cone. It even fails with ‖u‖_{L¹(Ω)} added on the right.
- **Theorem 2.** Let 1/2 < ν < 1 and n ≥ 2. There is an explicit ellipsoid and an explicit quadratic field u ≠ 0 solving the system with g = 0.
- **Theorem 3.** Let 1/2 < ν < 1 and n ≥ 3. There is Ω in Maz'ya's class with a genuine (non-smooth) conical vertex for which (5.19) fails. For ν ≠ 3/4 there is
  even a solution u ≠ 0, u ∈ C^∞(Ω) ∩ C(Ω̄), with g = 0.

Theorems 1 and 2 are elementary; Theorem 3 only serves to meet the wording "coincides with a cone" for each ν.

**Why.** Put σ = 2ν − 1. The system is Δu = σ^{-1}∇ div u, and 1/2 < ν < 1 means 0 < σ < 1, exactly the range where the Lamé system is elliptic but not strongly elliptic
(the symbol has eigenvalues −|ξ|² and −(1−1/σ)|ξ|², of opposite signs). The σ for which the Dirichlet problem has non-trivial null solutions are the Cosserat
eigenvalues, which lie in [0,1]. At σ = 1/2 the Dirichlet condition does not satisfy the complementing condition.

## 1. Proof of Theorem 1

For ν = 3/4 the system is Δu − 2∇ div u = 0. If h is harmonic then **u = x_n∇h** is a solution: Δu = 2∂_n∇h, div u = ∂_n h. It vanishes on x_n = 0.

Choose coordinates with the boundary point at 0, Ω∩B_ρ = {x_n > φ(x')}∩B_ρ, |φ(x')| ≤ A|x'|². For small s > 0 let y_s = (0,…,0,−s); it is outside Ω̄. Let Φ be the
fundamental solution, normalised as |x|^{2−n} (n ≥ 3) or log|x| (n = 2), h = (∂_nΦ)(x−y_s), u_s = x_n∇h. Then u_s ∈ C^∞(Ω̄) solves the system in Ω, and |∇h| ≤ C|x−y_s|^{−n}.

- On ∂Ω∩B_ρ (ρ small) |x_n| ≤ A|x'|² and |x−y_s| ≥ c(|x'|+s), so |u_s| ≤ C|x'|²(|x'|+s)^{−n} ≤ C(1+s^{2−n}). On the rest of ∂Ω, |u_s| ≤ C. So ‖u_s‖_{C(∂Ω)} ≤ C(1+s^{2−n}).
- At x = (0,…,0,s) ∈ Ω, |∂_n h| = |(∂_n²Φ)(0,…,0,2s)| = c_n s^{−n} with c_n > 0, so |u_s| ≥ c_n s^{1−n}.

The ratio of the two norms is at least c/s for small s, which is unbounded. Moreover |x_n| ≤ |x−y_s| in Ω∩B_ρ, so |u_s| ≤ C|x−y_s|^{1−n} there and ‖u_s‖_{L¹(Ω)} ≤ C uniformly in s. ∎

## 2. Proof of Theorem 2

Let a_1,…,a_n > 0, E = {q > 0}, q = 1 − Σx_i²/a_i², u = q e_1. Then u = 0 on ∂E, Δu = −2(Σ_i a_i^{−2})e_1 and ∇ div u = ∇(−2x_1/a_1²) = −2a_1^{−2}e_1. So

Δu = σ^{−1}∇ div u with σ = a_1^{−2}/Σ_i a_i^{−2},

and σ takes every value in (0,1). (Take a_2 = … = a_n = 1 and a_1 = τ: σ = σ_τ := τ^{−2}/(τ^{−2}+n−1).) ∎

## 3. Proof of Theorem 3

For ν = 3/4 use Theorem 1. Let σ ∈ (0,1), σ ≠ 1/2.

**3.1 The operator.** For a bounded Lipschitz domain Ω let W = W_0^{1,2}(Ω)^n with ⟨u,v⟩ = ∫∇u:∇v and let S = S_Ω be the bounded selfadjoint operator ⟨Su,v⟩ = ∫div u div v. Since
∫|∇u|² = ∫|div u|² + ∫|du|² on W (du is the exterior derivative of the 1-form u), 0 ≤ S ≤ 1. Su = σu is the weak form of the system with zero data.

(i) *Uniform gaps.* If Ω is star-shaped with respect to a ball B_0 and has diameter ≤ D, then spec S ⊂ {0}∪[c,1−c]∪{1} with c = c(n,B_0,D) > 0. By Bogovskiĭ, every div u, u ∈ W, equals div u' with
u' ∈ W, ‖∇u'‖ ≤ C‖div u‖; so ‖∇u‖ ≤ C‖div u‖ for u ⊥ ker div. In the same way du = du' with u' ∈ W, ‖∇u'‖ ≤ C‖du‖, by the regularised Poincaré-type operators that preserve compact support (Costabel–McIntosh, Math. Z. 265 (2010); for n = 2 this is
again Bogovskiĭ), so ‖∇u‖ ≤ C‖du‖ for u ⊥ ker d.

(ii) *Smooth domains.* If ∂Ω is smooth, spec S∩(0,1)∖{1/2} consists of isolated eigenvalues of finite multiplicity. Indeed L_σ = Δ − σ^{−1}∇div is elliptic, and the Dirichlet condition satisfies the complementing condition for σ ≠ 0, 1/2, 1: the decaying solutions in
{t>0} with tangential frequency ξ' ≠ 0 are (a+td z)e^{iξ'·x'−|ξ'|t}, z = (iξ',−|ξ'|), z·a = (1−2σ)|ξ'|d, and a = 0 forces d = 0. So L_σ : W → W^{−1,2} is Fredholm, and by selfadjointness σ is not in the essential spectrum.

(iii) *Ball.* For the unit ball the eigenvalues in (0,1) are k/(n+2k−2), k ≥ 1: S restricted to (ker div)^⊥ is unitarily equivalent to B = div Δ^{−1}∇ on L²_0(Ω) (S = T*T, B = TT*, T = div). B is the identity on Δ(W_0^{2,2}), whose complement in L²_0
consists of the harmonic functions of mean zero, spanned by homogeneous harmonic polynomials H_k, k ≥ 1; and u = (1−|x|²)∇H_k satisfies ∇ div u = −2k∇H_k, Δu = −2(n+2k−2)∇H_k, div u = −2kH_k. All these numbers are ≤ 1/2, and only finitely many are below any number < 1/2.

(iv) *Long spheroids.* Let E_τ = {x_1²/τ² + x_2² + … + x_n² < 1}. For σ' > 0 and M ∈ ℕ there is τ such that S on E_τ has at least M eigenvalues, with multiplicity, in (0,σ'], when σ' < 1/2. Fix an M-dimensional space of f ∈ C_c^∞(−1/2,1/2) with
∫_{B_1}f(x_1)dx = 0 and put p(x) = f(x_1/τ); then p ∈ L²_0(E_τ) and |∫p div φ| = τ^{−1}|∫f'(x_1/τ)φ_1| ≤ Cτ^{−1}‖f'(·/τ)‖_2‖∇φ‖_2 by Poincaré in the x_n direction. So ⟨Bp,p⟩ = sup_φ(∫p div φ)²/‖∇φ‖² ≤ C_Mτ^{−2}‖p‖².
B is positive and injective on L²_0, and the min-max principle applies.

**3.2 A conical vertex.** Near the pole P = (0,…,0,1), E_τ is {x_n < g_τ(x'')}, x'' = (x_1,…,x_{n−1}), g_τ(x'') = 1 + O(|x''|²), uniformly for τ in a compact interval I ⊂ (0,∞). For small κ > 0 replace g_τ by g̃ = χ(1−κ|x''|) + (1−χ)g_τ,
χ = χ_0(x''/κ), χ_0 = 1 on B_1, supported in B_2. Then |∇(g̃−g_τ)| ≤ Cκ. The new domain Ω_{τ,κ} coincides near P with the circular cone {x_n − 1 < −κ|x''|}, which is not smooth at P, and is smooth elsewhere. So it is in Maz'ya's class.
Ω_{τ,κ} = Φ_{τ,κ}(E_τ) with ‖DΦ_{τ,κ}−I‖_∞ ≤ Cκ, and for small κ all Ω_{τ,κ}, τ ∈ I, are star-shaped with respect to a fixed ball, so (i) holds with one constant c.

Pull everything back to the unit ball B_1 by Φ_{τ,κ}∘diag(τ,1,…,1). The two forms ∫∇u:∇v and ∫div u div v become bounded forms on W_0^{1,2}(B_1)^n that depend norm-continuously on τ and differ by O(κ) from those of E_τ. After normalising with the square root of the
first form we get bounded selfadjoint operators S_{τ,κ} on one Hilbert space, norm-continuous in τ, with ‖S_{τ,κ}−S_{τ,0}‖ ≤ C_1κ for τ ∈ I, S_{τ,κ} unitarily equivalent to S_{Ω_{τ,κ}}.

**3.3 σ is an eigenvalue for some τ.** *Claim: for all small κ > 0 there is τ ∈ I with σ ∈ spec S_{τ,κ}, and it is an eigenvalue.* Choose η > 0 small.

*Case σ < 1/2*, σ+η < 1/2, η < σ. Let N_0 < ∞ be the number of eigenvalues of S_{1,0} (ball) in (0,σ+η], and choose τ_1 by (iv) so that S_{τ_1,0} has at least N_0+1 eigenvalues in (0,σ−η]; I = [1,τ_1]. Suppose σ ∉ spec S_{τ,κ} for all τ ∈ I.
By (i) the spectral projection of S_{τ,κ} for [c,σ] is norm-continuous in τ, so its rank is constant. If C_1κ < min(η,c/2) the rank is ≤ N_0 at τ = 1 and ≥ N_0+1 at τ = τ_1, by the following standard fact: if ‖A−A'‖ < δ, A, A' selfadjoint, then
rank 1_{[a,b]}(A') ≤ rank 1_{[a−δ,b+δ]}(A) (otherwise some unit x in the range of the first projection is orthogonal to the range of the second, and then ‖(A'−m)x‖ ≤ (b−a)/2 and ‖(A−m)x‖ ≥ (b−a)/2+δ with m = (a+b)/2). This is a contradiction.

*Case σ > 1/2*, σ−η > 1/2. By (iii) the ball has no eigenvalue in [σ−η,1). Choose τ_1 < 1 with σ_{τ_1} > σ+η; by Theorem 2, E_{τ_1} has an eigenvalue in (σ+η,1). If σ ∉ spec S_{τ,κ} for all τ ∈ I = [τ_1,1], the projection for [σ,1−c] has constant rank, but
for small κ the rank is 0 at τ = 1 and ≥ 1 at τ = τ_1. Contradiction.

*Eigenvalue.* On the compact set I the points σ have a uniform positive distance from the essential spectra of S_{τ,0}, which lie in {0,1/2,1}, so for small κ, by Weyl's theorem and ‖S_{τ,κ}−S_{τ,0}‖ ≤ C_1κ, σ is not in the essential spectrum of S_{τ,κ}.

**3.4 The eigenfunction is continuous on Ω̄.** Let u ∈ W solve L_σu = 0 in Ω_{τ,κ}. In the interior u is real analytic. Fix p > n. After pulling back, the operators A_{τ,κ} : W_0^{1,q}(B_1)^n → W^{−1,q}(B_1)^n, q ∈ {2,p}, are norm-continuous in τ and ‖A_{τ,κ}−A_{τ,0}‖ ≤ Cκ. As σ ≠ 1/2,
A_{τ,0} is Fredholm of index 0 for both q, with the same kernel of functions smooth on the closed ball. So for each τ_* ∈ I there is a finite-rank operator R with range in smooth functions, bounded on both spaces, such that A_{τ_*,0}+R is invertible for q = 2 and q = p. By a Neumann series A_{τ,κ}+R is
invertible for both q if |τ−τ_*| and κ are small; by compactness of I one bound on κ serves all τ ∈ I. If A_{τ,κ}ũ = 0, ũ ∈ W_0^{1,2}, then (A_{τ,κ}+R)ũ = Rũ is smooth, the equation has a solution in W_0^{1,p} ⊂ W_0^{1,2}, and by uniqueness in W_0^{1,2} it is ũ. So u ∈ W_0^{1,p}(Ω_{τ,κ}) ⊂ C(Ω̄_{τ,κ}) and u = 0 on the boundary.

So u ≠ 0 is a continuous solution with g = 0, and (5.19) fails. ∎

## 4. Checks

`check.py` (sympy, exact, a few seconds; `python check.py`) verifies for n = 2, 3, 4 the identities behind Theorem 1, Theorem 2 and the ball eigenvalues for k = 1, 2, 3. All printed components are 0.

## 5. Not claimed

- For a *given* domain Ω and ν ≠ 3/4 we do not decide whether (5.19) holds. A necessary condition is that 2ν−1 is not a Cosserat eigenvalue with an eigenfunction continuous on Ω̄; a full answer also involves the operator pencil of the cone.
- In Theorem 3 the vertex for ν ≠ 3/4 is a circular cone close to a half-space, which is a Lipschitz graph. For cones that are not Lipschitz graphs, failure is proved here only at ν = 3/4 (Theorem 1).
- Nothing is said about ν ≤ 1/2 or ν > 1, where the system is strongly elliptic (Stokes at 1/2).
- The Cosserat spectrum, including the special role of 1/2 and the ball eigenvalues, is classical (E. and F. Cosserat, Mikhlin, Maz'ya–Mikhlin, Kozhevnikov); the ellipsoid field in Theorem 2 may be known. What is offered as new is only the application to this problem.
- Priority: OpenAlex, zbMATH, arXiv, Crossref and web searches (25 December 2026), including one restricted to hexagonmath.org, zenodo.org, preprints.org and ssrn.com, found no earlier answer to this problem. Some API queries failed, so this is provisional.

## Remarks added after the review

An independent AI referee looked for an error in every step and found none
([report](../mazya44-review/REPORT.md)). This is not human peer review. The changes below have not been carried out
in the text above.

1. **How to present the result (required).** The problem is refuted *as printed*. But the system is strongly
   elliptic iff ν < 1/2 or ν > 1, so (1/2, 1) is exactly the range where strong ellipticity fails and where null
   solutions are classical. §5.21 of the same list assumes 1/(1−2ν) > −1; clearing the denominator without regard
   to sign gives the printed "ν < 1". The intended question is most likely ν > 1, which this text does not answer.
   This is the referee's inference; no erratum was found. The header should say "false as printed", add the
   strong-ellipticity remark, and say that ν > 1 is untouched.
2. **Claim 1 (ν = 3/4, every domain in the class, n ≥ 2): correct.** (Δ + c∇div)(x_n∇h) = (2+c)∇∂_n h for harmonic
   h; the geometry and size bounds hold in every n ≥ 2 (on balls, s·ratio tends to about 0.50, 0.885, 0.65 for
   n = 2, 3, 4). Claim 1 alone refutes the printed statement.
3. **Claim 2 (ellipsoid): correct, all of (1/2, 1) covered,** but an ellipsoid is not literally in the problem's
   class (no boundary point where ∂Ω coincides with a cone), and the field should be presumed classical: E. and
   F. Cosserat have an 1898 note on the ellipsoid. State both.
4. **Claim 3 (a true conical vertex): correct, and proved, not only plausible.** §3.1(i): the referee read
   Costabel–McIntosh at source; their operator depends only on the fixed ball, not on Ω, so the gap is uniform.
   §3.2: norm continuity in τ needs one extra sentence (supplied in the report). §3.3 (constant rank) and §3.4
   (continuity at the vertex) hold. The cones are close to a half-space; for ν ≠ 3/4 nothing is shown for cones
   that are not Lipschitz graphs. Claim 3 is needed only for "no ν in the range can be saved".
5. **Other readings.** "Solvable for every g, with the bound" also fails for suitable domains when ν ≠ 3/4 (some
   smooth data have no W^{1,2} solution; short argument in the report). "Given Ω and ν such that uniqueness
   holds" stays open, except at ν = 3/4.
6. **Source.** The list was read in the author's copy linked above, which is quoted correctly; no arXiv version of
   the list was found (the arXiv number given to the referee by the coordinating session was wrong). The journal
   version, Maz'ya–Plamenevskii [81] and Kozlov–Maz'ya–Rossmann Chapter 3 were not reached.
7. **Literature.** No earlier answer found. Several 2026 papers settle neighbouring items of the list (43, 32–35,
   54, 56); judged by title, none concerns §5.23. Kresin–Maz'ya's half-space kernel is singular exactly at ν = 3/4.
8. **Not checked:** standard L^p elliptic theory, the Bogovskiĭ and Weyl theorems (used as quoted); no numerics on
   a domain with a conical dent.
