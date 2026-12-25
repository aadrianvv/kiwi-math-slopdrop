# Maz'ya's Problem 52 (§6.6): growth of p-harmonic functions with infinite energy at a boundary point

*AI-generated research draft. Not peer reviewed.*

**Source.** V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*
(2018), [§6.6, p. 27](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=27). Let 1 < p < n and let u solve Δ_p u = 0 in Ω near
O ∈ ∂Ω with zero Dirichlet data near O. "Prove the following conjecture. If the energy integral of u is divergent, then, for 2r < δ,

‖u‖_{L^p(B_δ∖B_r)} ≥ c(δ) r^{-(n-p)/(p-1)} exp( c ∫_r^δ cap_p(B_ρ∖Ω)/cap_p(B_ρ) dρ/ρ )."

"This assertion was established for the linear uniformly elliptic equation" in [Maz'ya, Mat. Zametki 2 (1967) 209–220].

**Verdict: SOLVED in the normalisation of the linear theorem.** The printed display cannot be meant literally: R. Zeraoulia
([preprints.org 202606.1541](https://doi.org/10.20944/preprints202606.1541.v1), June 2026, abstract read) showed that it fails for p = 2
because the raw L^p norm lacks a factor r^{-n/p}, and says that this "does not settle the correctly normalized nonlinear
Phragmén–Lindelöf problem". (Same effect for every p: Ω = B_1∖{0}, u = |x|^{-(n-p)/(p-1)} − 1.) Maz'ya's 1967 paper uses
𝓜_r(u) = r^{-n}∫_{ring at scale r} u² dx (formula (3) and Theorem 3 there). With that normalisation the conjecture is
proved below for every p ∈ (1,n), with the capacity ratio to the first power, as printed.

## 1. Statement

Notation: n ≥ 2, 1 < p < n, β = (n−p)/(p−1), A(ξ) = |ξ|^{p−2}ξ, Ω ⊂ R^n open, O = 0 ∈ ∂Ω,
γ(t) = cap_p(B̄_t∖Ω)/cap_p(B̄_t).

**Solutions.** u ∈ W^{1,p}_loc(Ω) is a solution in Ω∩B_δ with zero data on ∂Ω∩B_δ∖{0} if ηu ∈ W_0^{1,p}(Ω) for all η ∈ C_c^∞(B_δ∖{0}) and
∫A(∇u)·∇φ = 0 for all φ ∈ W_0^{1,p}(Ω) with compact support in B_δ∖{0}. No sign is assumed. We extend u by 0 outside Ω. Then
u_± are subsolutions in B_δ∖{0} (test with φ·min(u_±/ε,1), φ ≥ 0, and let ε → 0), so they are locally bounded there. Put

M(r) = ess sup { |u(x)| : 7r/8 < |x| < 9r/8 },  A_r(u) = ( r^{-n} ∫_{Ω∩{r<|x|<2r}} |u|^p dx )^{1/p}.

**Theorem A.** There are C, c > 0 depending only on n and p such that, for u as above, 0 < δ' < δ'' < δ, m = ess sup{|u| : δ'<|x|<δ''}, 32r ≤ R ≤ δ',

|u(x)| ≤ m + C M(r) (r/R)^β exp( −c ∫_r^R γ(t) dt/t )  for a.e. x ∈ Ω with R/2 < |x| < δ'.

**Theorem B (the conjecture).** If ∫_{Ω∩B_{δ'}} |∇u|^p dx = ∞ for some (equivalently each) δ' < δ, then there are r_0 > 0 and c(u) > 0 with

M(r) ≥ c(u) r^{-β} exp( c ∫_r^{δ} γ(t) dt/t )  and  A_r(u) ≥ c(u) r^{-β} exp( c ∫_r^{δ} γ(t) dt/t ),  0 < r < r_0,

where c = c(n,p) > 0. Consequently ‖u‖_{L^p(Ω∩B_δ∖B_r)} ≥ c(u) r^{n/p−β} exp(c∫_r^δ γ dt/t) for small r.

The constant in front must depend on u, since u may be multiplied by a constant. The power 1 of γ is of the right order: see §6.

**Proof of B from A.** Suppose the first inequality fails for every c(u) and r_0. Then there are r_k → 0 with
M(r_k) r_k^β exp(c∫_{r_k}^δ γ dt/t) → 0. Fix R ≤ δ'. The integrals from r_k to R and to δ differ by a bounded amount, so A gives
|u| ≤ m on Ω∩{R/2<|x|<δ'}. As R is arbitrary, |u| ≤ m on Ω∩B_{δ'}. Test the equation with φ = η^p u, η = 0 on B_ε, η = 1 on
B_{δ'/2}∖B_{2ε}, |∇η| ≤ C/ε near B_ε: ∫η^p|∇u|^p ≤ C∫|u|^p|∇η|^p ≤ C m^p(ε^{n−p} + 1), so the energy near O is finite, a contradiction. (Energy
away from O and inside B_δ is always finite, so the choice of δ' does not matter.)
For A_r: apply the bound for M at the radius 3r/2. Its ring is {21r/16<|x|<27r/16}, and local boundedness of u_± gives M(3r/2) ≤ C A_r(u). The change of
lower limit in the integral costs a constant because γ ≤ 1. ∎

The rest proves Theorem A. C, c denote constants depending only on n, p. q.e. means outside a set of p-capacity zero, and Sobolev functions are
taken quasicontinuous. D = D^{1,p}(R^n) is the closure of C_c^∞ in the norm ‖∇·‖_p.

## 2. The comparison function w

Let K = {x ∉ Ω : 2r ≤ |x| ≤ R/4} (compact) and let w minimise ∫|∇w|^p over the closed convex non-empty set {w ∈ D : w = 1 on B_r, w = 0 q.e. on K}.
Then 0 ≤ w ≤ 1 and

(2.1) ∫A(∇w)·∇φ = 0 for all φ ∈ D with φ = 0 on B_r and φ = 0 q.e. on K.

(2.2) w is a subsolution in R^n∖B̄_r: for 0 ≤ φ ∈ C_c^∞(R^n∖B̄_r), (w−tφ)_+ is admissible and has energy at most that of w−tφ, hence ∫A(∇w)·∇φ ≤ 0.
So Δ_p w = μ ≥ 0 there, μ a Radon measure. It is carried by K, does not charge sets of zero capacity, and −∫A(∇w)·∇φ = ∫φ dμ for bounded φ ∈ D with compact support in {|x|>r}.

**Comparison.** |u| ≤ m + M(r) w a.e. on Ω∩{r<|x|<δ'}. Take φ = (u − m − M(r)w)_+ on r<|x|<δ' and 0 elsewhere. On 7r/8<|x|≤r we have w = 1, u ≤ M(r); on
δ'<|x|<δ'', u ≤ m; so φ ∈ W^{1,p}(R^n) with compact support in B_δ∖{0}. Off Ω, u = 0 q.e. (away from O), hence φ = 0 q.e. off Ω and φ ∈ W_0^{1,p}(Ω).
So φ is admissible for u and in (2.1). Subtracting, ∫_{φ>0}(A(∇u) − A(M∇w))·(∇u − M∇w) = 0, so φ = 0. Same for −u. If M(r) = 0 the same argument gives |u| ≤ m.

So Theorem A follows from

(2.3) w(x) ≤ C (r/R)^β exp(−c∫_r^R γ dt/t) for |x| ≥ R/2.

## 3. Flux

For a.e. ρ > r let F(ρ) = −∫_{∂B_ρ}|∇w|^{p−2}∂_ρ w dσ. For radial Lipschitz ζ vanishing near B̄_r, constant near infinity, −∫A(∇w)·∇ζ = ∫F(ρ)ζ'(ρ)dρ, and
if ζ has compact support this equals ∫ζ dμ. So F has a nonincreasing version with F(ρ_1) − F(ρ_2) ≥ μ({ρ_1<|x|<ρ_2}), constant (= F_∞) for ρ > R/4.
Let m(ρ) = ess sup_{|x|>ρ} w.

**Lemma 1.** F(2ρ) ≤ C ρ^{n−p} m(ρ)^{p−1} for ρ ≥ r. In particular F(2r) ≤ C r^{n−p}.
*Proof.* With ζ = 0 for |x| ≤ 3ρ/2, ζ = 1 for |x| ≥ 2ρ, linear between: F(2ρ) ≤ ∫Fζ' ≤ (2/ρ)∫_{3ρ/2<|x|<2ρ}|∇w|^{p−1}. Hölder and the Caccioppoli inequality
∫η^p|∇w|^p ≤ C∫w^p|∇η|^p for the subsolution w, η supported in ρ<|x|<3ρ, give the claim. ∎

**Lemma 2.** sup_{|x|≥R/2} w ≤ C (F_∞ R^{p−n})^{1/(p−1)}; in particular F_∞ ≥ 0.
*Proof.* w is nonnegative and p-harmonic in |x| > R/4. Let k' = min_{|x|=R/2}w. By Harnack w ≤ Ck' on |x| = R/2, hence for |x| ≥ R/2 (test (2.1) with (w−Ck')_+
restricted to |x|>R/2). If k' = 0 the claim holds, as then w = 0 for |x| > R/4 and F_∞ = 0. Let k' > 0, g = k'(R/2|x|)^β, which is p-harmonic with gradient in L^p(|x|>R/2). Then w ≥ g for |x| ≥ R/2 (test with
(g−w)_+). Let t > 1, φ radial, φ = 0 for |x| ≤ 5R/8, φ = 1 for |x| ≥ R, nondecreasing, H = min((tw−g)/ε, 1) ≥ 0. Then φH ∈ D is admissible for both equations, so

0 = ∫H (A(t∇w) − A(∇g))·∇φ + ε^{-1}∫_{0<tw−g<ε} φ (A(t∇w) − A(∇g))·(t∇w−∇g).

The last term is ≥ 0. As ε → 0, H → 1 since tw > g, so ∫(A(t∇w) − A(∇g))·∇φ ≤ 0, that is −t^{p−1}F_∞ + F_g ≤ 0, where F_g = c k'^{p−1}R^{n−p}
is the flux of g. Let t → 1. ∎

**Proposition 3 (absorption).** There is c_0 = c_0(n,p) > 0 such that for every ρ ≥ r, with K_ρ = K∩{2ρ≤|x|≤4ρ} and δ_ρ = cap_p(K_ρ)/ρ^{n−p},

μ({ρ<|x|<8ρ}) ≥ c_0 δ_ρ F(4ρ), hence F(ρ) ≥ (1 + c_0δ_ρ) F(8ρ).

**(2.3) from Lemmas 1, 2 and Proposition 3.** Let ρ_j = 2^j r, and let j run over 0 ≤ j ≤ J, J maximal with 4ρ_J ≤ R/4. Apply the proposition along each residue class mod 3 of indices j ≥ 1, starting from F(ρ_j) ≤ F(2r) ≤ C r^{n−p}
and ending with F_∞. Taking the geometric mean of the three bounds, and using δ_ρ ≤ C (so ln(1+c_0δ) ≥ cδ, and the term j = 0 costs a constant),
F_∞ ≤ C r^{n−p} exp(−cΣ_{j≤J}δ_{ρ_j}). For 2ρ_i ≤ t ≤ 4ρ_i, i ≤ J, subadditivity gives cap_p(B̄_t∖Ω) ≤ C r^{n−p} + Σ_{j≤i} cap_p(K_{ρ_j}), so

∫_r^Rγ dt/t ≤ C + CΣ_{i≤J} ρ_i^{p−n}( r^{n−p} + Σ_{j≤i}ρ_j^{n−p}δ_{ρ_j}) ≤ C + CΣ_{j≤J}δ_{ρ_j}

(the scales not covered contribute at most C as γ ≤ 1). So F_∞ ≤ C r^{n−p}exp(−c∫_r^Rγ dt/t), and Lemma 2 gives (2.3), because (n−p)/(p−1) = β. ∎

## 4. Proof of Proposition 3

Let R_0 = {ρ<|x|<8ρ}, and let v be p-harmonic in R_0 with T := v − w ∈ W_0^{1,p}(R_0) (extended by 0). As w is a subsolution, T ≥ 0. By Harnack there are H = H(n,p) and k ≥ 0 with

k ≤ v ≤ Hk on {5ρ/4 ≤ |x| ≤ 5ρ}.

If k = 0, then w = 0 on that ring, so F(4ρ) = 0 and nothing is to be proved. Let k > 0. We have w ≤ v ≤ Hk on the ring, and testing (2.1) with (w−Hk)_+ restricted to |x| > 5ρ/4 gives

(4.1) w ≤ Hk for |x| > 5ρ/4; and then v ≤ Hk on {5ρ/4<|x|<8ρ} (v = w on |x| = 8ρ).

Lemma 1 with 2ρ for ρ gives

(4.2) F(4ρ) ≤ C k^{p−1}ρ^{n−p}.

Put θ = μ(R_0)/(k^{p−1}ρ^{n−p}).

**Step 1: if θ is small, T is small in measure.** Let T_k = min(T,k). Since ∫A(∇v)·∇T_k = 0 and −∫A(∇w)·∇T_k = ∫T_k dμ ≤ kμ(R_0),

(4.3) ∫_{T<k} (A(∇v) − A(∇w))·(∇v − ∇w) ≤ θ k^pρ^{n−p}.

(T_k ∈ W_0^{1,p}(R_0) is a limit of functions compactly supported in R_0, so (2.2) applies.) The integrand is nonnegative; keep only R_1 = {2ρ<|x|<8ρ}. If p ≥ 2 the integrand is ≥ c|∇T|^p. If p < 2 it is ≥ c|∇T|²(|∇v|+|∇w|)^{p−2}, and
∫_{R_1}(|∇v|^p + |∇w|^p) ≤ Ck^pρ^{n−p}: for w by Caccioppoli on {5ρ/4<|x|<9ρ} and (4.1); for v by testing its equation with η^pT, η = 0 for |x| ≤ 3ρ/2 and η = 1 for |x| ≥ 2ρ
(T vanishes at |x| = 8ρ), which gives ∫η^p|∇v|^p ≤ C∫η^p|∇w|^p + C∫|∇η|^pT^p. By Hölder, in both cases

∫_{R_1}|∇T_k|^p ≤ C θ^{min(1,p/2)} k^pρ^{n−p}.

T_k vanishes on |x| = 8ρ, so by Poincaré ∫_{R_1}T_k^p ≤ Cθ^{min(1,p/2)}k^pρ^n. Hence for each η_0 ∈ (0,1) there is ε(η_0,n,p) > 0 with

(4.4) θ < ε ⟹ |{x ∈ R_1 : T ≥ η_0k}| ≤ η_0ρ^n.

It matters here that only the inner boundary of R_0 can carry large values of w, and that Poincaré is used from the outer boundary.

**Step 2: absorption for small θ.** We use the Kilpeläinen–Malý theorem (Acta Math. 172 (1994), Theorem 1.6): if s ≥ 0 is p-superharmonic in B(x,3τ) and −Δ_ps = ν, then with
W^ν(x,τ) = ∫_0^τ(ν(B(x,σ))σ^{p−n})^{1/(p−1)}dσ/σ,

C_1W^ν(x,τ) ≤ s(x) ≤ C_2 inf_{B(x,τ)}s + C_3W^ν(x,2τ).

Let η = min(1/(4C_2), 1/2). By the Hölder estimate for p-harmonic functions there is κ = κ(n,p) ≤ 1/8 such that osc_{B(z,4κρ)}v ≤ ηk for all z with 2ρ≤|z|≤4ρ. Cover
{2ρ≤|x|≤4ρ} by N = N(n,p) closed balls of radius κρ centred in it; for one of them, B̄ = B̄(z,κρ), cap_p(K_ρ∩B̄) ≥ cap_p(K_ρ)/N. Let 𝔅 = B(z,4κρ) ⊂ {3ρ/2<|x|<9ρ/2},
V = sup_𝔅v ≥ k, s = V − w ≥ 0 on 𝔅. Then −Δ_ps = μ in 𝔅. Every ball B(x,κρ), x ∈ B̄, contains a ball of
radius κρ/4 lying in R_1. Let η_0 = min(η, (κ/4)^n|B_1|/2) and assume θ < ε(η_0), so that (4.4) holds. For x ∈ B̄ the ball B(x,κρ) then contains a set of positive measure where T < η_0k, and there s = (V−v) + T ≤ 2ηk. For q.e. x ∈ K_ρ∩B̄, s(x) = V because w(x) = 0. Hence, for these x,

V ≤ 2C_2ηV + C_3W^μ(x,2κρ), so W^μ(x,2κρ) ≥ V/(2C_3) ≥ k/(2C_3).

Let ν be the restriction of μ to B(z,3κρ) and let S ∈ W_0^{1,p}(B(z,12κρ)) solve −Δ_pS = ν (ν is in W^{-1,p'} since 0 ≤ ν ≤ ζμ with a cutoff ζ). By the lower bound, applied with τ = 2κρ, S ≥ C_1W^μ(x,2κρ) ≥ ck q.e. on K_ρ∩B̄. With λ = ck, min(S,λ)/λ is
admissible for the capacity, so cap_p(K_ρ∩B̄) ≤ λ^{−p}∫|∇min(S,λ)|^p = λ^{−p}∫min(S,λ)dν ≤ λ^{1−p}ν(R^n). Therefore

μ(R_0) ≥ μ(B(z,3κρ)) ≥ c k^{p−1}cap_p(K_ρ) = c δ_ρ k^{p−1}ρ^{n−p} ≥ c δ_ρF(4ρ) by (4.2).

**Step 3: large θ.** If θ ≥ ε then μ(R_0) ≥ εk^{p−1}ρ^{n−p} ≥ cF(4ρ) ≥ cδ_ρF(4ρ), since δ_ρ ≤ C.

Finally F(ρ) ≥ F(8ρ) + μ(R_0) ≥ F(8ρ) + c_0δ_ρF(4ρ) ≥ (1+c_0δ_ρ)F(8ρ). ∎

This completes the proof of Theorems A and B.

## 5. What is cited

Existence, comparison, Caccioppoli, local boundedness of subsolutions, Harnack and Hölder estimates for p-harmonic functions; quasicontinuity and the
q.e. characterisation of W_0^{1,p} (Heinonen–Kilpeläinen–Martio, *Nonlinear Potential Theory of Degenerate Elliptic Equations*); the
Kilpeläinen–Malý two-sided Wolff potential estimate.

## 6. Independent numerical test of the power of γ

For p ≠ 2 one could expect the Wiener power γ^{1/(p−1)} that governs decaying solutions. In R³ outside the thin cone {θ ≤ θ_0} there are solutions r^{−λ}f(θ), and
γ is constant, comparable to θ_0^{2−p} for 1 < p < 2. `cone_check.py` solves the angular equation. The excess λ − β scales like θ_0^{2−p} (fitted slopes 0.697, 0.497,
0.294 for p = 1.3, 1.5, 1.7, against 0.7, 0.5, 0.3), that is like γ to the first power, in agreement with Theorem B. This is a floating-point check of the statement and is not part of the proof.

Run: `python cone_check.py` (numpy, scipy; a few seconds).

## 7. Not claimed

- The printed inequality with the raw L^p norm is false, by the preprint cited above; it is not proved here.
- No value for the constant c in the exponent, and no upper bound for u.
- Only the p-Laplacian is treated. General operators with p-growth, and p ≥ n, are not.
- Novelty: searches on arXiv, OpenAlex (including the works citing Maz'ya's list), Crossref, the open web and a web search restricted to hexagonmath.org,
  zenodo.org and preprints.org found only the preprint above, which leaves the normalised statement open. Its full text could not be opened.

## Remarks added after the review

An independent AI referee rederived every step ([report](../mazya52-review/REPORT.md)): **Theorem A is correct with
one harmless local repair; Theorem B is correct after a sign misprint is fixed.** What is settled is a corrected
Problem 52: the printed formula is false; with the normalisation of Maz'ya's 1967 theorem the conjecture holds for
all 1 < p < n. This is not human peer review. The repairs below have not been carried out in the text above.

1. **Repair (sign).** In the display in the proof of Theorem B the exponent must read
   M(r_k) r_k^β exp(−c∫γ dt/t) → 0. That is what the negation gives and what Theorem A needs.
2. **Repair (scope of a claim).** "Every ball B(x, κρ), x ∈ B̄, contains a ball in R_1" fails for some x with
   |x| < 2ρ. It is used only for x ∈ K_ρ ∩ B̄, where it is true; restrict it to those x.
3. **§7 is too cautious.** It says the falsity of the printed formula is not proved, but the header example
   (punctured ball) proves it for every p.
4. **Optional.** "r < r_0(u)" cannot be replaced by "2r < δ" in general; the report has a counterexample on a
   disconnected Ω.
5. **The three steps the author doubted are sound.** §4 Step 1 for p < 2: the large values near the inner boundary
   are discarded legitimately and Poincaré from the outer sphere works. §4 Step 2: the Kilpeläinen–Malý estimate is
   applied to a constant minus w, not to a difference of two solutions, so −Δ_p s = μ exactly, and the constants
   are chosen in a non-circular order. Lemma 2: signs, powers and admissibility of test functions check. Only
   (±u − m − M(r)w)_+ is tested, which is sound for sign-changing u and irregular boundary points. Constants depend
   only on n and p; p = n is excluded for a real reason (the capacity ratio becomes 0/0).
6. **Source.** The referee read p. 27 of the list and the key pages of the 1967 paper: Theorem 3 there bounds the
   normalised mean, and the corrected statement is its p-version, not a weaker one.
7. **Numerics by the referee** (floating point, its own angular equation, validated against Legendre zeros and the
   p → n limit): thin-cone exponents confirm the first power of γ, including for p > 2. No non-conical domain was
   tested. The coordinating session reran this script.
8. **Priority.** No earlier proof or disproof of the normalised statement was found. Still to be checked by someone
   with library access before novelty is claimed: A. A. Kon'kov, Izv. Math. 78 (2014), 758–808 (capacity-type
   bounds for nonnegative solutions in annular domains; could not be opened), and his 2016 Dokl. Math. note.
   preprints.org 202606.1541 returned a bot-protection page; its abstract says it does not settle the normalised
   problem. The original Kilpeläinen–Malý text was not read (statement confirmed through arXiv:math/0501483).
