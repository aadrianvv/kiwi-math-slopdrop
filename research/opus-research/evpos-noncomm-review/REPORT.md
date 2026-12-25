# Referee report on evpos-noncomm/PROOF.md (Problem 19 of arXiv:2410.00416)

*AI-generated referee report; not a substitute for human peer review.*

## Verdict: CORRECT

I rederived every step by hand, looking for an error, and found none. For every 1 < p < 2 the construction gives an individually
eventually positive C₀-semigroup on L^p(L(F_∞)) with s(A) = 0 < ω₀(A). This answers Problem 19 in the negative as it is worded (all
p ∈ [1,∞), any M). The range 2 < p < ∞ stays open. No repair is needed; optional improvements are listed at the end.

## 1. Proposition 5(b): Qⁿx ≥ −C‖x‖_p·1 — correct

*Lemma 4.* With ψ(s) = min(s², s^p) and |h| = min(s, s^{p−1}):
- gh = ψ. For s ≤ 1, s^{p−1} ≥ s because p−1 < 1, so the minimum is s and gh = s². For s ≥ 1, gh = s^p.
- |h|² = min(s², s^{2p−2}) ≤ ψ because 2p−2 ≤ p. |h|^q = min(s^q, s^p) ≤ ψ because (p−1)q = p and q ≥ 2.
- Σ∫g_a h_a = Σ∫g_a h_a° = τ(xΣλ_a(h_a°)), because g_a has mean 0.
- Hölder and Lemma 3(b) give Ψ ≤ C max(Ψ^{1/q}, Ψ^{1/2}). Ψ is finite because x ∈ L² and J is finite, so Ψ ≤ C may be concluded.
- h_a ∈ L^q, because |g|^{p−1} ∈ L^{2/(p−1)} and 2/(p−1) ≥ q.

*Truncation.* For x ≥ 0, ‖x‖_p = 1: g_a = E_ax − τ(x) ≥ −τ(x) ≥ −1. This is the only use of positivity. Cut at 2^{K/p}. The identity
g = (g1_{g≤s})° + g1_{g>s} − ∫g1_{g>s} is right because ∫g = 0. Then:
- the middle terms are positive;
- the scalar is Σ_aΣ_K 2^K·2^{−K/p}∫_{g_a>2^{K/p}}g_a ≤ CΣ_a∫_{g_a>1}g_a·g_a^{p−1} (geometric series with ratio 2^{1−1/p} > 1, dominated by its
  last term 2^{K(1−1/p)} ≤ g^{p(1−1/p)} = g^{p−1}), which is ≤ CΨ;
- Lemma 1 applies to Y₁, since distinct pairs (a,b) have distinct b. The max term is ≤ 2 (weight 2^{−K/p} times height 2·2^{K/p}). The
  square sum is ≤ CΣ∫min(g², |g|^p), by a geometric series that converges exactly because p < 2.

Each K occurs at most once per (a, n), so nothing depends on n. The passage to infinite J (L² limit) and to general x ∈ L^p_+ (spectral
truncations, closed cone) is fine.

## 2. Step 2: GP₁ : L^p → L², and s(A) = 0 — correct

- h̃ is the convolution of h with the periodised kernel Σ_m e^{−ζ(s+2πm)}, which is bounded for Re ζ > 0. So ‖h̃‖_∞ ≤ C_ζ‖h‖₁ and h̃ has mean 0.
  Lemma 1 gives ‖Σλ_a(h̃_a)‖_∞ ≤ 3C_ζ(Σ‖h_a‖₂²)^{1/2}. By duality GP₁ : L¹ → L², hence L^p → L² (τ is a probability trace).
- GⁿQⁿ = QⁿG^{n−1}(GP₁), with Qⁿ and G^{n−1} estimated on L², where ‖Qⁿ‖ ≤ C₂. The norm is O((Re ζ)^{−n}) and the Neumann series converges for
  Re ζ > 1, i.e. Re λ > 1−c. The factorisation ζ−D−Q = (ζ−D)(1−GQ) on D(D) and the invariance of D(D) under (1−GQ)^{−1} are right.
- 0 is an eigenvalue (A1 = 0) and L^p = ℂ1 ⊕ ker P₀ reduces A. So σ(A) ⊂ {0} ∪ {Re λ ≤ 1−c} and s(A) = 0 exactly. No spectral mapping theorem is used.

*Second check by a different route.* U_t is 2π-periodic, so A splits over the Fourier subspaces X_m. On X_m ∩ V, A acts as im − c + Q. The vectors
there are Σ_a α_aλ_a(e^{imθ}), whose L^p norm is equivalent to the ℓ² norm of α (Lemma 3 and duality). So Q is power bounded on each X_m, uniformly in m. The growth
2^{n/p} only appears when many Fourier modes act together (narrow peaks). This is the usual mechanism for s < ω₀.

## 3. Proposition 5(c): ‖Qⁿ‖ ≥ c2^{n/p} — correct

τ(Qⁿx·y) = ΣW_b^p(ε−ε²) = 2ⁿε(1−ε), since the off-diagonal terms vanish by freeness. In ‖y‖_q the terms are (2ⁿε)^{1/q}, O_n(ε^{1/2}) and O_n(ε), and q > 2 makes the
first dominate as ε → 0 with n fixed. The constant c is independent of n; only ε depends on n, which is allowed. The proof of 5(a) also gives the converse: for
Qⁿ the first sum becomes 2^p·2ⁿ·Σ_a∫_{|g_a|>1}|g_a|^p, so ‖Qⁿ‖ ≤ C2^{n/p}. Hence **ω₀(A) = 2^{1/p} − c exactly**, slightly more than claimed.

*Numerics* (`check_free_exact.py`; expected output `out.txt`; run `python check_free_exact.py`, numpy, under a minute; floating point, plausibility only). Instead of random
matrices it uses the R-transform of free projections, so the free model is computed directly.
- ‖Qⁿx‖_p/‖x‖_p equals 2^{n/p} to about four digits, for p = 1.2, 1.5, 1.8 and n ≤ 4.
- The bottom of the spectrum of Qⁿx/‖x‖_p, minimised over ε = 2^{−1},…,2^{−120}, stabilises as n grows to 8: −10.0 (p = 1.2), −7.06 (1.4), −6.78 (1.5), −8.57 (1.8).
- For p = 1.05 and 1.95 it is much larger (−30.7 and −15.7, not yet stable or limited by the ε range), as expected since C₃ blows up at p = 1 and p = 2.
- Only peaks at the root are tested; the author's script covers other x ≥ 0.

## 4. Wording, definition, and positivity of T(t)

I read Problem 19 in v2. The wording is as quoted. The definition is: "for each 0 ≤ f ∈ E, there exists t₀ ≥ 0 such that e^{tA}f ≥ 0 for all t ≥ t₀". The source adds
that p = 1, 2 is positive, with proofs written for commutative L^p that "can be adapted". PROOF.md should say it that way.

Step 1 is right. Q kills constants, so for x ≥ 0

T(t)x = τ(x)(1−e^{−ct})1 + e^{−ct}U_tx + e^{−ct}Σ_{n≥1}(tⁿ/n!)U_tQⁿx ≥ [τ(x)(1−e^{−ct}) − C₃‖x‖_p(e^{(1−c)t} − e^{−ct})]·1.

No L^∞ bound on e^{tQ}x is needed, and none holds: only the *negative part* is bounded by a multiple of 1, and that part grows like e^t, slower than e^{ct}, while the L^p norm
grows like e^{2^{1/p}t}. x = 0 is trivial. x ≥ 0 with τ(x) = 0 forces x = 0 because τ is faithful. For small trace, t₀(x) ≈ (c−1)^{−1}log(C₃‖x‖_p/τ(x)) is finite but unbounded over the cone, so
the positivity is individual only. Consistency: eventually ‖T(t)x‖₁ = τ(x) stays constant while ‖T(t)x‖_p may grow. That is possible for p > 1 and impossible for p = 1.

## 5. C₀-semigroup, domain, ω₀ — correct

Q is bounded on L^p by 5(a): only K ∈ {0, 2^i} occur, so the "large" part costs a factor 2, and the "small" part uses the ℓ²-bound and (3.1). U_t is trace preserving, isometric, periodic and
strongly continuous, and it commutes with the E_a, hence with P₀, P₁, Q. So T(t) = P₀ + e^{−ct}U_te^{tQ}(1−P₀) is a C₀-semigroup whose generator is a bounded perturbation of D. Step 3: 𝔼_n isolates
the level-n term (freeness kills the centred elements of other levels), and Stirling gives ω₀ ≥ 2^{1/p} − c > 0. The scaling Q → κQ is correct.
The tree facts (T), (1.1), (1.2) are correct: subsets of {2^i,…,2^{i+n−1}} have distinct sums, and b determines its ancestor a.

## 6. Free-probability inputs — correct, and proved in the text

- Lemma 1 (Voiculescu): (1−p_a)λ_a(g)(1−p_a) = 0 and S*S = Σ‖g_a‖₂²(1−p_a) are right.
- Lemma 2: 2‖x‖_∞ + 2‖x‖₂ ≤ 4‖x‖_∞, then duality and interpolation.
- Lemma 3(a), p < 2: upper bounds by the ℓ^p(L^p) norm *or* the ℓ²(L²) norm. This is the correct direction for p < 2 (the norm is an infimum over decompositions), and the proof uses it
  only that way, splitting each function.
- Lemma 3(b), q > 2: upper bound by the *maximum*, the correct direction for q > 2. The weak-type proof is right (‖X′‖_∞ ≤ 2s+2 ≤ 4s, Chebyshev, ∫₁^{|h|}s^{q−3}ds). Its constant blows up as q ↓ 2, which is harmless.

All constants depend on p only.

## 7. Consistency with the positive theorems

**Coine–Laforge–Ricard, Theorem 3.11** (s = ω for *positive* semigroups on L^p(M), M semifinite, 1 ≤ p < ∞). T must therefore be non-positive. A direct proof: let x = λ_∅(1_A), |A| = ε, n ≥ 1, N = |I_n|. Then
𝔼_nT(t)x = ε + e^{−ct}(tⁿ/n!)Σ_{b∈I_n}W_b U_tλ_b(1_A − ε). If Nε < 1, the N projections of trace ε have a common nonzero subprojection of their complements, and on it 𝔼_nT(t)x = ε(1 − q_n),
q_n = e^{−ct}(tⁿ/n!)Σ_bW_b. Since Σ_bW_b ≥ 2^{(2ⁿ−1)(1−1/p)}, q_n → ∞ for every t > 0. So **no T(t), t > 0, is positive**. Their argument needs positivity of the whole
operator kernel (Corollary 2.8), which T never has.

**Arnold, Theorem 1.1** (s = ω₀ for individually eventually positive semigroups on commutative L^p, 1 < p < ∞).
I transplanted the construction to classically independent copies of L^∞(𝕋). Boundedness of Q, the bound s(A) ≤ 0 and the growth of ‖Qⁿ‖ survive
(Rosenthal's inequality replaces Lemma 3(b) and gives GP₁ : L^p → L²). *Only the lower bound 5(b) dies*: with positive
probability (1−ε)^N no b ∈ I_n fires, so ess inf 𝔼_nT(t)x = ε(1−q_n) → −∞ as n → ∞, now for *fixed* ε. So T(t)λ_∅(1_A) is unbounded below for every t > 0 and T is not
eventually positive. The script shows the contrast: at n = 8, p = 1.5 the bottom is −6.8 (free) against −1.5·10²⁶ (independent). There is no contradiction with Arnold.

*Where Arnold's proof breaks.* Its last step uses that ∫h(t)T_tf dt ≤ H for all h ≥ 0, ‖h‖_{p′} ≤ 1, implies (∫|T_tf|^p dt)^{1/p} ≤ H, a lattice supremum. In the free setting this
implication is false. Take N = ε^{−p} (rounded) free projections p_i of trace ε. By Lemma 1, for p < 2 and ‖h‖_{p′} ≤ 1,
‖Σh_ip_i‖_∞ ≤ 1 + 2ε^{1/2}N^{1/2−1/p′} + εN^{1/p} ≤ 4, but Στ(p_i^p) = Nε = ε^{1−p} → ∞. This is the mechanism of the counterexample.

## 8. The excluded exponents

- **p = 1.** (3.1), Lemma 4 (with ‖h‖_∞ ≤ 1) and ‖Qⁿ‖ ≥ c2ⁿ still hold, but the scalar r becomes Σ∫g·#{K : 2^K < g} ~ ∫g log g, which is not controlled by ‖g‖₁. So 5(b) fails, as it must.
- **p = 2.** Σ_b W² = 2ⁿ, so ‖Qⁿ‖ = 2^{n/2} already on L², on every Fourier mode. (1.1), (3.1) and the Neumann series fail, and s and ω₀ move together.
- **p > 2.** Q is not even bounded: ‖Qλ_a(e^{iθ})‖_p ≥ ‖Qλ_a(e^{iθ})‖₂ = (1+2^{i(1−2/p)})^{1/2} → ∞ as the level i of a tends to ∞. Duality does not help. 5(b) bounds τ((T(t)x)y) from below for each x uniformly in y, whereas
  T(t)* would need it for each y uniformly in x. PROOF.md rightly leaves this range open.

## Literature

I found no earlier answer to Problem 19 for individually eventually positive semigroups on noncommutative L^p.
- Read: 2410.00416 (Problem 19 and comments), 2608.15038 (in full), 2609.09339 (introduction, Corollaries 2.6–2.8, Section 3.3).
- arXiv API: "eventually positive" with "semigroup" (the 25 newest); the same phrase with von Neumann / noncommutative / trace class / Schatten (0 hits); "growth bound" with "spectral bound" (8 hits).
- zbMATH Open, Crossref, OpenAlex and web searches, including one restricted to zenodo.org and hexagonmath.org: nothing on the question. Two of three OpenAlex queries failed (HTTP 503) and one zbMATH query failed (404).
- Missing from PROOF.md, all about *positive* semigroups or the commutative/Hilbert case, so not in conflict: Prajapati–Sinha–Srivastava, *Lyapunov property of positive C₀-semigroups on non-commutative L^p spaces* (2019,
  doi:10.7153/oam-2019-13-64; summary only read); Groh, arXiv:2601.05025 (positive semigroups on C*-algebras and preduals; abstract read); Dobrick, arXiv:2609.00425 (individual versus uniform eventual positivity
  for self-adjoint semigroups on ℓ²; abstract read).

## Not checked

- The proofs of the cited positive theorems (only their statements, and Arnold's argument as described above).
- The claim that the p = 1, 2 proofs adapt to the noncommutative setting; this is the source's assertion and is not used.
- I did not rerun check_random_matrix.py; I replaced it by an independent computation.
- Subscription databases (MathSciNet) and unpublished work.

## Optional improvements to PROOF.md

1. State ω₀(A) = 2^{1/p} − c exactly (point 3).
2. Add the direct proof that no T(t) is positive, and the explicit failure of the commutative transplant (point 7). Section 5 now says only that Lemma 1 has no commutative analogue.
3. Say that p = 1, 2 is asserted by the source to follow by adapting commutative proofs (point 4).
4. Section 5, p = 2: "(1.1) and (3.1) fail" is right; add that for p > 2 Q is unbounded.
5. Cite the three papers above.
