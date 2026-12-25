# Individually eventually positive semigroups on noncommutative L^p: growth bound and spectral bound can differ (1 < p < 2)

*AI-generated research draft. It has not been peer reviewed.*

## 0. The question and the verdict

**Source.** *Open problems in one-parameter operator semigroups theory*, [arXiv:2410.00416](https://arxiv.org/pdf/2410.00416#page=14)
(v2), Problem 19 (posed by R. Chill, communicated by S. Arora):

> "Let M be a von Neumann algebra equipped with a normal, semi-finite, and faithful trace τ and p ∈ [1,∞). Let
> (e^{tA})_{t∈[0,∞)} be an individually eventually positive C₀-semigroup on L^p(M,τ). Is s(A) = ω₀(A)?"

*Individually eventually positive*: for each f ≥ 0 there is t₀(f) with e^{tA}f ≥ 0 for all t ≥ t₀(f).

**Verdict: the answer is no in general (DISPROVED for every p in (1,2)).**

**Theorem.** Let M be the free product of countably many copies of (L^∞(𝕋), Lebesgue) with its trace τ (this is the
free group factor L(F_∞)), and let 1 < p < 2. There is an individually eventually positive C₀-semigroup on L^p(M,τ) whose
generator A satisfies s(A) = 0 < ω₀(A). The number ω₀(A) can be made as large as desired while s(A) = 0.

**Known before / not claimed.** For p = 1, 2 the answer is yes (cited in the source). For *positive* semigroups on noncommutative
L^p it is yes for every p: Coine–Laforge–Ricard, [arXiv:2609.09339](https://arxiv.org/abs/2609.09339). For individually eventually
positive semigroups on *commutative* L^p it is yes for every p: L. Arnold, [arXiv:2608.15038](https://arxiv.org/abs/2608.15038).
So the example needs both features, noncommutativity and non-uniform positivity times. **The case 2 < p < ∞ is not settled
here.** The proof below breaks at p = 2 (the sum in (1.1) diverges), as it must.

**Idea.** On a commutative L^p, a lower bound T(t)x ≥ −‖x‖v(t) for all x ≥ 0 can be made linear in x (split the kernel into its
positive and negative parts), and that is why a Weis-type argument survives. In a free product it cannot. For p < 2 there are
operators Q which satisfy Q^i x ≥ −C‖x‖_p·1 for all x ≥ 0 and all i with one constant C, although ‖Q^i‖ grows like 2^{i/p}. Q sends a
peak to a sum of free copies of lower and wider peaks, on many scales at once. A rotation commuting with Q makes the resolvent blind
to this growth.

## 1. Set-up

Fix 1 < p < 2 and q = p′ = p/(p−1) > 2. C denotes constants depending on p only (they may change from line to line).

**Tree.** Let I = ⊔_{i≥0} I_i be a rooted tree, I₀ = {∅}. A node a in I_i has the children (a,k,j) in I_{i+1} with k ∈ {0, 2^i},
1 ≤ j ≤ 2^k. The edge to (a,k,j) has weight 2^{−k/p}. For a in I_i and a descendant b in I_{i+n}, let W_{ab} be the product of the
weights on the path, W_{ab} = 2^{−K/p}, where K is the sum of the labels k on the path.

**(T)** *For given a, n and K ≥ 0 there are either 0 or 2^K descendants b of a, n generations below, with W_{ab} = 2^{−K/p}.* Indeed K is a sum
of a subset of {2^i, 2^{i+1}, …, 2^{i+n−1}}; it determines the subset, hence every label k_1,…,k_n, and there are then
2^{k_1}⋯2^{k_n} = 2^K choices of the j's. Consequently, since p < 2,

(1.1)  Σ_b W_{ab}² ≤ Σ_{K≥0} 2^{K(1−2/p)} =: C₂² < ∞  for all a and n; and Σ_b W_{ab}^p = #{K that occur} = 2^n.

**Algebra.** M = *_{a∈I} L^∞(𝕋), τ the free product trace, λ_a the embedding of the a-th copy, E_a : L^r(M) → L^r(𝕋) the conditional
expectation onto the a-th copy (composed with λ_a^{−1}). ∫ is normalized Lebesgue measure on 𝕋; g° := g − ∫g. By freeness the spaces
λ_a(L²₀(𝕋)), a ∈ I, are mutually orthogonal in L²(M) and orthogonal to 1. For x in L²(M) put

P₀x = τ(x)1,  P₁x = Σ_a λ_a((E_a x)°),

the orthogonal projections onto ℂ1 and onto the closed span V₂ of all λ_a(L²₀(𝕋)). Put

Qx = Σ_a Σ_{b child of a} W_{ab} λ_b((E_a x)°),  so that  Q^n x = Σ_a Σ_{b, n generations below a} W_{ab} λ_b((E_a x)°)  (n ≥ 1).

By (1.1) and orthogonality (different a have disjoint sets of descendants)

(1.2)  ‖Q^n x‖₂ ≤ C₂‖x‖₂ for all n ≥ 0 and x ∈ L²(M) (C₂ ≥ 1).

Moreover Q = QP₁ = P₁Q and QP₀ = P₀Q = 0.

**Rotation.** (U_t)_{t∈ℝ} is the free product of the rotations: the trace preserving automorphism group of M with U_tλ_a(g) = λ_a(g(·+t)),
𝕋 = ℝ/2πℤ. It is a positive isometric C₀-group on L^r(M), 1 ≤ r < ∞, and commutes with P₀, P₁, Q.

## 2. Three inequalities for free sums

**Lemma 1.** For a finite family g_a ∈ L^∞(𝕋) with ∫g_a = 0: ‖Σλ_a(g_a)‖_∞ ≤ max‖g_a‖_∞ + 2(Σ‖g_a‖₂²)^{1/2}.

*Proof (Voiculescu's argument).* M acts on the free product Hilbert space H = ℂΩ ⊕ ⊕ H₀(a₁)⊗…⊗H₀(a_n) (a_i ≠ a_{i+1}). Let p_a be the projection
onto the words starting in H₀(a). On (1−p_a)H, λ_a(g)ξ = (g·1)⊗ξ for ∫g = 0, a vector of p_aH. Hence (1−p_a)λ_a(g_a)(1−p_a) = 0, and with
x_a = λ_a(g_a): Σx_a = Σp_a x_a p_a + Σp_a x_a(1−p_a) + Σ(1−p_a)x_a p_a. The p_a are mutually orthogonal, so the first sum has norm ≤ max‖g_a‖_∞. For the
second, S*S = Σ(1−p_a)x_a* p_a x_a(1−p_a) = Σ‖g_a‖₂²(1−p_a), of norm ≤ Σ‖g_a‖₂². The third is the adjoint of a sum of the second type. ∎

**Lemma 2.** ‖P₁x‖_r ≤ 4‖x‖_r for x ∈ L²∩L^r, 1 ≤ r ≤ ∞.

*Proof.* For x ∈ M and finite J ⊂ I, Lemma 1 and Σ_a‖(E_ax)°‖₂² ≤ ‖x‖₂² give ‖Σ_{a∈J}λ_a((E_ax)°)‖_∞ ≤ 2‖x‖_∞ + 2‖x‖₂ ≤ 4‖x‖_∞; let J ↑ I (weak* limit).
P₁ is symmetric for the trace duality, so the bound holds for r = 1; interpolate. ∎

**Lemma 3.** (a) For finite families, ‖Σλ_a(u_a°)‖_p ≤ 2(Σ‖u_a‖_p^p)^{1/p}, and ‖Σλ_a(v_a°)‖_p ≤ (Σ‖v_a‖₂²)^{1/2}.
(b) For q > 2: ‖Σλ_a(h_a°)‖_q ≤ C_q max{(Σ‖h_a‖_q^q)^{1/q}, (Σ‖h_a‖₂²)^{1/2}}.

*Proof.* (a) The map (u_a) ↦ Σλ_a(u_a°) has norm ≤ 2 from ℓ¹(L¹) to L¹(M) and ≤ 1 from ℓ²(L²) to L²(M); interpolate. The second claim is orthogonality
and ‖·‖_p ≤ ‖·‖₂. (b) Let the maximum be 1 and X = Σλ_a(h_a°). For s ≥ 1 split h_a = h_a1_{|h_a|≤s} + h_a1_{|h_a|>s}, and X = X′ + X″ accordingly. By
Lemma 1, ‖X′‖_∞ ≤ 2s + 2 ≤ 4s, and ‖X″‖₂² ≤ Σ∫_{|h_a|>s}|h_a|². Since τ(1_{(5s,∞)}(|X|)) ≤ τ(1_{(4s,∞)}(|X′|)) + τ(1_{(s,∞)}(|X″|)), we get
τ(1_{(5s,∞)}(|X|)) ≤ s^{−2}Σ∫_{|h_a|>s}|h_a|² for s ≥ 1. Thus
‖X‖_q^q = 5^q∫₀^∞ q s^{q−1}τ(1_{(5s,∞)}(|X|))ds ≤ 5^q(1 + qΣ∫|h_a|²∫₁^{|h_a|∨1}s^{q−3}ds) ≤ 5^q(1 + q/(q−2)). ∎

Let ψ(s) = min(s², s^p) for s ≥ 0 (so ψ(s) = s² for s ≤ 1, and s^p for s ≥ 1).

**Lemma 4.** If x ∈ L²(M), ‖x‖_p ≤ 1 and g_a = (E_ax)°, then Σ_a∫ψ(|g_a|) ≤ C.

*Proof.* Let J ⊂ I be finite, Ψ = Σ_{a∈J}∫ψ(|g_a|) < ∞. Let h_a = sgn(g_a)‾·min(|g_a|, |g_a|^{p−1}). Then g_ah_a = ψ(|g_a|),
|h_a|² = min(|g_a|², |g_a|^{2p−2}) ≤ ψ(|g_a|) as 2p−2 ≤ p, and |h_a|^q = min(|g_a|^q, |g_a|^p) ≤ ψ(|g_a|) as q ≥ 2. By Hölder and Lemma 3(b),
Ψ = Σ_J∫g_ah_a = τ(x·Σ_Jλ_a(h_a°)) ≤ C max(Ψ^{1/q}, Ψ^{1/2}), so Ψ ≤ C. ∎

## 3. The operator Q

**Proposition 5.** (a) Q extends to a bounded operator on L^p(M).
(b) There is C₃ = C₃(p) such that for all n ≥ 1 and all x ∈ L^p(M), x ≥ 0: Q^n x ≥ −C₃‖x‖_p·1.
(c) There is c > 0 depending on p only such that for every n there is x ≠ 0 in λ_∅(L^∞₀(𝕋)) with ‖Q^n x‖_p ≥ c2^{n/p}‖x‖_p.

*Proof.* By density of L²(M) in L^p(M) and of L²(M)_+ in L^p(M)_+, and closedness of the positive cone, in (a) and (b) we may take x ∈ L²(M) with ‖x‖_p = 1. Then
the series for Q^n x converges in L²; it suffices to bound the partial sums over a ∈ J, J finite, uniformly in J. Let g_a = (E_ax)°. For fixed a, K let b run over the
descendants with W_{ab} = 2^{−K/p}; there are at most 2^K of them by (T).

(a) n = 1. For each pair (a,b) split g_a = g_a1_{|g_a|>2^{K/p}} + g_a1_{|g_a|≤2^{K/p}}, K = K(a,b), and use Lemma 3(a) for the two parts. The p-th power of the first bound is at most
2^pΣ_aΣ_b W_{ab}^p∫_{|g_a|>2^{K/p}}|g_a|^p ≤ 2^p·2·Σ_a∫_{|g_a|>1}|g_a|^p, since at most two values of K occur, 2^K·W_{ab}^p = 1, and 2^{K/p} ≥ 1. The square of the second is at most
Σ_aΣ_K2^{K−2K/p}∫_{|g_a|≤2^{K/p}}|g_a|². For s ≥ 0,

(3.1)  Σ_{K≥0, 2^{K/p}≥s} 2^{−K(2/p−1)} ≤ C min(1, s^{−(2−p)}),

so this is ≤ CΣ_a∫min(|g_a|²,|g_a|^p) = CΣ_a∫ψ(|g_a|). Lemma 4 finishes (a).

(b) Now x ≥ 0, so E_ax ≥ 0 and g_a ≥ −τ(x) ≥ −‖x‖_p = −1. For each pair (a,b) write, since ∫g_a = 0,

g_a = (g_a1_{g_a≤2^{K/p}})° + g_a1_{g_a>2^{K/p}} − ∫g_a1_{g_a>2^{K/p}},

multiply by W_{ab}, apply λ_b and sum over a ∈ J and b. This gives Y₁ + Y₂ − r·1 with Y₂ ≥ 0 and

r = Σ_aΣ_bW_{ab}∫_{g_a>2^{K/p}}g_a ≤ Σ_a∫_{g_a>1}g_a·Σ_{K≥0, 2^{K/p}<g_a}2^{K(1−1/p)} ≤ CΣ_a∫_{g_a>1}g_a·g_a^{p−1} ≤ CΣ_a∫ψ(|g_a|) ≤ C.

In Y₁ the functions satisfy |g_a1_{g_a≤2^{K/p}}| ≤ 2^{K/p} (because −1 ≤ g_a and 2^{K/p} ≥ 1), so by Lemma 1 (the b's are distinct for distinct pairs)

‖Y₁‖_∞ ≤ max 2·2^{−K/p}2^{K/p} + 2(Σ_aΣ_K2^{K−2K/p}∫_{|g_a|≤2^{K/p}}|g_a|²)^{1/2} ≤ 2 + C(Σ_a∫ψ(|g_a|))^{1/2} ≤ C

by (3.1) and Lemma 4. Hence the partial sum is ≥ −C·1, with C independent of J, n, x.

(c) Fix n. Let A ⊂ 𝕋 have measure ε and x = λ_∅(1_A°), so 0 < ‖x‖_p ≤ 2ε^{1/p}. Here a = ∅ is the only node contributing to Q^n x. Let e_b = λ_b(1_A) for b ∈ I_n, W_b = W_{∅b}. By (1.1) ΣW_b^p = 2^n.
Put y = ΣW_b^{p−1}e_b. Since τ(e_b°e_{b′}) = 0 for b ≠ b′ and τ(e_b°e_b) = ε − ε², we get τ(Q^n x·y) = ΣW_b^p(ε−ε²) = 2^nε(1−ε). By Lemma 3(b), as (p−1)q = p,

‖y‖_q ≤ C(2^nε)^{1/q} + C(ΣW_b^{2p−2})^{1/2}ε^{1/2} + εΣW_b^{p−1}.

For fixed n and ε → 0 the last two terms are o(ε^{1/q}) because q > 2. So for ε small ‖y‖_q ≤ C(2^nε)^{1/q}, and ‖Q^n x‖_p ≥ c(2^nε)^{1−1/q} = c(2^nε)^{1/p} ≥ (c/2)2^{n/p}‖x‖_p. ∎

## 4. The semigroup

Fix c with 1 < c < 2^{1/p}. On L^p(M) define

**T(t) = P₀ + e^{−ct}U_te^{tQ}(1 − P₀), t ≥ 0.**

All operators commute, Q is bounded, P₀Q = QP₀ = 0; so T is a C₀-semigroup. With D the generator of (U_t), its generator is A = D − c(1−P₀) + Q, D(A) = D(D).

**Step 1: T is individually eventually positive.** Let x ≥ 0, x ≠ 0. Since U_tP₀ = P₀,

T(t)x = τ(x)(1 − e^{−ct})1 + e^{−ct}U_tx + e^{−ct}Σ_{n≥1}(t^n/n!)U_tQ^n x.

U_t is positive and U_t1 = 1, so by Proposition 5(b) T(t)x ≥ [τ(x)(1 − e^{−ct}) − C₃‖x‖_pe^{−ct}(e^t − 1)]·1. As τ(x) > 0 and c > 1, this is ≥ 0 for all large t.

**Step 2: s(A) = 0.** A1 = 0, so 0 ∈ σ(A). Let Re λ > 1 − c, λ ≠ 0; we show λ ∈ ρ(A). (Note 1 − c < 0.) A leaves ℂ1 and X₀ = ker P₀ invariant and is 0 on ℂ1, so consider X₀. Let
ζ = λ + c, Re ζ > 1; on X₀, λ − A = ζ − D − Q. Let G = (ζ−D)^{−1} = ∫₀^∞e^{−ζt}U_tdt, which commutes with Q and P₁, with ‖G‖ ≤ 1/Re ζ on L^p and on L².

*Claim: GP₁ maps L^p(M) boundedly into L²(M).* Let x ∈ L²(M) and let y = Σλ_a(h_a) be a finite sum, h_a ∈ L²₀(𝕋). In the bilinear pairing, τ(GP₁x·y) = τ(x·Σλ_a(h̃_a)) with
h̃_a = ∫₀^∞e^{−ζt}h_a(·−t)dt. Here ∫h̃_a = 0 and ‖h̃_a‖_∞ ≤ C_ζ‖h_a‖₁ ≤ C_ζ‖h_a‖₂ (sum over the periods of t). By Lemma 1
‖Σλ_a(h̃_a)‖_∞ ≤ 3C_ζ(Σ‖h_a‖₂²)^{1/2}. So |τ(GP₁x·y)| ≤ 3C_ζ‖x‖₁‖y‖₂. As GP₁x ∈ V₂, ‖GP₁x‖₂ ≤ 3C_ζ‖x‖₁ ≤ 3C_ζ‖x‖_p; extend by density.

For n ≥ 1, G^nQ^n = Q^nG^{n−1}(GP₁) by commutation and Q = QP₁. With (1.2) and ‖·‖_p ≤ ‖·‖₂, ‖G^nQ^n‖_{L^p→L^p} ≤ C₂(Re ζ)^{−(n−1)}·3C_ζ. Since Re ζ > 1, Σ_nG^nQ^n converges and is the inverse of
1 − GQ on X₀. Now ζ − D − Q = (ζ−D)(1−GQ) on D(D)∩X₀, and (1−GQ)^{−1} maps D(D)∩X₀ onto itself (if z − GQz ∈ D(D) then z ∈ D(D)). So λ − A is invertible on X₀. Hence σ(A) ⊂ {0} ∪ {Re λ ≤ 1−c} and s(A) = 0.

**Step 3: ω₀(A) ≥ 2^{1/p} − c > 0.** For n ≥ 0 let 𝔼_n be the trace preserving conditional expectation onto the algebra generated by λ_b(L^∞(𝕋)), b ∈ I_n. It is contractive on L^p, is the identity on λ_b(L^p(𝕋)) for b ∈ I_n and vanishes on
λ_b(L^p₀(𝕋)) for b ∉ I_n. Take x from Proposition 5(c). U_tQ^mx is a sum of elements λ_b(g), b ∈ I_m, ∫g = 0. So 𝔼_nT(t)x = e^{−ct}(t^n/n!)U_tQ^nx, and
‖T(t)‖ ≥ c₀e^{−ct}(t2^{1/p})^n/n! for every n, c₀ > 0 depending only on p. With n = ⌊t2^{1/p}⌋ and Stirling's formula, ‖T(t)‖ ≥ c₁(1+t)^{−1/2}e^{(2^{1/p}−c)t}. ∎

**Arbitrarily large gap.** Replace Q by κQ and take κ < c < κ2^{1/p}. Steps 1–3 hold with e^{κt} in place of e^t and the half plane Re λ > κ−c, giving s(A) = 0 and ω₀(A) ≥ κ2^{1/p} − c. For
fixed ratio c/κ this tends to ∞ with κ. This proves the Theorem. M is a II₁ factor because L^∞(𝕋) ≅ L(ℤ), so M ≅ L(F_∞). ∎

## 5. Consistency checks

- **p = 2.** Σ2^{K(1−2/p)} diverges, so (1.1) and (3.1) fail. This agrees with the positive answer for p = 2.
- **p = 1.** In (b), Σ_{K: 2^K<g}2^{K(1−1/p)} is then log g and is not bounded by g^{p−1} = 1: the lower bound fails, in agreement with the positive answer for p = 1.
- **Commutative case.** Lemma 1 has no commutative analogue (independent sums are not bounded this way), so Arnold's theorem is not contradicted.
- **Positive semigroups.** By arXiv:2609.09339 the semigroup T cannot be positive. This is consistent: the positivity time that Step 1 gives depends on ‖x‖_p/τ(x), which is unbounded over x ≥ 0 (for the peaks x = λ_∅(1_A) it is ε^{1/p−1}).
- **Numerics.** `check_random_matrix.py` (floating point, a plausibility check only, not used in the proof) replaces free copies by independent random unitary conjugates. For p = 1.4 (2^{1/p} = 1.64) and narrow peaks
  in dimension 1200 it finds ‖Q^n x‖_p/‖x‖_p ≈ 1.04, 1.74, 2.97, 4.95 for n = 0,1,2,3, with smallest eigenvalue ≥ −2.4 for these; over all tested x ≥ 0 the smallest eigenvalue of Q^n x/‖x‖_p stayed above −4.4.
  Run: `python check_random_matrix.py` (numpy, about ten minutes on one core, 1 GB).

## 6. What is open

- 2 < p < ∞. The adjoint semigroup does not help: Q* does not satisfy a lower bound of the type 5(b) on L^q (sketch in ../t-oper/STATUS.md).
- Hyperfinite M, or L^p of the compact operators (Schatten classes). The proof uses exact freeness.

## 7. Literature search (25 December 2026)

arXiv listings for "eventually positive" together with "von Neumann", "noncommutative", "non-commutative" (no hits), all recent "eventually positive semigroup" titles, and web searches including zenodo.org, hexagonmath.org and
preprints.org. The closest works are the two preprints of August and September 2026 quoted in section 0; neither treats the combination asked for in Problem 19. Subscription databases were not consulted.

## Remarks added after the review

An independent AI referee rederived every step and found **no error; no repair is needed**
([report](../evpos-noncomm-review/REPORT.md)): the construction answers Problem 19 of arXiv:2410.00416 (v2)
negatively for every 1 < p < 2, and 2 < p < ∞ stays open. This is not human peer review. The optional additions
below have not been carried out in the text above.

1. **Exact growth bound.** The proof of Proposition 5(a) also gives ‖Qⁿ‖ ≤ C·2^{n/p}, so ω₀(A) = 2^{1/p} − c
   exactly; state it.
2. **Consistency with the positive theorems.** The referee gives a direct proof that T(t) is not positive for any
   t > 0 (so there is no conflict with Coine–Laforge–Ricard, Theorem 3.11). With independent commuting copies in
   place of free ones everything survives except Proposition 5(b): there T(t)λ_∅(1_A) is unbounded below for every
   t > 0, so there is no conflict with Arnold's Theorem 1.1. The last step of Arnold's proof, a lattice supremum, is
   false for free projections; the report has an explicit example. Both arguments should be added.
3. **The definition is met as posed.** Only the negative part of T(t)x is bounded by a multiple of 1, growing like
   e^t against e^{ct}; no L^∞ bound is needed; the positivity time is finite but unbounded over the cone.
4. **Excluded exponents.** p = 1: Proposition 5(b) fails by a g log g term. p = 2: the L² bounds fail. p > 2: Q is
   unbounded (say so). That p = 1, 2 are positive is the source's assertion that the commutative proofs "can be
   adapted"; it is not used and was not checked.
5. **Checked in detail.** Proposition 5(b) (exponents in Lemma 4, truncation, both geometric series, limits; the
   constant does not depend on n because each K occurs at most once per (a, n)); Step 2 (GP₁ maps L¹ → L²; the
   Neumann series is estimated on L²; no spectral mapping is used); C₀-property, domain and spectrum; the free
   inequalities (proved in the text, right direction, constants depending only on p).
6. **Computation by the referee** (floating point, plausibility only; free sums from R-transforms, peaks at the
   root only): ‖Qⁿx‖_p/‖x‖_p matches 2^{n/p} to about four digits for n ≤ 4; the bottom of the spectrum stabilises
   near −10.0, −7.06, −6.78, −8.57 for p = 1.2, 1.4, 1.5, 1.8, against about −1.5·10²⁶ at n = 8 with commuting copies.
7. **Papers to cite:** Prajapati–Sinha–Srivastava (2019, doi:10.7153/oam-2019-13-64), Groh (arXiv:2601.05025),
   Dobrick (arXiv:2609.00425). None conflicts with the result.
8. **Not checked:** the proofs in the cited papers (Arnold's was read in full but not verified line by line);
   MathSciNet. No earlier answer was found in arXiv, zbMATH Open, Crossref, OpenAlex or the web.
