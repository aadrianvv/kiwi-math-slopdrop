# Referee report: limiting law of the uniform local time ratio along lines of the Brownian sheet

*AI-generated review of an AI-generated draft. Neither has been read by a human expert.*

Text reviewed: `research/opus-research/sheet-line-ratio-limit/PROOF.md` (as of 25 December 2026), judged on its own. Its notation is used:
ℓ_u=L⁰₁(W_u), Λ=log(1/x), Δ=(xΛ)^{1/2}, h(x)=sup_{u∈[1,T]}|L^x₁(W_u)/ℓ_u−1|, ζ=sup_u(uℓ_u)^{−1/2}.

## Verdict

| Claim | Verdict |
|---|---|
| Theorem A, upper bound (limsup h(x)/Δ ≤ 4ζ a.s.) | correct |
| Theorem A, lower bound (liminf h(x)/Δ ≥ 4ζ a.s.) | correct |
| Theorem B, convergence in law in C(ℝ) to 2√2 ζ\|a\|^{1/2} | correct |
| Problem (4) answered as posed | yes; see the reservation about the word "nontrivial" in point 4 |

I rederived every step, looking for an error, and found none; no repair is needed. The remarks at the end are cosmetic. This is a hand check with small
numerical sanity tests, not a formal verification. A human expert should still read Lemma 4.2 and Section 4, Step 1.

## 1. Lemma 4.2 (variance of the conditional density): correct

- E𝒳²=E_P[DD'] with Z̃' a conditionally independent copy. Since (1_S+1_{S'})²=1_S+1_{S'}+2·1_{S∩S'}, completing the square leaves exp(sλ²|S∩S'|), with
  coefficient 1 and one factor s, and w gets drift sλ(1_S+1_{S'}). Right.
- O+O'≤Cx(1+sλ(O+O')): the Itô computation of Lemma 2.1 holds for X=w+Z̃ with the joint drift for any finite A. O+O'≤2 a priori and λx→0, so O+O'≤Cx.
- U=w+(Z̃+Z̃')/2=(X+X')/2 and Y=Z̃−Z̃' have rates s+τ/2 and 2τ and independent Brownian parts; Y has no drift. On S∩S', U∈(0,x] and |Y|<x.
- Potential: Δu_φ=−2πφ, so Itô gives πmE∫φ(ξ) ≤ E[u_φ(start)−u_φ(end)]+sup|∇u_φ|·E∫b. On the 4x×4R₁ rectangle, sup|∇u_φ|≤Cx(1+log(R₁/x))≤CxΛ and
  u_φ≤CxR₁Λ. The term −u_φ(ξ₁)≤CxR₁(1+|ξ₁−ξ_{t'}|) is right because the start lies in the bounded support. The drift is large pointwise, but only E∫b≤Cλx enters.
- Sizes: sλ²·xR₁Λ≤CΛ²x^{η/2} and sλ²·x²λΛ≤CΛ^{5/2}x^{1/2}, both within the stated bound. Khasminskii's lemma gives E𝒳²≤(1−x^c)^{−1}, so Var≤2x^c.
- Numerical check, script part (b): quadrature of the exact Gaussian density gives E_P|S∩S'|/(xR₁Λ) bounded and slowly decreasing (0.147, 0.104, 0.082 for η=0.1 and
  0.207, 0.167, 0.145 for η=0.5, at x=10⁻², 10⁻³, 10⁻⁴). So the order is right, apart from the drift, which the proof handles.
  For η=0.1 the lemma is purely asymptotic: E|S∩S'|/E|S| is still 0.42 at x=10⁻⁴.

## 2. Section 4, Step 1 (Q(G^c∩𝒲)≤Cx^c): correct

- Girsanov: λ∫1_S dw tilts only w, with drift sλ1_S. Z̃ is orthogonal to w, so it stays a Brownian motion of rate τ independent of B^w. ED=1 because λ is bounded for fixed x.
- O≤Cx, so E[V₁−V_t|𝒢_t]≤Csλx=CΔ. Both X and w satisfy setting (S), and Lemma 2.2 applies to both.
- ℓ_u against ℓ_s under Q: subtracting Tanaka's formulas gives five terms. The worst is ∫(sgn X−sgn w)dB^w, of size z₀^{1/2}x^{−γ} with exponent
  (1−η/2−γ)/2−γ>0.473. The claimed x^{0.4} holds, and x^{1/4} is more than enough.
- −N=2∫1_S d(B^w+Z̃)+2sλ|S| with 2sλ|S|=2sa₀ℓ_sΔ+o(Δ), because λx=a₀Δ and the error is λx^{5/4}. On 𝒲 the martingale part has bracket ≤CKx, and Δ²/x=Λ gives failure
  probability x^{ε²/(CK)}.
- log D=λ∫1_S dB^w+½sλ²|S| (the plus sign is right under Q). Its mean part is ≤(2−4η)Λ+o(Λ), and the fluctuation has bracket ≤CΛ, so it exceeds ηΛ/2 with probability x^c only.
- These two Gaussian failures are only polynomially small. The text claims only Cx^c and uses only that.

## 3. From x_k=k^{−m₀} to all x: correct

- x_k−x_{k+1}≤Cx_k^{1+1/m₀}, and Hölder continuity in x of order γ₁<½ with (1+1/m₀)γ₁>½ gives an error o(Δ). This works for **every** m₀.
- Hence for each m₀ separately, limsup and liminf of h/Δ as x→0 equal those along that sequence. Letting m₀ depend on the data is therefore harmless: for each of
  countably many data sets one picks an m₀, gets a bound on the full limsup or liminf, and intersects countably many almost sure events.
- The exponent c depends on (η,ε₁,M) or (a₀,ε,η,K,u₀,κ₀) and T, never on m₀, so the choice m₀>1/c is not circular.

## 4. The source, and whether the problem is answered

I read the Numdam PDF. Pages 23–24, §5(4), after "(4.16)" (for each a∈ℝ, sup_{u∈[1,2]}|L^a_t(W_u)/L⁰_t(W_u)−1|→0 a.s. as t→∞):

> "(4) In the context of Eq. (4.16), consider the process a → R_t(a), which is defined by a → sup_{u∈[1,2]} |L^a_t(W_u)/L⁰_t(W_u) − 1|. Is there a normalization
> α₁ ≤ α₂ ≤ ⋯ ≤ α_n → ∞ such that a → α_n R_n(a) has a nontrivial limiting law as n → ∞? For some related works, see [1,3,22]."

- The text quotes this correctly but omits the last sentence, which should be added. [1] is Csáki–Csörgő–Földes–Révész 1989, [3] Csáki–Földes 1987, [22] Yor 1983. u ranges over [1,2]; no
  range is given for a (4.16 has a∈ℝ). The question is about the **process** in a and about convergence **in law**. Only R_t(a)→0 is stated as known. No rate or candidate limit is offered.
- The authors' L is the occupation density (their Tanaka formula has the factor u in front of L), as in the text. The constant would change otherwise.
- **Is the limit "nontrivial"?** Yes in the literal sense: the limit law in C(ℝ) is neither zero, nor infinite, nor deterministic, since ζ is a finite, unbounded random variable.
  The normalisation is deterministic, increasing after finitely many terms, and tends to ∞. So the question as worded is answered, positively.
- **Reservation, to be stated wherever the result is advertised.** All the randomness in a is lost: the limit is a fixed function |a|^{1/2} times one random variable. The authors cite
  Yor's theorem, whose limit is a genuine Gaussian field in a, so they may have hoped for a richer process at scale n^{1/4}. At that scale R_n(a) tends to ∞ in probability for a≠0. By
  convergence of types no other normalisation without centring gives a different limit. So the degenerate shape is a fact about the problem, not a weakness of the proof. A centred limit
  theorem (second-order fluctuations) would be a different question; the text rightly says it does not treat it.

## 5. Scaling: correct

- L^a_t(W_u)=t^{1/2}L^{at^{−1/2}}₁(W^{(t)}_u) (checked by the occupation formula), so R_t(·) and h(·t^{−1/2}) have the same law on C(ℝ).
- With x=|a|t^{−1/2}, log(1/x)=½log t−log|a|, so t^{1/4}(log t)^{−1/2}h=(|a|(½−log|a|/log t))^{1/2}(4ζ+o(1)). The ½ under the root turns 4 into 2√2, and x^{1/2} gives |a|^{1/2}.
- Uniformity on |a|≤A: |a|·|log|a|| is bounded there and o(1) depends only on x≤At^{−1/2}. At a=0 both sides vanish. Fine.
- What survives is convergence in law, because the sheet W^{(t)} changes with t. The text claims no more than that.
- n^{1/4}(log n)^{−1/2} increases for n>e², so for n≥8 as stated. It is undefined at n=1 (log 1=0), so α₁ must be redefined, which the text allows.

## 6. The constant, by a second route

For W_u=√u·B, L^x(W_u)=u^{−1/2}L^{x/√u}(B). Ray–Knight gives, for B, variance ≈4yL⁰(B) at level y. With y=x/√u and L⁰(B)=√u·ℓ_u this is
u^{−1}·4(x/√u)·√u ℓ_u=4xℓ_u/u. The factor 1/u is thus confirmed, and it agrees with the bracket 4u·xℓ_u of N divided by u². The pattern on a strip of width x is refreshed when
W_{u'}−W_u is of size x, that is |u'−u|~x². So there are about x^{−2} trials and the maximum is (2·2Λ·4xℓ_u/u)^{1/2}=4Δ(ℓ_u/u)^{1/2}. Dividing by ℓ_u gives 4(uℓ_u)^{−1/2}.
The supremum over u then selects the line with the smallest uℓ_u. The constant agrees.

## 7. Upper bound: correct

- N is, for fixed u, the terminal value of a martingale **in t** with bracket 4u∫1{0<W_u≤x}dt≤4ux(ℓ_u+x^{1/4}) w.o.p. In the exponential inequality y²/(2v)=(2+3η)Λ exactly.
- There are x^{−2−η} lines, each with failure probability 2x^{2+3η} plus a faster term, so the union is O(x^{2η}). The bins in ℓ_u are finite in number (ℓ_u≤M).
- Interpolation: Hölder continuity in u of any order γ₂<¼ over a mesh x^{2+η} costs x^{(2+η)γ₂}=o(Δ). Lemma 2.3 holds: the exponents p/2 in y and p/4 in u are right.
- As η, ε₁→0 and M→∞ the bound tends to 4 sup_u(uℓ_u)^{−1/2}, because inf ℓ_u>0 makes the convergence uniform in u.
- **inf_u ℓ_u>0.** The source's Theorem 3.3 reads: for γ∈(0,½) and small h, P(inf_{1≤u≤2}L⁰₁(W_u)≤h)≤exp(−γ log(1/h)/log log(1/h)). This tends to 0, so the citation is right, and
  scaling in u extends it to [1,T].
- *This input can be made self-contained*, so the theorem need not rest on the source. Fix κ>0 and let E_δ={min_{u∈[1,1+κ]}L⁰_δ(W_u)=0}. E_δ grows as δ↓0, and P(E_δ)=P(E₁)
  by scaling in t. The union ∪E_δ belongs to the germ σ-field at t=0 of the C[1,1+κ]-valued Brownian motion t↦W(·,t), so P(E₁)∈{0,1} by Blumenthal's law. For small κ, P(E₁)<1,
  since ℓ₁>0 a.s. and u↦ℓ_u is continuous (Lemma 2.3, which does not use inf ℓ_u>0). So P(E₁)=0, and scaling in u covers [1,T] by finitely many such intervals.

## 8. Lower bound: correct

- *Number of blocks against cost.* There are n~x^{−(2−η)} blocks, each succeeding with quenched probability ≥½x^{2−3η}, so the failure probability is exp(−cx^{−2η}). The cost ½sa₀²ℓ_s<2 at the optimum
  gives a₀=2(uℓ_u)^{−1/2} and a relative deviation 2a₀, matching the upper bound.
- *Buffer.* G_j depends on (W_{s_j},Z̃), and Z̃ is independent of ℱ_{s_j}, so P(G|w)=P(G|ℱ_{s_j}); G_j∈ℱ_{s_{j+1}}. Markov's inequality on the number of bad blocks and the supermartingale are right.
  On Ω* all 𝒲_j hold, so fewer than n/2 bad blocks leave at least n/2 good ones.
- *Quenched step.* Q(G^c∩𝒲)=E_P[1_𝒲E_P(D1_{G^c}|w)] uses 𝒲∈σ(w), which is true. Then E_P(D1_G|w)≥¾−¼, and D≤x^{−(2−3η)} on G gives p.
- *Random maximiser.* No measurable selection is needed: 4.1 is applied for countably many rational data, and ω is assigned to a data set afterwards. A maximiser at u*=1 or T
  only needs an interval nearby, by continuity of ℓ.
- *Final step.* Division by u, s/u→1, ε/u≤ε and 2x=o(Δ) give (2a₀ℓ_s−3ε)Δ.
- x→0− follows from W→−W, which preserves ℓ_u and hence ζ.

## 9. Numerics (floating point, sanity only)

`python check_heuristics.py` (about two minutes, one core; outputs below are from my run).

- (a) One Brownian motion, simple random walk with 10⁵ steps, 3000 paths in total: the variance of (L^x−L⁰)/(4xL⁰)^{1/2} is 1.09 at x=0.032 and 1.00 at x=0.095 (expected 1 as x→0). Conditioning on
  L⁰₁ large at the fixed time 1 lowers it at finite x (0.87 and 0.59 for L⁰>0.8), an effect that shrinks with x.
- (b) See point 1.
- (c) Discretised sheet, line spacing x²/2: the supremum of |L^x−ℓ_u|(u/ℓ_u)^{1/2}/Δ over lines with ℓ_u≥0.3 has median 2.98, 3.91, 3.84 at x=0.1, 0.05, 0.025 (40, 16, 6 sheets; limit 4).
  The spread is large (2.4 to 5.0 at x=0.025). This fits the constant 4 but does not test it: corrections are of order log log/log and the samples are small.

## 10. Literature

No earlier answer found.

- Works citing the source: OpenAlex lists five (Dissipation in parabolic SPDEs; Recurrent lines in two-parameter stable sheets; In memoriam Pál Révész; Level crossings of a two-parameter random walk;
  Zeros of a two-parameter random walk). Semantic Scholar adds a publication list and "Local times of additive Lévy processes". Judged by title only, none treats R_t(a).
- Khoshnevisan's survey arXiv:math/0510518: its six open problems concern slices, double points, projections and SPDEs, not this question (searched in the full text).
- Yor 1983 (Numdam, introduction and Theorem 1.1 read): for one Brownian motion, (β_t, L⁰_t, (√λ/2)(L^{a/λ}_t−L⁰_t)) converges in law, as λ→∞, to (β_t, L⁰_t, B(L⁰_t,a)) with B a Brownian sheet
  independent of β. Its corollary is the large-time version. This is the one-line result: variance 4xL⁰, scale t^{1/4}, no logarithm. It does not treat a supremum over lines.
- Csáki–Csörgő–Földes–Révész 1989: abstract-level information only (strong approximation of L^a−L⁰ by a Wiener sheet run at an independent local time). It is a one-line result. Csáki–Földes 1987 not opened.
- zbMATH Open (three queries), arXiv (two), Crossref (including 2024 onwards), Zenodo ("Brownian sheet"), web search, and a web search limited to hexagonmath.org and zenodo.org: nothing on this problem.
  The nearest recent items are a Zenodo preprint on double times of slices and "Zeros of the Brownian sheet" (2025); both concern other questions.
- Not reached or not done: some OpenAlex keyword queries were rate limited; Lacey 1990 was not opened; MathSciNet and Google Scholar were not searched; hexagonmath.org was covered only through the web search.

## 11. Cosmetic remarks

1. Quote the last sentence of problem (4) and say plainly that the limit process has a deterministic shape.
2. Section 4, Step 1 uses the computation in the proof of Lemma 2.1 before A≤1 is known. That is legitimate because O≤1 is finite; one clause would help.
3. The mesh 𝒰 need not contain 1 or T; the interpolation covers a distance ≤x^{2+η} to the nearest mesh point.
4. The 0–1 argument in point 7 would remove the dependence on Theorem 3.3 of the source.

## 12. What I did not check

- The proof of Theorem 3.3 in the source (only its statement; point 7 gives an independent replacement).
- The standard theorems used (Tanaka, BDG, Kolmogorov, Girsanov, Khasminskii, joint continuity).
- The constant by a decisive simulation, which is out of reach.
- The companion note's proof. I read only the opening part of its referee report, after forming my view; nothing here depends on either.
