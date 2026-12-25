# The limiting law in the uniform ratio theorem for local times along lines of the Brownian sheet

*AI-generated research draft. It has not been peer reviewed and has not been read by a human expert.*

**Source question.** D. Khoshnevisan, P. Révész, Z. Shi, *On the explosion of the local times along lines of Brownian sheet*, Ann. Inst.
H. Poincaré Probab. Statist. 40 (2004), 1–24 ([Numdam PDF](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf)), §5, problem (4), pp. 23–24:

> "In the context of Eq. (4.16), consider the process a → R_t(a), which is defined by a → sup_{u∈[1,2]} | L^a_t(W_u)/L^0_t(W_u) − 1 |. Is there a
> normalization α₁ ≤ α₂ ≤ ⋯ ≤ α_n → ∞ such that a → α_n R_n(a) has a nontrivial limiting law as n → ∞?"

(Eq. (4.16) there: R_t(a) → 0 almost surely for each a.)

**Verdict: SOLVED, answer yes.** α_n = n^{1/4}(log n)^{−1/2} works, and the limit is 2√2 |a|^{1/2} sup_{u∈[1,2]} (u L⁰₁(W_u))^{−1/2}, in C(ℝ).
The limit process is the deterministic function |a|^{1/2} times one nondegenerate random variable. Not claimed: a rate of convergence, second-order
fluctuations around this limit, or an almost sure limit for R_n itself.

## 1. Statement

W is the standard two-parameter Brownian sheet, W_u=W(u,·) has variance rate u, and L^x_t(W_u) is the occupation density at x of W_u on [0,t], in its jointly
continuous version (as in the source). Fix T>1, ℓ_u=L⁰₁(W_u), and

  h(x)=sup_{u∈[1,T]}|L^x_1(W_u)/ℓ_u − 1|,  ζ=sup_{u∈[1,T]}(uℓ_u)^{−1/2}.

Almost surely inf_{u∈[1,T]}ℓ_u>0 (source, Theorem 3.3, for T=2, and scaling for general T), so h is finite and continuous, and 0<ζ<∞.

**Theorem A.** Almost surely, lim_{x→0} h(x) / (|x| log(1/|x|))^{1/2} = 4ζ.

**Theorem B.** Let R_t(a)=sup_{u∈[1,T]}|L^a_t(W_u)/L^0_t(W_u)−1|. As t→∞, t^{1/4}(log t)^{−1/2}R_t(·) converges in law, in C(ℝ) with locally uniform convergence, to
a ↦ 2√2 ζ|a|^{1/2}. With T=2 this answers the question. The sequence n^{1/4}(log n)^{−1/2} is increasing for n≥8 (change finitely many terms to make it monotone from n=1).

*A implies B.* For fixed t, W^{(t)}(u,r)=t^{−1/2}W(u,tr) is a Brownian sheet and L^a_t(W_u)=t^{1/2}L^{a t^{−1/2}}_1(W^{(t)}_u). So R_t(·) has the law of h(· t^{−1/2}) in C(ℝ).
By Theorem A, h(x)=(|x|log(1/|x|))^{1/2}(4ζ+o(1)) almost surely, so uniformly in |a|≤A

t^{1/4}(log t)^{−1/2}h(a t^{−1/2}) = ( |a|(½log t − log|a|)/log t )^{1/2}(4ζ+o(1)) → 2√2 ζ|a|^{1/2},

since |a||log|a|| is bounded on |a|≤A. Almost sure convergence in C(ℝ) of versions gives convergence in law. ∎

**The limit is nontrivial.** ζ<∞, and ζ≥ℓ_1^{−1/2}, where ℓ_1 has the law of |N(0,1)|; so ζ is unbounded and in particular not constant. By convergence of types, applied at a=1, any
other normalization with a limit that is not degenerate at 0 is asymptotically a constant multiple of this one.

**Heuristic.** For one line, L^x−L^0 is approximately Gaussian with variance 4xℓ_u/u. The local structure of W_u near its zeros at spatial scale x is refreshed when u moves by more than
x², so there are x^{−2+o(1)} nearly independent trials and the largest deviation is (2·2log(1/x)·4xℓ_u/u)^{1/2}=4(xlog(1/x)ℓ_u/u)^{1/2}. Dividing by ℓ_u gives 4(uℓ_u)^{−1/2}.

By symmetry (W→−W) and since the statement for x→0− is the same, only x→0+ is treated. **Notation.** Λ=log(1/x), Δ=(xΛ)^{1/2}, sgn(y)=1 for y>0 and −1 for y≤0, γ=1/1000.
"W.o.p." means with probability ≥1−C_q x^q for every q, uniformly in the parameters not explicitly fixed. C depends only on T and the fixed data, c>0 likewise.

## 2. Local time estimates

**Setting (S).** X_t=B_t+V_t, 0≤t≤1, on a filtered space (𝒢_t): B is a Brownian motion of rate m∈[1,2T], V_t=∫₀ᵗb, b≥0 bounded adapted, and E[V_1−V_t|𝒢_t]≤A≤1 for all t.

**Lemma 2.1.** In (S), for every interval J of length R≤1, E[∫_t¹1{X∈J}ds|𝒢_t]≤CR. So E(∫₀¹1{X∈J})^p≤p!(CR)^p and E V_1^p≤p!A^p.

*Proof.* Let F be convex, F''=1_J, F'=±R/2 off J. Itô's formula gives ½mE[∫_t¹1_J(X)|𝒢_t] ≤ (R/2)(E[|X_1−X_t||𝒢_t]+A) ≤ (R/2)(E|B_1−B_t|+2A). Iterate for moments. ∎

Tanaka's formula for the occupation density: mL^y_t=|X_t−y|−|y|−∫₀ᵗsgn(X−y)dB−∫₀ᵗsgn(X−y)b ds. (2.1)

**Lemma 2.2.** In (S) with A≤C_0Δ: w.o.p. sup_{|y|≤x}|L^y_1−L^0_1|≤x^{1/4}; and L^0_1 has all moments, bounded in terms of T. Consequently w.o.p.
|∫₀¹1{0<X_t≤x}dt − xL^0_1| ≤ x^{5/4}.

*Proof.* The martingales M^y=∫sgn(X−y)dB satisfy E sup_t|M^y_t−M^{y'}_t|^p≤C_p|y−y'|^{p/2} by BDG and Lemma 2.1. Kolmogorov's theorem gives E sup_{|y|≤x}|M^y_1−M^0_1|^p≤C_p x^{0.4p}.
The other terms of (2.1) change by at most 2x+2V_1, and V_1≤x^{0.4} w.o.p. The consequence is the occupation formula. ∎

**Lemma 2.3 (Hölder continuity).** Almost surely, for every γ₁<1/2 and γ₂<1/4 there is C_ω with |L^y_1(W_u)−L^{y'}_1(W_{u'})|≤C_ω(|y−y'|^{γ₁}+|u−u'|^{γ₂}) for |y|,|y'|≤1, u,u'∈[1,T].

*Proof.* In y: as above, with V=0. In u: for u'=u+σ, Z=W_{u'}−W_u is independent of X=W_u. Subtract the formulas (2.1), as in E|∫sgn(X+Z−y)dZ|^p≤C_pσ^{p/2} and
E|∫(sgn(X+Z−y)−sgn(X−y))dX|^p ≤ C_pE(∫1{|X−y|≤|Z_t|}dt)^{p/2}≤C_pσ^{p/4}, by Lemma 2.1 conditionally on ‖Z‖. So the p-th moment of the difference is ≤C_p(|y−y'|^{p/2}+σ^{p/4}); use Kolmogorov's theorem. ∎

**The increment.** For X=W_u put N=∫₀¹(sgn(X−x)−sgn X)dX=−2∫₀¹1{0<X≤x}dX. By (2.1) with b=0,

  u(L^x_1(W_u)−ℓ_u)=−N+ℛ, |ℛ|≤2x. (2.2)

**Reduction to a sequence.** Let x_k=k^{−m₀}, m₀≥1 an integer. Then x_k−x_{k+1}≤Cx_k^{1+1/m₀}. Choose γ₁<1/2 with (1+1/m₀)γ₁>1/2. By Lemma 2.3 and inf ℓ_u>0, |h(x)−h(x_k)|≤C_ω x_k^{(1+1/m₀)γ₁}=o(Δ(x_k)) for
x∈[x_{k+1},x_k], and Δ(x)/Δ(x_k)→1. So it is enough to prove the upper and the lower bound along x_k, for some m₀ that may depend on the auxiliary parameters below. Events of probability ≤Cx_k^{c} are
summable once m₀c>1.

## 3. Upper bound

Fix η∈(0,1/10), ε₁∈(0,1) and M>1. Let 𝒰=[1,T]∩x^{2+η}ℤ. For u∈𝒰 and μ∈{0,ε₁,2ε₁,…}∩[0,M] let

B(u,μ)={ℓ_u∈[μ,μ+ε₁), |N|≥y}, y²=8(2+3η)u(μ+2ε₁)xΛ.

N is the terminal value of a continuous martingale with bracket 4u∫1{0<W_u≤x}dt, which w.o.p. is ≤4ux(ℓ_u+x^{1/4}) (Lemma 2.2), hence ≤4ux(μ+2ε₁) on {ℓ_u<μ+ε₁} for small x. The exponential inequality
P(|N|≥y,⟨N⟩≤v)≤2e^{−y²/(2v)} gives P(B(u,μ))≤2x^{2+3η}+C_qx^q. There are ≤Cx^{−2−η} values of u and finitely many μ, so the union has probability ≤Cx^{2η}. With m₀>1/(2η), almost surely, for all large k, if sup_uℓ_u≤M,
then every u∈𝒰 satisfies

|L^x_1(W_u)−ℓ_u| ≤ (8(2+3η)(ℓ_u+2ε₁)/u)^{1/2}Δ+2x, x=x_k.

By Lemma 2.3 with (2+η)γ₂>1/2, both sides extend to all u∈[1,T] with an error o(Δ). Divide by ℓ_u:

limsup_k h(x_k)/Δ(x_k) ≤ (8(2+3η))^{1/2} sup_u((ℓ_u+2ε₁)/(uℓ_u²))^{1/2}.

Let η,ε₁↓0 and M↑∞ through sequences; since inf ℓ_u>0 the right side tends to 4ζ. (m₀ depends on η, which is allowed by the reduction.) ∎

## 4. Lower bound

Fix rational u₀, κ₀>0 with [u₀,u₀+κ₀]⊂[1,T], a₀>0, K>1, ε∈(0,1), η∈(0,1/10), and let

  Ω*={for all u∈[u₀,u₀+κ₀]: ½u a₀²ℓ_u≤2−4η, ℓ_u≤K}.

**Proposition 4.1.** Almost surely on Ω*, for all large k there is u∈[u₀,u₀+κ₀] with L^{x_k}_1(W_u)−ℓ_u ≥ (2a₀ inf_{[u₀,u₀+κ₀]}ℓ − 3ε)Δ(x_k), provided m₀ is large enough (depending on the data).

*4.1 implies the lower bound.* Given a good ω let u* maximise (uℓ_u)^{−1/2} and let ε₀>0. Take a rational a₀ slightly below 2(u*ℓ_{u*})^{−1/2}, so ½u*a₀²ℓ_{u*}<2. By continuity of u↦ℓ_u there are a rational interval near or around u*, and
η, K, with ω∈Ω*, such that (2a₀inf ℓ−3ε)/sup ℓ over the interval is ≥4(u*ℓ_{u*})^{−1/2}−ε₀ for ε small. So liminf h(x_k)/Δ(x_k)≥4ζ−ε₀. The data are countable. ∎

**Proof of 4.1.** Let x=x_k, τ=x^{2−η}, λ=a₀(Λ/x)^{1/2}; so λx=a₀Δ, λ²x=a₀²Λ. Let s_j=u₀+jτ, 0≤j≤n=⌊κ₀/τ⌋, and ℱ_s=σ(W_{s'}:s'≤s).

*Step 1: one block.* Let s=s_j, u=s_{j+1}, w=W_s, Z̃=W_u−W_s (independent, rates s and τ), X=w+Z̃=W_u, S={t:0<X_t≤x},

  D=exp(λ∫1_Sdw−½sλ²|S|), dQ=D dP.

The integrand is bounded and adapted to the filtration (𝒢_t) of (w,Z̃) in t. Under Q, w=B^w+V with V_t=sλ∫₀ᵗ1_S, and B^w, Z̃ are independent Brownian motions of rates s, τ.

Let O be the essential supremum over t of E_Q[|S∩[t,1]| | 𝒢_t]≤1. The proof of Lemma 2.1 gives O≤Cx(1+sλO). As λx→0, O≤Cx, and E_Q[V_1−V_t|𝒢_t]≤CΔ. So under Q both X and w satisfy (S) with A=CΔ.

*Under Q, |ℓ_u−ℓ_s|≤x^{1/4} w.o.p.* Subtract (2.1) at y=0 for X and w. With z₀=x^{1−η/2−γ}: w.o.p. ‖Z̃‖≤z₀, |∫sgn(X)dZ̃|≤z₀, V_1≤x^{1/2−γ}, (u−s)ℓ_u=τℓ_u≤x. The remaining term ∫(sgn X−sgn w)dB^w has, while |Z̃|≤z₀, bracket
≤4s∫1{|X|≤z₀}, of p-th moment ≤C_pz₀^p; so it is ≤z₀^{1/2}x^{−γ}≤x^{0.4} w.o.p.

Let 𝒲={½sa₀²ℓ_s≤2−4η, ℓ_s≤K}∈σ(w) and G={−N≥(2sa₀ℓ_s−ε)Δ, D≤x^{−(2−3η)}}. *Claim:* Q(G^c∩𝒲)≤Cx^c. By Lemma 2.2 and the comparison just made, w.o.p. ||S|−xℓ_s|≤2x^{5/4}. Since dX=d(B^w+Z̃)+sλ1_Sdt,
−N=2∫1_Sd(B^w+Z̃)+2sλ|S|, and 2sλ|S|≥2sa₀ℓ_sΔ−o(Δ). The martingale term has bracket 4u|S|≤CKx on 𝒲, w.o.p.; as Δ²/x=Λ, it is ≥−(ε/2)Δ outside probability Cx^c. Next log D=λ∫1_SdB^w+½sλ²|S|; the bracket of the first
term is ≤CΛ on 𝒲, so it is ≤ηΛ/2 outside probability Cx^c, and ½sλ²|S|=½sa₀²ℓ_sΛ+o(Λ)≤(2−4η)Λ+o(Λ). This proves the claim.

*Step 2: the quenched estimate.* Let 𝒳(w)=E_P[D|w], so E_P𝒳=1.

**Lemma 4.2.** Var_P𝒳≤Cx^{c}.

*Proof.* Let Z̃' be an independent copy of Z̃, X'=w+Z̃', and S', D' correspondingly. Completing the square, E𝒳²=E_P[DD']=E_{Q₂}exp(sλ²|S∩S'|), where under Q₂ the drift of w is b=sλ(1_S+1_{S'}) and its martingale part B^w, Z̃, Z̃' are independent. It suffices
that E_{Q₂}[|S∩S'∩[t,1]| | 𝒢_t]≤ϑ for all t with sλ²ϑ≤x^{c}; then E_{Q₂}exp(sλ²|S∩S'|)≤(1−x^c)^{−1} by Khasminskii's lemma.

As in Step 1, the suprema O,O' of the conditional expected occupations of (0,x] by X and X' satisfy O+O'≤Cx(1+sλ(O+O')), so O+O'≤Cx and E_{Q₂}[∫_t¹b|𝒢_t]≤Cλx.
Put U=w+(Z̃+Z̃')/2, Y=X−X'=Z̃−Z̃'. Their Brownian parts are independent, of rates m=s+τ/2 and 2τ; Y has no drift, U has drift b. On S∩S', |U|≤x and |Y|≤x. With Ŷ=(m/2τ)^{1/2}Y this says ξ=(U,Ŷ)∈ℛ₁=[−x,x]×[−R₁,R₁], R₁=(m/2τ)^{1/2}x,
x≤R₁≤Cx^{η/2}. ξ is a planar Brownian motion of rate m with additional drift (b,0). Let φ be smooth, 1_{ℛ₁}≤φ≤1_{2ℛ₁}, u_φ(z)=∫φ(z')log(1/|z−z'|)dz', so Δu_φ=−2πφ and |∇u_φ|≤∫_{2ℛ₁}dz'/|z−z'|≤CxΛ. Let t'≥t be the first time at which ξ is in
the support of φ. By Itô's formula

πmE∫_{t'}¹φ(ξ) ≤ E[u_φ(ξ_{t'})−u_φ(ξ_1)]+CxΛE∫_{t'}¹b ≤ CxR₁Λ+CxR₁E(1+|ξ_1−ξ_{t'}|)+Cx²λΛ.

So ϑ≤C(xR₁Λ+x²λΛ), and sλ²ϑ≤CΛ³(x^{η/2}+x^{1/2}). ∎

Hence P(𝒳<3/4)≤Cx^c. Also E_P[E_P[D1_{G^c}|w]1_𝒲]=Q(G^c∩𝒲)≤Cx^c, so P(𝒲, E_P[D1_{G^c}|w]>1/4)≤Cx^c. Off these events, on 𝒲, P(G|w)≥x^{2−3η}E_P[D1_G|w]≥½x^{2−3η}=:p. As Z̃ is independent of ℱ_s, P(G|w)=P(G|ℱ_s). So for every j

  P(𝒲_j, P(G_j|ℱ_{s_j})<p) ≤ Cx^c. (4.1)

*Step 3: many blocks.* G_j∈ℱ_{s_{j+1}}, and all 𝒲_j occur on Ω*. Let g_j={P(G_j|ℱ_{s_j})≥p}. By (4.1) and Markov's inequality, with probability ≥1−Cx^c fewer than n/2 of the events 𝒲_j∖g_j occur. Since ∏_{i<j}1_{G_i^c}(1−p)^{−1_{g_i}} is a
supermartingale started at 1, P(no G_j occurs, at least n/2 of the g_j occur)≤(1−p)^{n/2}≤exp(−cx^{2−3η−(2−η)})=exp(−cx^{−2η}). For m₀ large both bounds are summable along x=x_k. So almost surely on Ω*, for all large k, some G_j occurs, and by (2.2)

L^x_1(W_u)−ℓ_u ≥ u^{−1}((2sa₀ℓ_s−ε)Δ−2x), s=s_j, u=s_{j+1}.

Since s/u→1 uniformly, u≥1 and ℓ_s≤K, this is ≥(2a₀ℓ_s−3ε)Δ for large k. ∎

## 5. Checks and literature

- Boundary cases: x→0− follows by symmetry; the supremum over u is attained by continuity; u*=1 or T is allowed because intervals only need to be near u*.
- The proof uses the same tilting-with-a-buffer method as the companion note `../sheet-line-local-time-modulus/PROOF.md` (problem (1) of the same paper) but is written out in full here and does not depend on it.
- Inputs: Theorem 3.3 of the source (only for inf_uℓ_u>0), Tanaka, BDG, Kolmogorov, Girsanov, Khasminskii.
- No simulation was run: the logarithmic regime is out of reach of simulation.
- Search on 25 December 2026: titles of the six papers citing the source (OpenAlex), OpenAlex, Crossref and zbMATH Open queries on local times of the Brownian sheet along lines, arXiv, general web search, Khoshnevisan's survey *Slices of Brownian Sheet*
  (arXiv:math/0510518; text searched, the problem does not appear). No solution was found. Lacey (1990) and Yor (1983), which the source cites for related work, were not opened. MathSciNet and Google Scholar were not searched.

## Remarks added after the review

An independent AI referee rederived every step by hand and found **no error and no repair needed**
([report](../sheet-ratio-review/REPORT.md)): the almost sure upper and lower bounds and the convergence in law are
correct, and problem (4) is answered as posed. This is not a formal verification and not human peer review; a
human expert should still read Lemma 4.2 and Section 4, Step 1. The edits below have not been carried out above.

1. **Reservation to state when the result is advertised.** The limit is nontrivial literally (non-zero, finite,
   random), but it is a fixed function |a|^{1/2} times one random variable. The authors cite Yor 1983, where the
   one-line limit at scale t^{1/4} is a Gaussian field in a, so they may have hoped for a richer process. Without
   centring, no other normalisation gives a different limit, up to a constant factor. Say plainly that the limit
   has a deterministic shape.
2. **Source.** Read in the Numdam PDF: the question is about the process in a and convergence in law, with
   u ∈ [1,2]; only R_t(a) → 0 is given as known. The quotation above is right but omits the closing sentence,
   "For some related works, see [1,3,22]."
3. **The three steps the author doubted hold.** Lemma 4.2 (quadrature of the undrifted overlap agrees with the
   order used). Q(G^c ∩ 𝒲) ≤ Cx^c (two of the failures are only polynomially small, but no more is claimed or
   used). The passage from x_k = k^{−m₀} to all x is correct for every m₀; the exponent c does not depend on m₀,
   so there is no circularity.
4. **Constant.** Ray–Knight gives variance 4xℓ_u/u per line (ℓ_u = L⁰₁(W_u)); about x^{−2} trials give
   4(uℓ_u)^{−1/2}, confirming both the 4 and the u^{−1/2}; scaling turns 4 into 2√2.
5. **inf_u L⁰₁(W_u) > 0.** The source's Theorem 3.3 does imply it; the report also gives a short 0–1 law proof, so
   the theorem need not depend on the source. Add one clause that O ≤ 1 is finite before A ≤ 1 is known.
6. **Simulation** (sanity only): one Brownian motion, variance ratio 1.09 and 1.00 (expected 1); discretised
   sheet, the statistic with limit 4 has medians 2.98, 3.91, 3.84 at x = 0.1, 0.05, 0.025, with a wide spread:
   consistent with 4, not a test of it.
7. **Literature.** No earlier answer found (citing works by title, zbMATH Open, arXiv, Crossref, Zenodo, the web;
   Khoshnevisan's survey does not list the problem). Not opened: Csáki–Földes 1987, Lacey 1990; MathSciNet and
   Google Scholar not searched. The source's proof of Theorem 3.3 and the companion note's proof were not checked.
