# Second referee report on "stephenson-singular-inner" (Problem 8.19, Hayman–Lingham)

AI-generated referee report; not peer reviewed.

## 1. A priori analysis (written before opening PROOF.md)

Write S_μ = exp(−(P[μ]+iP~[μ])), ε = ‖S_μ − S_ν‖_∞ < 1, μ atomic, ν atomless.

* **Supports agree.** If μ(I)=0 for an open arc I, then |S_μ|=1 on I, so |S_ν| > 1−ε>0 near I. A positive singular ν with
  mass on I has S_ν→0 radially ν-a.e. on I; so ν(I)=0. Symmetrically with μ, ν exchanged. Hence supp μ = supp ν, which is
  perfect since ν is atomless.
* **Isolated atom.** If ζ is an atom of μ isolated in supp μ, then ν vanishes on a punctured arc about ζ, and ν({ζ})=0, so ν=0 on the
  arc and S_ν is analytic and unimodular at ζ, while S_μ(rζ)→0. Hence ‖S_μ−S_ν‖ ≥ 1 for every atomless ν. So the answer
  is "yes, δ=1" for such μ, in particular for finitely many atoms or any μ with an atom isolated in its support. A counterexample
  must have atoms accumulating at every atom.
* **Forced structure.** On {P[μ] ≤ M}, log S_μ − log S_ν = O(ε e^M) mod 2πi; elsewhere both functions are ≤ e^{−M}+ε. At an atom of mass
  c (half-plane coordinate w, atom at ∞) P[ν]=o(Re w) nontangentially while still P[ν] ≥ log 1/(ε+o(1)): this is not contradictory,
  ν needs mass at every scale near ∞.
* **A mechanism.** Frostman: B=(S−a)/(1−āS) is Blaschke with ‖B−S‖ small. If E = zeros of B and p is a universal covering of D\E then B∘p
  has no zeros and is singular; an isolated puncture gives an orbit of atoms and minimality of the Green function on D\E gives that nothing
  else occurs. So B∘p is atomic. For S=e^{−w}, E lies in a strip {Re w=C}, hyperbolic density excess on the axis is
  integrable and S∘p still has atoms. So one needs a better object than e^{−w}: an atomless singular S whose Frostman-type
  approximant is a Blaschke product, *with pull-back S∘p still atomless*. Pull-back of an atomless S is atomless (an atom of S∘p at ξ would force an
  atom of S at p(ξ): Lindelöf plus the Julia–Carathéodory quotient). But then taking ANY atomless S, B∘p atomic and S∘p atomless with
  ‖B∘p − S∘p‖ ≤ ‖B−S‖ small!

  This last remark is a complete proof that **no δ works for all discrete μ simultaneously** (S any atomless singular inner function, a → 0
  outside the exceptional set of capacity zero, a ≠ S(0)). It does *not* answer the question: μ = μ_a changes with a, while
  the problem fixes μ and asks for δ = δ(μ). For fixed μ one must approximate S_μ itself, i.e. perturb a *given* atomic function, and the
  Frostman shift is useless there (S_μ takes all small nonzero values). So the true difficulty is: given an atom, find
  e^{−w}·(near-trivial factor) ≈ (atomless)·(factor), then remove the factors by coverings, infinitely often.

(Points above were written before PROOF.md was opened, except the explanatory paragraph on the quantifier. The coordinator's
message had already described the construction, so this was not a blind analysis.)

## 2. Verdict (written before opening the first referee's report)

| Part | Verdict |
|---|---|
| Lemmas 2.1, 2.2 (atoms, coverings) | correct |
| Step Lemma 3.1 | correct |
| Lemma 4.1 (one atom against a continuous measure) | correct |
| Lemma 5.1 (covering step) | correct |
| §6 (limit) | correct; trivial case μ_0 = 0 to be mentioned |
| Remark on isolated atoms | correct (rederived in §1) |
| **Theorem** | **correct: Problem 8.19, read for each fixed discrete μ, has answer "no"** |

I found no gap. The slips found are cosmetic (§2.5).

### 2.1 Step Lemma, rederived
*Structure.* With U = e^{−w}B_−, V = ÊB_+ (both inner on H), |U−V| = |T−1| a.e. on iR, T = V/U. The maximum principle gives the bound in all of H. So **no
estimate near the zeros, near the new atoms ±iR, or in the region where both functions are small is needed**: only the boundary phase of T, off three points
(±iR, ∞) which are harmless for bounded functions. This disposes of the "uniformity up to the boundary" worry.

*Why K.* K has residue −c_0 at ±iR and K = w+O(1/w) at ∞, so Re K has the same singular part as h_1 = x − c_0Re(1/(w−iR)+1/(w+iR)).
Re K = 0 on iR, |K| ≤ ε_1 = 2(9/16)^k on |w| ≤ 1.2Y. Cutting Re K off below the curve x = t(|y|) removes the spurious
poles ±2iY and produces a signed measure σ on that curve with h_1 = χRe K + Gσ. I rechecked (F1)–(F4), (3.1)–(3.3):
 - t' = 2θR(y−R)/y³, t'' = 2θR(3R−2y)/y⁴; the bounds use R² = Y³ exactly once each, at y ≈ Y.
 - (F2): for Y ≤ y ≤ 4Y, |w²+4Y²| ≥ c·x·Y with x ≥ θY/128, whence (C/θ)^k; for y ≥ 4Y, t|K'| ≤ C_kθ since t(y)(y/(y−R))² = θ. Independent of R, η.
 - (F4): all four sub-cases recomputed; the bound is 81π + O(θ).
 - (3.1): the difference D is harmonic, ±D−C is a harmonic minorant of a Green potential, so D is bounded; D has boundary value 0 off ±iR; D = 0.
   Finiteness of the potential: mass ≤ C B_0 per cell of height ηt gives Σ Re z/(1+|z|²) ≲ (B_0/η)∫dy/(1+y²).
 - (3.2): ∂_xG(·,z) at is equals 2a/(a²+(s−b)²).

*Rounding and accumulated phase.* The naive fear is that rounding a cell mass costs a phase O(1) per cell and there are infinitely many cells. It does not, because
 (i) the fractional defect ψ_i is *carried* to the next cell: the corrections ψ_iδ_{p_i} telescope and are not errors at all;
 (ii) in each cell an integer measure of the same mass **and the same first moment** exists (L atoms at c+M/L, −(L−n) at c), so the error is
 the second-order Taylor remainder ≤ C(B_1+L)ρ_i²/|c_i−is|²;
 (iii) ρ_i = 4ηt_i and the cell has height ηt_i, so the sum over cells is ≤ Cη∫t dr/(t²+(r−s)²) = CηJ(s) ≤ C_aη, uniformly in s and R.
 The cell mass B_1 does not depend on η (density (ηt)^{−2}, area (ηt)²). Hence the total phase error is **O((B_1+L)η), linear in η**, plus C_aε_1 from the gate.
 It is small only when η ≪ 1/B_1 ~ (θ/C)^k: the smallness is real but numerically very late. Order θ → k → η → R is consistent: B_1 = B_1(θ,k), ε_1 = ε_1(k), C_a absolute.

*Free phase.* arg T is controlled on each of the three boundary intervals separately. On (−R,R), T(0) = 1 by symmetry. On (R,∞) the constant is a priori arbitrary;
 the carry ψ at level 2R is a free real parameter, the carries at the bottom end satisfy ψ_{−N'} ≡ ψ − Q_{−N'}, and Θ → −2π at iR but Θ → 0 at ∞, so T(3iR) = e^{i(α'−2πψ)}·e^{iO((B_1+L)η)}, and
 ψ can be chosen (the error may depend on ψ; only its size matters). (−∞,−R) follows by conjugation. Correct.

*Items 2–5.* −log B_−(X) ≤ CXL/(ηY) → 0 as R → ∞ with the rest fixed; c_± = c_0X/(X²+R²) → X/2. For item 5, 4θ(y−R)² ≤ y²min(y,|y−R|) for y ≥ 0.9Y, and
 r(X) ≤ ϱ+46θX(2/Y+1/2) (the constant recomputed); here θ must be small first. This is the quantitative "zeros in a thin set".

### 2.2 Coverings and atoms (Lemma 2.2), and the classical statements
The text proves everything it uses; nothing is imported. I checked each item:
* (a) D∖Z with Z countable: radial limits of Φ cannot lie in D∖Z (lift of a convergent path converges) and lie in Z on a null set. So Φ is inner.
* (b),(c) If m_c is the atomless part of the pulled-back measure m, then P[m_c] is bounded by M on each lifted horoball/punctured disc (otherwise linear growth, hence an atom
  of m_c by Lemma 2.1(c)) and by u ≤ M elsewhere. A bounded one with radial limits 0 vanishes. This replaces the usual minimality/Fuchsian group argument and is complete.
* (d) Schwarz's lemma in the form u(Φ(rξ)) ≥ a(1+r)/(1−r) ≥ a(1+|Φ|)/(1−|Φ|). Needs Φ(0)=0, which holds.
* (e) A crossing of the ring around L_n costs hyperbolic time ≥ κ_0 but raises log ℓ by ≤ 3/L_n; infinitely many rings contradict log ℓ ≥ t + log a. Correct, with any
  subsequence with L_{n+1} > L_n+2. The conclusion agrees with the statement which Mortini–Nicolau (J. Anal. Math. 92 (2004), §6.1; read in the author's PDF) quote from Stephenson 1978: for compact
  K ∋ 0 of capacity zero the covering map of D∖K is a singular inner function, "a continuous singular inner function if 0 is a limit point of K". There K is compact in D;
  here Z is only relatively closed and countable, but the proof given is self-contained and covers this.

### 2.3 Lemmas 4.1 and 5.1
* 4.1: telescoping with (1.1) and Σ_{|s|<n}ε_s; ν is carried by ∩_n∪_{|s|=n}D_s∩T, null since 2^n4^{−n} → 0, with masses ≤ 0.6^n c+e_n. The discs are disjoint and closed, so no point gets mass from two of them. Correct.
* 5.1: the order of choices (σ_j, ρ_j, then ε_j ≤ ρ_j, C_j, N_j, then O_j) is not circular. O_j avoids N_i for i<j because F_i ∩ N ⊂ {ζ_i}; for i>j because later balls avoid \bar O_j. All of Z lies in ∪N_j. So the horoball
  hypothesis of 2.2(b) holds at *every* atom, bad ones included; "bad" matters only for the quantitative item 4.
* Item 4: G is simply connected as 𝒞∪T∪(exterior) is connected. In the maximum principle for q − r^{(j)} the function q is first shown bounded, which is what makes the exceptional boundary point ζ_j negligible. Sum: ≤ δ/4 (bad) + δ/4 (good). Correct.

### 2.4 The limit
* The text does not use "uniform limits of inner functions are inner" for U; U_n → U only locally uniformly (rightly: composition with Φ_n → id is not uniformly small). Singularity comes from mass counting:
  μ_n(T) = −log U_n(0) ↑ μ(T); U = (U_k∘Ψ_k)X_k with −log|X_k(0)| ≤ e_k.
* Atoms: weak* convergence alone would *not* keep μ atomic (this is exactly how ν arises in 4.1). The proof tracks individual atoms: c_ζP_ζ∘Ψ_{k,n} ≥ a_n(ζ)P_{η_n(ζ)} with a_n decreasing and total loss ≤ Σδ_l; passing to the limit
  at fixed z needs only η_n → η along a (diagonal) subsequence. So the discrete part of μ has mass ≥ μ_k(T)−e_k → μ(T): no a.c. and no continuous singular part. Correct.
* ν_j: |U|=1 a.e. forces Ψ_k inner; V_k^{(j)}∘Ψ_k is atomless singular; the remaining factor has mass ≤ 2e_k. Hence ν_j is atomless and singular. The bound ‖U−V^{(j)}‖ ≤ e_{j−1} passes to locally uniform limits pointwise. Correct.
* Consistency with §1: supp μ must be perfect with no isolated atoms; the construction gives this automatically.

### 2.5 Cosmetic remarks
1. §6: assume μ_0 ≠ 0 (or start from a tiny atom); "|U_k(z_0)|<1" uses that U_k is not constant.
2. §3.3, item 2: multiplicities: L−n_i ≤ 1.5L, and one level point can serve two cells of the upper arm (c_{−1} = c_0), so "≤ 2L" should be 3L. No effect.
3. "bounded constants B" and "Blaschke products B" share a letter.
4. It would help readers to include the five-line observation of §1 (no δ uniform in μ) and to say why it does not suffice.

## 3. Numerics
`step_numeric.py R theta k eta` (own code: closed-form σ_R by Gauss quadrature, integer cells with carry, T evaluated **directly from the zeros**; floating point, truncated at |y−R| < R/10 and y > 20R).
θ = 1 instead of ≤ 1/16, since B_1 grows like (C/θ)^k. "Residual" = arg T minus the η→0 prediction ∫∂_xu − ∫(Λ_s−Λ_0)dσ_J. R = 216:

| k | η | B_1 | sup of prediction (ε_1-part) | residual | sup abs(arg T), gate+middle | upper arm |
|---|---|---|---|---|---|---|
| 2 | 0.02 | 276 | 0.477 | 0.820 | 1.09 | 0.008 |
| 2 | 0.01 | 276 | 0.477 | 0.416 | 0.75 | 0.010 |
| 2 | 0.005 | 276 | 0.477 | 0.209 | 0.58 | 0.012 |
| 3 | 0.01 | 2200 | 0.058 | (wraps mod 2π) | 1.75 | 0.005 |
| 3 | 0.005 | 2200 | 0.058 | 2.456 | 2.51 | 0.003 |
| 3 | 0.0025 | 2190 | 0.058 | 1.225 | 1.27 | 0.003 |

The residual halves with η, as (3.5) says; the η-independent part drops with k; the choice of ψ makes the upper arm phase small. Sup is over 28 sample points s, not certified.
A choice where the *proof's own* bound is below the trivial 2 is not reachable: with θ ≤ 1/16 and k ≥ 6 the masses are of order 64^6 ~ 10^{11}, so η ~ 10^{−11}, and item 2 then needs Y ≫ L/η.
Already at θ=1, k=3 an error of 0.1 would need η ~ 10^{−4} (~10^8 cells). At R=216 item 2 is far from holding (the mass bound for B_− is ~10^3–10^5). Items 2 and 5 were therefore checked by hand only.

The author's `check_step.py` was rerun: the two sides of (3.2) agree at all ten points; ratios in table (2) stay below 0.03.

## 4. Literature (25 December 2026)
Searched: web search (four queries, incl. Zenodo/hexagonmath as keywords); OpenAlex (five keyword queries; the 11 listed citing works of Stephenson 1978); Semantic Scholar citations of the same paper; zbMATH Open API (two queries, three records);
Crossref (title query); arXiv API (the 36 abstracts with "singular inner function(s)"; papers by Nicolau, Izuchi, Mortini, Gorkin with "inner" in the abstract); Zenodo API ("singular inner").
**No answer to Problem 8.19 was found**; the book's update still reads "No progress on this problem has been reported to us". Citing works were judged by title.
* Read in part: Mortini–Nicolau 2004, §6.1 and the closing questions (a question on discrete S_μ in the class 𝓜 is posed there, not ours).
* Summaries of abstracts only, all unrelated: arXiv 2608.29722, 2611.06877, 2607.08592, 2608.08715.
* Near by title: Stephenson, "Two counterexamples involving inner functions" (1979), "Functions which follow inner functions" (1979); Fernández, "Singularities of inner functions" (1986; zbMATH review read: dimension of the singular set of inner functions omitting values);
  Herrero, "Inner functions under uniform topology" (1974); Nicolau et al., "Paths of inner-related functions" (2012); Akeroyd–Gorkin, "Uniform approximation by indestructible Blaschke products" (2016; part of the zbMATH review read, a different question).
* Not reached: Stephenson, Michigan Math. J. 25 (1978) (Project Euclid returned an HTML page instead of the PDF; not pursued, zbMATH has no review text); MathSciNet. Stephenson's other papers were not opened. Novelty therefore remains provisional.

## 5. Comparison with the first referee (report opened only after §§1–3 were written)
* Same verdict on every part, same trivial case μ_0 = 0, same linear-in-η phase error (their runs k=1, θ=0.15; theirs measures the replacement error σ−τ alone; mine k=2,3, θ=1, measures the full arg T computed from the zeros and compares it with the η→0 prediction).
* Both of us found a short proof that no δ is uniform in μ, by different examples. Theirs: E = e^{−w}, Frostman shift B_a, with extra punctures accumulating at the zeros, so that E∘Φ is discrete and B_a∘Φ *continuous*. Mine: S atomless, B_a∘p *discrete*, S∘p continuous, with no extra punctures. Both are correct and neither gives a fixed μ.
* Added here: why weak* convergence alone would not suffice, and that the maximum principle removes any interior estimate; the multiplicity slip 2L → 3L; tests with η-extrapolation.
* The first report checks directly that the constructed μ has no isolated atom in its support; I only note that this follows from the Remark.
* I found no disagreement. Two AI referees with the same background agreeing is weaker evidence than one human specialist.

## 6. Not checked
* No formal verification; no numerics for the covering step, for items 2 and 5 of the Step Lemma, for Lemma 4.1 or for the limit (all by hand).
* The Step Lemma numerics are floating point, with θ outside the range allowed in the text, truncated, and sampled at 28 points.
* What exactly Stephenson proved in 1978 (known only through the book and Mortini–Nicolau).
