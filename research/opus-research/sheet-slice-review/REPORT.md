# Referee report on `sheet-slice-cantor-zeros/PROOF.md`

AI-generated review, not a peer review by a human specialist. Nothing in the reviewed folder was changed.
Notation is that of the text (cases (Z): ℓ = 1, d = 2; (Y): ℓ = 2, d = 4).

## 1. Verdicts

| Item | Verdict |
|---|---|
| Lemma 3 (splitting), including (4), (5), (3), Palm step, zero–one law | **Correct** |
| Theorem 1 (Cantor sets of zeros, d = 2, and of double times, d = 4) | **Correct** |
| Theorem 2 (deterministic gauge) | **Correct**; to match the source's definition of "measure function" one clause must be added (R1 below, a one-line repair) |
| Theorem 3 (≤ 2 zeros for d = 3, ≤ 2 pairs for d = 5) | **Correct**, elementary; finiteness is Chen's |

I looked for an error in every step and found none that affects a statement.

**R1 (add this).** The source (Appendix, "Hausdorff Measures") calls φ a measure function only if it is nondecreasing near 0 **and**
φ(2x) = O(φ(x)). The φ of Section 8 need not be doubling, because η_n/η_{n+1} may be close to 1. Repair: also require
η_{n+1} ≤ η_n/2. Then for x ∈ [η_{n+1}, η_n) we have 2x < 2η_n ≤ η_{n−1}, so φ(2x) ≤ 2^{−(n−1)} = 2φ(x). The source covers by
ℓ¹-balls of *radius* δ_j. These have diameter ≤ 2δ_j, so doubling gives Σφ(δ_j) ≥ ½Σφ(2δ_j) ≥ ½ and H_φ ≥ ½ in the source's normalisation.

**R2 (optional, removes any doubt about the misprint).** Also require η_n ≤ exp(−4^n). Then φ(r) ≥ (log 1/r)^{−1/2} for small r, hence
φ(r)/r^α → ∞ for every α > 0. The theorem then also covers the only other sensible reading I can think of for the printed "= ∞".

**Small omissions, all harmless.** (a) Q_r is not a rational box; insert a rational box Q with Q_r ⊂ Q ⊂ int Q' ⊂ Q' ⊂ S_{j,6r}(z) before
choosing f ∈ 𝒟_{p+1}. (b) In Lemma 2 convergence on a dense family gives vague convergence only with bounded masses on compacts, which
the functions of 𝒟_p supply. (c) The field B(s,u), d = 5, in Section 9 is not needed, because Y* already has u > 0.

## 2. The numbered points

### 1. Inequality (5): correct, uniform in r
Rederived with A = Σa_i g_{τ''_i}, D = Σb_i g_{τ'_i}, and A⁰, D⁰ after subtracting the parent functions.
* *Strips.* x ≤ s gives s‖A⁰−D⁰‖². For s'' ≥ s' the rest is (s'−s)‖A−D‖² + δ‖A‖². For s'' < s' it is (s''−s)‖A−D‖² + δ‖D‖²,
  and s''−s ≥ r ≥ δ gives ≥ δ(‖A−D‖²+‖D‖²) ≥ (δ/2)‖A‖². Off the 5r-windows the two children have the same g, so ‖A‖² ≥ c(Σ_{i≠j}a_i²+(a_j+a_{p+1})²).
* *Unsplit parent.* On (t, t+5r): for k'' > k' the value on the gap is a, giving r|k''−k'|a². For k'' < k', r(a−b)²+r|k'−k''|b² ≥ (r/2)|k'−k''|a².
* *Split parent, values (up to sign), e = α−β.* On (t+2r, t+4r): e. Second child: gap value α, or −β with e = α−β on a set of length 2r. First child: gap value
  a+e if k'' > k'. If k'' < k', the value is a−b+e on a set of length ≥ r and e−b on the gap, and their difference is a. Each case gives ≥ c r·gap·(coefficient)².
  The e-interval is used for both children, which costs only a factor.
* In case (Y) a base point has two times, each contributing its own |k'−k''| with the same a_i², and the sum is δ_i.
* Constants depend on p, s, the parent times and r₀, not on r. That is all the zero–one step needs (c₀ may depend on z).
* The bracket has determinant ∏_{i≠j}(δ+δ_i)·(δ_jδ_{p+1}+δ(δ_j+δ_{p+1})), as stated: the 2×2 block is [[δ+x, δ],[δ, δ+y]].
* The form with δ(a_j²+a_{p+1}²) in place of δ(a_j+a_{p+1})² would be false; the text avoids this trap. A numerical control confirms it.

### 2. Palm step: correct
"Good" is a Borel property of (z, path) stated only through the fixed approximations ψ_{n_k}(X^{p+1}) and the countable family 𝒟_{p+1}, so it makes
sense under P_z although P_z ⟂ P. The formula gives E L_p{z : not good} = ∫f_z(0)P_z(not good)dz = 0. Only afterwards, P-a.s., is the limsup
identified with ∫f dL_{p+1}, for f in a countable subset of C_c. The formula itself follows from B−Γ_zX^p(z) being independent of X^p(z), joint
continuity, L² convergence of ∫fψ_n(X^p), and agreement on products f·G. There is no circularity.

### 3. Zero–one law and transfer: correct
Under P_z, X^{p+1}(z') = D(z') a.s. The same functional of D is F_ε-measurable, since D uses only (s,s+ε]×(0,T] and the
windows (0,s]×(t_m±ε). S_{j,ε} grows with ε, so A_ε decreases as ε ↓ 0. The sets R_{1/n} decrease to a null set, so
Kolmogorov's law applies to ⋂A_ε **under P**. P(A_ε) ≥ c₀ along ε = 6r → 0 gives P(⋂A_ε) ≥ c₀, hence 1. Transfer: X^p(z) = X_in+X_out, independent, and
X_out keeps a nondegenerate Gaussian law because the g_{τ_i} stay linearly independent off small windows. So dP_z/dP on F_ε is
f_out(−X_in)/f_z(0), finite and strictly positive. Equivalence is used for one fixed small ε at a time, never in the limit, which is right.

### 4. Source (read from the arXiv TeX, Section 8)
> **Open Problem 1.** "Suppose d ∈ {2, 3}. Is it true that outside a single null set, B^{-1}{0} ∩ ({s} × (0, ∞)) is a finite set for all s > 0?"
> "I conjecture that the answer is "no." In fact, it is even possible that there exists a non-trivial measure function φ such that:
> (i) lim_{r→0} φ(r) = ∞; and (ii) H_φ-measure of B^{-1}{0} ∩ ({s} × (0, ∞)) is positive for some s > 0."

> **Open Problem 3.** "Let d ∈ {4, 5}. Then is it true that outside a single null set, Y_d(s) is a finite set for all s > 0?"
> "The answer to this question is likely to be "no." In fact, as was conjectured for Open Problem 1, here too there might exist slices that have positive
> H_φ-measure in some gauge φ. If so, then there are in fact values of s for which Y_d(s) is uncountable."

The quotations in the text are accurate. **Is the reading φ(0+) = 0 forced?** Yes, by two arguments. (a) Measure functions are nondecreasing near 0, so
φ(r) → ∞ as r → 0 forces φ ≡ ∞ near 0, and (ii) then holds for every nonempty set. (b) "positive ⇒ uncountable" holds exactly when φ(0+) = 0.
With R2 the theorem survives the alternative reading as well.

What is proved or refuted:
* OP1, the "it is even possible that there exists …" sentence: **proved for d = 2**, in every interval of s; **false for d = 3**.
* OP3, "there might exist slices that have positive H_φ-measure" and "uncountable": **proved for d = 4** off the diagonal; **false for d = 5** off the diagonal.
  (Taken literally Y_d(s) contains the diagonal {t_1 = t_2}, so it is always uncountable; the off-diagonal reading is the only meaningful one, and Chen's and Shmalo's too.)
* "I conjecture no" (OP1) and "likely no" (OP3): true for d = 2, 4, false for d = 3, 5. This is Chen's finding, and the text says so.
* The literal finite/infinite questions are **not** claimed as new. The text also gives a complete proof of them.

### 5. Dimensions and logarithms
* The set {(s,t_1..t_p)} has dimension 1+ℓp−dp/2 = 1 for every p in both cases. Criticality is only in the fibre: ℓ time dimensions against d/2 = ℓ.
* Logarithms appear as ∫(h+|τ|)^{−ℓ}dτ ≍ log(1/h), h = |s'−s''|/r. They enter the *integrand* of the second moment as (log 1/h)^{p−1} for the
  unsplit points and (log 1/h)² for the split pair, and are then integrated over h ∈ (0,1), the free s-direction, where they are integrable. With s fixed (h = 0)
  the integral diverges; this is exactly why a fixed slice has no such zeros.
* No logarithm in r survives: E N ≍ r and E N² ≍ r² by exact scaling. Recount of the exponent: 2(1+ℓ(p+1)) − ℓ(p+1) − ℓ(p−1) − 2ℓ = 2.
  The 𝓘(h) bounds are right for ℓ = 1 (log(1+1/h+1/x) ≤ log(1+1/h)+log(1+1/x)) and for ℓ = 2 (reduction by x/(x+h) ≤ 1).
* d = 3: 1−p/2 is 0 at p = 2, negative at p = 3. Theorem 3 needs N/2 > q: 4.5 > 4; triple time 5 > 4; three disjoint pairs 7.5 > 7. All right.
  Each configuration of distinct times lies in one of countably many compact boxes with disjoint time sides and s bounded below. So times near 0 or ∞ and
  coalescing times need no uniform estimate: a slice with three distinct zeros is already in one such box.
  The Hölder covering bound δ^{−q}δ^{γ'N} with γ < 1/2 close to 1/2 is right. The case p = 2 is critical, so the true bound may be 1; the text rightly claims nothing.

### 6. Cantor set and every interval: correct
Admissible boxes have pairwise disjoint compact time sides, so siblings are disjoint, children lie in the interior of the parent, and diameters are ≤ 2^{−n}. Separation is
qualitative, which suffices for injectivity of σ ↦ τ_σ; a continuous injection of {0,1}^ℕ is a homeomorphism onto its image. The limit points are zeros because each Q_n contains a true zero of
X^{2^n} (positive L-mass and Lemma 2(2)) and X is continuous. Splitting the 2^n base points one at a time, each time re-choosing a point where Lemma 3
holds inside a set of positive measure, is legitimate, since every condition used is open. One almost sure event (all p, all rational boxes, all rational intervals)
serves every I. Lemma 4: the exponent −nℓ+nd/2 = 0 is right, and E_n depends on noise in (0,max I]×(0,4·2^{−n}], so the limsup is a tail event of probability ≥ c.

### 7. Theorem 2: correct (with R1)
Mass distribution. "First box in a fixed enumeration" makes the tree measurable. The separations Δ_n^{(m)} are positive random variables, and η_n is a
deterministic lower quantile for the first n intervals simultaneously. Borel–Cantelli gives Δ_n^{(m)} ≥ η_n eventually, for every m. A set of diameter < η_n meets at most one J_σ with |σ| = n, so
ν(A) ≤ φ(diam A) and H_φ(𝒦) ≥ 1. This is why φ is deterministic but not explicit.

### 8. Numerical check (floating point, supporting evidence only)
`check5.py` is independent code: covariances are sums over cells (strip × interval), with adversarial minimisation. Smallest generalised eigenvalue of
(conditional covariance)/(form in (5)), at r = 10⁻² and 10⁻⁵:
(Z) p=1: 0.505, 0.500; p=2: 0.227, 0.238; p=3: 0.125, 0.132. (Y) p=1: 0.462, 0.462; p=2: 0.359, 0.379.
It also estimates E N²/(E N)² by Monte Carlo (n = ∞). `check5b.py`, with common random numbers at r = 10⁻², 10⁻³, 10⁻⁴, 10⁻⁶, 10⁻⁸:
(Z) p=1: 103.7, 108.3, 109.0, 109.1, 109.1 (±1.9); (Y) p=1: 13316, 13795, 13849, 13855, 13855 (±500). The plateau shows no logarithm in r.
Control: the wrong form (δ on each child separately) fails, V(1,−1) = 1.7·10⁻³ against 1.0.

Run: `ulimit -v 1000000; OPENBLAS_NUM_THREADS=1 python check5.py` (30 s), then `check5b.py` (under 100 s), in this folder.

## 3. Literature and prior art

**Conclusion: I found no source that states or proves uncountable slices or a gauge for d = 2 or d = 4.** Theorems 1 and 2 appear new, subject to the items not opened below.
The *method* is not new in kind (Palm formula, splitting, nested boxes: Le Gall; Chen), and the text should keep saying so.

* **K. Chen, EPFL thesis 11211 (2026)**, "Uniform dimension results of level-sets of stable sheets". Exists (DataCite); PDF opened, Section 1.3 and Chapter 4 read in the relevant parts.
  Theorems 1.3.1–1.3.4 are as the text reports. Its abstract speaks of "points of infinite multiplicity", so I checked this closely. The proof of
  Prop. 4.3.1 says it is "analogous to the construction of a Cantor set", but it adds one new zero per step next to the last one, and concludes "a countably infinite set of zeros".
  Neither uncountability nor a gauge is stated (full-text search for "uncount", "Cantor", "gauge"). The proof for the sheet itself is announced there as a "stretch [sketch] of the proof"; Remark 4.3.9
  has the quoted phrase; the step (4.42) treats V(y)−U(x) as a Brownian sheet, which is wrong as Shmalo says. This is the closest prior work: Theorem 1 is what
  one gets by splitting *every* zero at each stage and by doing the sheet estimates.
* **Y. Shmalo, Zenodo 24233317** (15 Nov 2026). Exists, PDF read in part: dimension 0 for all s, d = 4, 5. Remark 1.2 says the bound is "compatible with nonempty and with infinite sets", and nothing about uncountability.
  Zenodo field searches ("Brownian sheet", "Khoshnevisan", "quasi-everywhere") found no other relevant record.
* **K. Chen, G. Woessner, arXiv:2405.20019**: answers Open Problem 4. Abstract read.
* **arXiv:2611.17002** (2026), gauges for level sets of planar Brownian motion. Abstract read; described correctly in the text. It concerns one path at exceptional *levels*, not exceptional slices at level 0.
* **M. Penrose, SPA 36 (1990) 33–43**: full text **not reached** (publisher refused automated access). The zbMATH review (Zbl 0707.60069) quotes the result: quasi-every path
  "has level sets of Hausdorff-dimension 1/2, for all levels, and quasi-every planar Brownian motion has a set of r-multiple points of dimension 2 for arbitrary finite r". The first part is d = 1; the second is about
  finite multiplicity at unspecified points of the plane, for *all* s. Neither concerns exceptional slices hitting 0 in d = 2, nor d = 4. His Ann. Probab. 17 (1989) paper and his 1988 thesis (abstracts read) treat d ≤ 3 double points and
  d = 1 zeros for quasi-every path. The source, which cites both papers, still poses the problems. So this likely source of prior art very probably does not contain the theorems.
* **T. Lyons (1986)** (zbMATH review), **T. Mountford, Illinois J. Math. 34 (1990)** (abstract): existence of slices with double points iff d ≤ 5, and dimension 1 (d = 4), 1/2 (d = 5) of the set of such s.
  Nothing on the size of the double-time set of one slice in what I read. **Fukushima (1984)** (abstract): sufficient dimensions for absence only. **Khoshnevisan's 2004 survey**, arXiv:math/0406557 (text searched): nothing on this.
* **Dalang et al., arXiv:1009.0235, 1303.0403, 1911.09793** (titles only): critical dimensions for multiple points of the whole sheet, a different question.
* Works citing the source (OpenAlex): four, among them Chen–Woessner and the thesis; the other two (limsup random fractals; additive Lévy processes) are unrelated by title. Citations of Penrose 1990 (seven) were checked by title only. The arXiv listing searches ("Brownian sheet" with slices, double points, quasi-every, exceptional; titles 2025–26) gave nothing.
  Web searches, also aimed at zenodo.org and hexagonmath.org, gave nothing; no page of hexagonmath.org was returned.

Suggested additions to the text's literature list: Lyons 1986, Mountford 1990, Penrose 1989, and Le Gall's results on planar Brownian points of infinite multiplicity.

## 4. Not checked
Full texts of Penrose 1990, Lyons 1986, Mountford 1990 (reviews or abstracts only); works of Kôno and Shigekawa beyond search listings; MathSciNet and Google Scholar. Several zbMATH and OpenAlex queries failed
(404, 502, rate limit). Only the abstracts of arXiv:2405.20019 and 2611.17002 were read. The numerics are not rigorous and are not needed for the proof. The author's `check.py` was read, not rerun.
