# Referee report on `quadric-order/PROOF.md`

*AI-generated review of an AI-generated draft. Not a human peer review and not a formal verification.*

Object: `research/opus-research/quadric-order/PROOF.md` (md5 `a7ec7dbf2d9d2e7fc8d1cca9b03543df`).
Claim: for d ≥ 2, q nonhyperbolic quadratic and f entire of finite order ρ, there are entire g, h of order ≤ ρ with f = qg + h, Δh = 0.

## Verdict

| item | verdict |
|---|---|
| **Theorem** | **correct with a stated repair** (one line, see R1), conditional on [AR+] and on Theorems 2, 3 of the source |
| Lemma 1 | correct |
| **Lemma 2 / Proposition 3** | **correct with repair R1**: the initial-value step uses r₀ > 1/2, which is nowhere assumed |
| Proposition 3′ | correct with R1 |
| **Lemma 5** | **correct** |
| Proposition 6, Lemmas 4 and 7 | correct |
| **Lemma 8** and the conclusion | **correct** |

I rederived every displayed estimate by hand. The only defect found is R1.

**R1 (tacit normalisation of r₀).** The proof of Lemma 2 starts from Σ(r₀), whose weight is (4T/r₀)^{2max(k,N)}. It bounds this by Lemma 1, whose weight is (8T)^{2(k−N)⁺}, and says that powers of k are absorbed by (4/8)^{2(k−N)⁺}. The true ratio is (4/(8r₀))^{2(k−N)⁺}. It decays only if r₀ > 1/2. Since r₀² = min A_i and [AR+] changes q only by a constant factor, r₀ can be any positive number.
*Repair.* Apply a dilation first. It preserves harmonicity and the order. With (x,z) = c(x′,z′) the wall 2z = Σx_i²/A_i − r₀² becomes 2z′ = Σx_i′²/(A_i/c) − r₀²/c, so c = r₀² gives r₀′ = 1. In case B, X = r₀X′ does the same. Equivalently, replace 8T by 8T/min(1,r₀) in Lemma 1; N_c changes only by a constant. Nothing else in the text depends on this. The author should state "we may assume r₀ = 1" in §0.

## 1. The question and the scope

- arXiv:2404.16735v2, Theorem 2: "If f is an entire function of order ρ < 1−β/2, then then [sic] there is a harmonic entire function of order bounded by ρ, which coincides with f on {q=0}." After it: "The question whether a version of Theorem 2 holds without any assumptions on the order of f, is both open and interesting."
- Definition 1: q = Σa_j²x_j² + Σb_jx_j + c with some a_j ≠ 0. This covers ellipsoids, ellipsoidal cylinders, slabs, elliptic paraboloids and their products with flat directions, linear subspaces, and empty real zero sets. Cases A to D of the text cover all of these. Cones, hyperboloids and q linear are outside the question.
- "Solution" means one entire harmonic h with h = f on {q=0}. It is not unique in general: cos(πx/2)cosh(πt/2) vanishes on the strip walls. The claim is about one solution, and the text says so. Other solutions can have larger order.
- Known before: ellipsoids with order and type (Armitage 2004, as quoted in the source); ρ < 1−β/2 for all these quadrics with order bound (the source); slabs for all entire data, where I found no statement on the order in arXiv:1602.01823 (keyword search); ellipsoidal cylinders for ρ < 1 without order bound (arXiv:1602.02837).
- **New in the claim:** the order bound for 1−β/2 ≤ ρ < ∞ on every nonhyperbolic quadric other than an ellipsoid. With [AR+] for ρ = ∞ this answers the question as posed, including the order clause.
- **A remark the author should add.** In the plane the result follows from a classical theorem on differences, attributed to Whittaker: for entire g of order ρ, F(w+1)−F(w) = g(w) has an entire solution of the same order. I saw this only in a secondary abstract, so the exact statement needs a proper reference. For the strip |x|<1 put h = ½(F(t+ix)+F(t−ix)) for data even in x, which needs F(t+i)+F(t−i) = 2f. With F(t) = E(t+i)−E(t−i) this is E(t+2i)−E(t−2i) = 2f. The odd part is similar, and the parabola follows by the squaring map, which halves orders. So the strip and the planar parabola should not be advertised as new without checking this. The agreement is also an independent confirmation of the theorem in d = 2. The method does not extend to elliptic sections.

## 2. Order bookkeeping

- Only order is claimed, nothing on type. The final step gives sup_{|x|≤A}|h| ≤ C_M exp(A^{ρ_{M−1}}) for **one** h and every M. That is exactly order ≤ ρ, and infinite type at order ρ is allowed.
- ρ = 0 and 0 < ρ < ρ_c (ρ_c = ½ in A, 1 in B) are taken from Theorem 2 of the source, applied to the normal form. After completing squares β = 1 in A and β = 0 in B, so the thresholds match. The borderline ρ = ρ_c is in the new part, and it is why infinitely many factors are used.
- Case C: the loss is polynomial in the degree, so ρ is preserved for every ρ, including 0. Case D follows from B by x → ix.
- Passage ℝ^d → ℂ^d: (e√2·A)^N/(8A)^N ≤ 0.49^N, fine. The quotient bound on circles |u| = 1, 2, 3 is right: two roots cannot spoil three circles.

## 3. Lemma 1, Lemma 2, Proposition 3

- Lemma 1: with e^S = 8T the commutator is ≤ C(T²|λ|/N² + T²|ζ|/N)E, because only degrees ≥ N−1 enter. N ≥ CN_c makes it small. The right side sees only degrees ≤ n+2, where Q = 1. Correct.
- Lemma 2, growth step: e_k′ ≤ (2κ_k/r)e_k + 2‖u_k′‖‖g_k‖ uses W′ ≥ 0 and 0 ≤ B ≤ κ_k²/r². The weight removes 2max(k,N)/r and leaves 2p/r. The three source terms, with the weight ratio (4T/r)², are ≤ CN_c/r by N ≥ N_c. The bound on 𝒳 with factor r^{−2} uses Σ(1−pω_i²) = 0. Correct. Gronwall gives T^{C(1+N_c)}, with no T^{Cn}.
- Initial value: R1.
- Proposition 3: sup|φ_k| ≤ e^{N_c}; T^{k−n}|c_k/c_n| ≤ 2^k e^{C(1+N_c)} by the binomial bound; 2^k against 4^{−k} converges. Correct.
- **By hand, the simplest cases.** Parabola, ζ = 0: H = cosh(√λ r)cos(√λ y)/cosh√λ, of size e^{C T√|λ|} with |(x,z)| ~ T²/2. This is the claimed factor. Round section, λ = 0: u_n = r^n and H/c_n = r^nY(y) = Y(x), of size A^n = T^{2n} up to 2^n. So the power T^{2n} is attained and cannot be lowered.
- Numerically (`t3_modes.py`, round, p = 3, n ≤ 60, T ≤ 40, |λ| ≤ 900): (log|u_n(T)| − n log T)/(1+T√|λ|) ≤ 0.98.

## 4. Lemma 5

- The solution exists and is holomorphic in (λ,ζ) wherever the form is coercive, and that covers the whole region swept. The Dirichlet resonances lie on the negative axis, which is never touched. The zeros of c_n satisfy λ = iζ(2j+p) with j ≤ n−2 and are excluded by Λ ≥ 2R(2n+p).
- Decay between two rays: Re(σ_iλ)^{s_i} ≤ −½(σ_i|λ|)^{s_i} for |π−|arg λ|| ≤ π/(3s_m), against growth e^{C√|λ|} from Proposition 3 at a fixed point. As s_i ≥ 1 > ½, the arcs at infinity vanish.
- C₀(θ) may grow as θ decreases. So Λ should be increased first and the angle opened afterwards. The stated moves allow this order. Worth one sentence.
- R can be decreased at fixed Λ: the integrand in ζ is holomorphic in 0 < |ζ| ≤ R and the conditions are monotone in R. Any two pairs are connected.

## 5. Proposition 6 and Lemma 8

- Powers of K: moment K^{2k+2e+κ}, ζ-circle K^{−(κ−2e)}, λ-contour K^{−2(k+2e)}; the sum is 0. What remains is (T²/η)^{k+κ}T^{2n}η^{−n/2} ≤ (T²/η)^D in A, and (T²/η)^{D/2} in B. Correct. The constants do not involve the σ's, as claimed.
- (5.1) is consistent: a_i > 0, a_i strictly decreasing, 2ρ_c/ρ_i + a_i < 2. So odd s_i with γ_i < 1 exist.
- With the chosen η, σ_{i′}Λ ≤ K^{a_{m+1}−a_{i′}} ≤ 1 for all i′ ≤ m+1, so P ≤ m+1, uniformly in ε_{m+1}.
- Region D ≥ A^{ρ_m}: (T²/η)^{D/2ρ_c} ≤ C^{D}(log K)^{CD}K^{D/ρ_{m+2}}, against |b| ≤ CD^{−D/ρ_{m+3}}. The gain D^{−δD} beats everything else.
- Region D ≤ A^{ρ_m}: exponent CA^{ρ_m}log(2+A), absorbed by A^{ρ_{m−1}}. The rest exp(−½D^{ρ_{m−1}/ρ_m}) is summable.
- Both regions together give convergence uniform on balls, so each h^{(m)} is harmonic with trace f. Dominated convergence in (c) is valid (fixed index, fixed contour, bounded extra factor). The successive choice of ε_{m+1} has no circularity. Constants depend on m, which is harmless.
- Lemma 7: degrees m = D+μ ≥ D are counted correctly, because s and y are kept as separate variables.

## 6. Tests

- `t1_identities.py` (exact): the intertwining H₁𝒯 = 𝒯𝒪₁ for p = 2, |n| ≤ 3, symbolic λ, ζ; Lemma 8 of [AR+] with its bound for p ≤ 3, n ≤ 2, k ≤ 2, κ ≤ 4. Both pass (3 s).
- Exponentials on the strip |x|<1, by hand: f = e^{at} gives e^{at}cos(ax)/cos a, of order 1. At the resonance a = π/2, −e^{at}(t cos ax − x sin ax) is harmonic, equals e^{at} on x = ±1, and still has order 1. This agrees with the theorem at ρ = ρ_c.
- `t2_strip_sum.py` (own code, 60 digits, illustration only): strip, f = Σ_{κ even} t^κ(κ!)^{−2/3}, order 3/2, one factor exp((K^{−0.7}λ)^s), summed to κ = 160. Trace error at one wall point 3·10⁻³⁷ (s = 5) and 3·10⁻³⁴ (s = 9). Growth on x = 0:

  | t | log f | log\|h\|, s=5 | log\|h\|, s=9 |
  |---|---|---|---|
  | 4 | 5.49 | 6.16 | 6.22 |
  | 8 | 15.42 | 14.91 | 15.53 |
  | 16 | 43.2 | 53.7 | 50.8 |

  The row t = 24 of the output has not converged and is not used. The growth stays close to that of f, and larger s is better at t = 16. This is not a proof of an order: it is one set of data and three radii.
- I did **not** compute a summed solution on a paraboloid.

## 7. Dependence on [AR+]

Used: Lemmas 1, 2, 3, 8, and the existence parts of Propositions 4, 6, 6′, Lemma 5 and Proposition 9 (traces). Both AI referees of [AR+] confirmed all of these for every normal form, so using only the confirmed part changes nothing. The growth bounds of [AR+] are not used; they are replaced here. The first two changes needed, θ < π/3 and holomorphy, are correctly justified: |E+λ𝒱| ≥ c_θ(E+|λ|𝒱), and Lax–Milgram for a coercive form polynomial in the parameters. If [AR+] had an error, this theorem would fall in cases A and B for ρ ≥ ρ_c. Theorem 2 of the source for small ρ is quoted, not reproved.

## 8. Literature (brief, 25 December 2026)

arXiv API (Render, newest item 14 November 2026; "entire data" with Dirichlet, which returned nothing relevant), OpenAlex (28 hits, read by title), Crossref, zbMATH Open, Zenodo, and web searches, one restricted to arxiv.org, zenodo.org and hexagonmath.org. Nothing after arXiv:2404.16735 that answers its question was found. An empty result is weak evidence. Not reached or not read: Armitage 2004, Whittaker's original, Gardiner–Render 2018 and 2024 (titles only), the journal version of the source; no hexagonmath.org page came back.

## 9. Not checked

- The proofs in [AR+] beyond reading and the exact spot checks above; Theorem 1 of [16], on which the source's Theorem 2 rests.
- The author's two scripts were read, not rerun.
- Numerics for p ≥ 2 with coupled modes, for ζ ≠ 0, and for the successive choice with several factors.

## Files

`t1_identities.py` (3 s), `t2_strip_sum.py 160` (under 3 min), `t3_modes.py` (1 s); run with `ulimit -v 1000000`. Python with sympy, numpy, mpmath.
