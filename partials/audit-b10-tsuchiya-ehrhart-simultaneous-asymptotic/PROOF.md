> **ID:** `Audit B10` · **Category:** Partial Theorem
> **Field:** Discrete geometry and tilings · **Source Year:** 2015
> **Target / Source:** [Tsuchiya (2015), Conj. 2.6 (arXiv:1501.02138v3)](https://arxiv.org/abs/1501.02138v3)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/REPLAY.md`](checks/REPLAY.md); sanity-only) · Lean 4 not started
> **Supporting Proofs:** [`supporting/root-tsuchiya-proportional-airy.md`](supporting/root-tsuchiya-proportional-airy.md), [`supporting/root-tsuchiya-upper-end-airy.md`](supporting/root-tsuchiya-upper-end-airy.md), [`supporting/analytic-tsuchiya-gamma-window.md`](supporting/analytic-tsuchiya-gamma-window.md), [`supporting/analytic-tsuchiya-growing-gap.md`](supporting/analytic-tsuchiya-growing-gap.md)
> **Scope & Prior-Work Credit:** Tsuchiya (2016) proves $`r\in\{1,2,3,d-3,d-2\}`$ and all even $`d-r`$, gives the sufficient condition of Prop. 2.7 and checks it by computer for $`d\le1000`$; retained scope: an ineffective $`d_0`$ such that the conjecture holds for all $`d\ge d_0`$ and all $`r`$ (the range $`1000<d<d_0`$ and the full conjecture remain open).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/audit-b10.md)

---

# The two remaining low-index regimes for Tsuchiya's sharp bound

## Statement

**Setup and notation.** For a $`d`$-dimensional lattice polytope $`P\subset\mathbb R^d`$ write its Ehrhart polynomial as $`\sum_{r=0}^d g_r(P)k^r`$. Let $`\mathrm{stirl}(d,i)`$ be the Stirling numbers of the first kind, $`\prod_{i=0}^{d-1}(z-i)=\sum_i\mathrm{stirl}(d,i)z^i`$. For an integer $`i`$ let $`C^d_{r,i}=[z^r]\,(z+i)(z+i-1)\cdots(z+i-d+1)`$, and for $`d\ge3`$ put

```math
N_{r,d}=\min\{C^d_{r,i}:\ \lceil (d-1)/2\rceil\le i\le d-2\}.
```

In the notation used below, $`A_d(y)=\prod_{j=0}^{d-1}(y+j)`$ and $`Q(y)=[z^r]A_d(y+z)`$, so that $`C^d_{r,i}=Q(i-d+1)`$: the index range $`\lceil(d-1)/2\rceil\le i\le d-1`$ corresponds to the integer samples $`y`$ from $`\lceil(1-d)/2\rceil`$ to $`0`$, and $`y=0`$ ($`i=d-1`$) is excluded from $`N_{r,d}`$.

**Source.** [Tsuchiya, *Best possible lower bounds on the coefficients of Ehrhart polynomials*, arXiv:1501.02138v3](https://arxiv.org/abs/1501.02138v3) (Eur. J. Combin. 51 (2016)), Conjecture 2.6 (p. 10): for $`d\ge3`$ and $`r=1,\dots,d-2`$,

```math
g_r(P)\ \ge\ \frac1{d!}\Bigl((-1)^{d-r}\mathrm{stirl}(d+1,r+1)+(d!\,\mathrm{vol}(P)-1)\,N_{r,d}\Bigr),
```

and the bound is best possible for every volume. Tsuchiya proves it when $`r\in\{1,2,3,d-3,d-2\}`$ or $`d-r`$ is even (his Corollary 2.5), proves it for odd $`d-r`$ whenever the sequence $`(C^d_{r,i})_{\lceil(d-1)/2\rceil\le i\le d-1}`$ satisfies the condition of his Proposition 2.7 (there is $`t`$ with $`\lceil(d-1)/2\rceil+1\le t\le d-1`$ such that $`C^d_{r,i}\ge C^d_{r,i-1}`$ for $`t\le i\le d-1`$ and $`N_{r,d}=\min_{\lceil(d-1)/2\rceil\le i\le t-1}C^d_{r,i}=\min_{\lceil(d-1)/2\rceil\le i\le t-1}(-|C^d_{r,i}|)`$), and reports that this condition holds for all $`d\le1000`$ by computer.

**Theorem (eventual simultaneous version).** There is $`d_0`$ such that for every $`d\ge d_0`$ and every $`1\le r\le d-2`$ the inequality of Conjecture 2.6 holds and is best possible for every volume. No value of $`d_0`$ is derived; the range $`1000<d<d_0`$, and hence the full conjecture, remain open.

**Regime map.** Along any sequence $`d\to\infty`$ with odd $`g=d-r\ge3`$ (even gaps are Tsuchiya's), pass to a subsequence in one of the following regimes; each is proved in the indicated place, and a counterexample sequence would contradict one of them (sequence compactness), which gives $`d_0`$.

| Regime | Where |
|---|---|
| $`\kappa=r/(\log d)^2\to0`$ (includes bounded $`r`$) | this file, "Vanishing κ" |
| $`\kappa\to\kappa^*\in(0,\infty)`$ | [`supporting/analytic-tsuchiya-gamma-window.md`](supporting/analytic-tsuchiya-gamma-window.md) |
| $`\kappa\to\infty`$, $`r/d\to0`$ | this file, "Divergent κ" |
| $`r/d\to\rho\in(0,1)`$ | [`supporting/root-tsuchiya-proportional-airy.md`](supporting/root-tsuchiya-proportional-airy.md) |
| $`r/d\to1`$, $`g\to\infty`$ | [`supporting/root-tsuchiya-upper-end-airy.md`](supporting/root-tsuchiya-upper-end-airy.md) |
| $`g`$ bounded (indeed $`3\le g\le c\,d^{1/3}`$) | [`supporting/analytic-tsuchiya-growing-gap.md`](supporting/analytic-tsuchiya-growing-gap.md) |

The supporting files use an equivalent sufficient criterion derived from Hibi's inequalities (proved in `analytic-tsuchiya-growing-gap.md`, §1); this file uses Tsuchiya's Proposition 2.7. Both reduce to: a negative interior sample of $`Q`$, above which $`Q`$ is negative up to its largest zero, whose absolute value dominates every positive sample farther inward.

## Reduction

Let A_d(y)=∏_{j=0}^{d−1}(y+j) and Q(y)=[z^r]A_d(y+z). The relevant samples are the integers from ceil((1−d)/2) to 0; y=0 is the outside-most sample, excluded from the minimum. We work with d−r odd. By Proposition 2.7 in arXiv:1501.02138 (also see the signed sampling argument in analytic-tsuchiya-gamma-window.md), it suffices to find a negative interior sample above which Q is negative until its greatest zero, and whose absolute value dominates all positive samples farther inward. Above its greatest zero Q increases since it is a positive multiple of a product of positive, strictly increasing factors. More precisely choose t as the first grid point above the greatest zero. The minimum over the lower prefix must then be negative and equal minus the maximum absolute value there; the selected witness ensures this. The restriction to the grid is essential.

(Detail added in the verification campaign. For $`r\ge1`$ and $`y\ge0`$, $`Q(y)`$ is an elementary symmetric function of the positive numbers $`y,\dots,y+d-1`$ or of $`1,\dots,d-1`$ at $`y=0`$, hence positive; so the greatest zero is negative and $`t\le0`$, i.e. $`t\le d-1`$ in Tsuchiya's index. Samples between the witness and $`t-1`$ are negative, and every positive sample in the prefix lies farther inward than the witness, so the prefix minimum is at most the witness value, which is at most minus every positive prefix value; hence the prefix minimum equals the prefix minimum of $`-|Q|`$. Values at $`t,\dots,-1`$ are at least the value at $`t-1`$, so the prefix minimum is also $`N_{r,d}`$. The witness is interior ($`y\le-1`$), which gives $`t\ge\lceil(1-d)/2\rceil+1`$.)

## A barrier and a circle comparison used in both proofs

For real-rooted p, write φ_p(x)=Σ 1/(x−λ_i) above all roots, and δ=1/φ_p(x). Above the roots at b=x−δ, put a_i=1/(b−λ_i). Then φ_p(b)−1/δ=δΣ a_i²/(1+δa_i) and φ_p(b)−φ_(p′)(b)=Σ a_i²/Σ a_i. The second difference is at least the first: these are means of a_i with weights a_i and a_i/(1+δa_i) respectively, and their weight ratio is increasing with a_i. This proves φ_(p′)(b)≤φ_p(x); iteration, using monotonicity in x if the next step is smaller than the natural step, bounds the rth derivative's greatest root by x−r/φ_p(x).

On a fixed circle of radius R compare an existing point y and successive inward grid points via
  |A_d(w−1)/A_d(w)|=|(w−1)/(w+d−1)|,  w=y+R exp(iθ).
Cancellations or zeros are interpreted by the product identity. At the circles used below, the starting sample has |y|+R=o(d), so every one of the first o(d) steps has ratio o(1) provided its index stays o(d). For remaining steps the ratio is ≤1 until Re w<1−d/2. Such violating steps are confined to the last O(1+R) indices near the exact center of A_d, each with ratio ≤1+O((1+R)/d). If R grows so large that their total exp(O((1+R)^2/d)) bound is not O(1), then the preceding Θ(d) steps with y between −d/8 and −d/4 have ratio ≤1/2, overwhelming exp(o(d)). In particular, after any prescribed initial o(d) steps with small ratio, an arbitrary farther inward point has product modulus at most that small ratio product times the starting product modulus (or a factor 2 allowance). This holds uniformly on the same circle, not just at a single saddle.

## Vanishing κ=r/(log d)^2

Let L=log d, τ=r/L, κ=r/L²→0, r≥1, and y=a−τ; take R=τ. Normalize Q by Γ(d)d^(a−τ) L^r/r!. For |z|=τ and a in a fixed complex compact,
  A_d(a−τ+z)=Γ(d)d^(a−τ+z) f(a−τ+z)(1+O((1+τ)^2/d)),  f=1/Γ.
The analytic identity extends across reciprocal-Gamma zeros; the error is in the positive-large-argument Gamma ratio. The normalized extraction T(H)=[z^r]e^(Lz) H(z−τ)/(L^r/r!) has centered moments 1, 0, −κ in degrees zero, one, two, including r=1. In angle x=√r θ the normalized absolute Cauchy weight is bounded by C exp(−c x²) by Stirling's bound and 1−cosθ≥2θ²/π². Since |z−τ|≤√κ |x|, use third-order Taylor remainder ≤C |z−τ|³ exp(C(1+|z−τ|) log(2+|z−τ|)) for entire f uniformly on compact a. Integration gives O(κ^(3/2)); for example bound the exponential by exp(C+C√κ|x|+Cκ x²). The uniform Gamma ratio error O((1+τ)^2/d)=o(κ) since κ≥L^-2. Thus, locally uniformly complex with first derivative, the normalized coefficient is f(a)−κ f''(a)/2+o(κ).

The two greatest real roots have a-coordinates u0=κγ+o(κ) and u1=−1+κ(γ−1)+o(κ), from f''(−j)/(2f'(−j))=γ−H_j. There are no rogue roots above them: the barrier at y=1 gives a≤1+τ−r/H_d=1+O(κ), and compact uniform convergence and simple zero localization apply. Their interval has length 1+κ+o(κ), and the polynomial is negative there. Choose a grid sample a_s in [u1+κ/4,u0−κ/4], possible by length >1. It is an interior sample, since a_s≤O(κ) whereas τ/κ=L. By compact convergence and first-derivative comparison at the simple roots its normalized absolute value is ≥c κ. Any positive sample at or below u0 is at least one grid step inward from a_s. The circle comparison gives O((1+τ)/d) times the absolute angle integral at a_s, whose normalized size is O(1) by the same uniform majorant. This is o(κ). Hence the original-grid condition holds.

## Divergent κ with r/d→0

Since r→∞, define A>0 uniquely by r=H²/J, where H=Σ (A+j)^−1, J=Σ (A+j)^−2, K=Σ (A+j)^−3, all 0≤j<d. This ratio increases strictly from 1 to d, since (H²/J)'=2H(HK−J²)/J²>0. Put R=H/J and y0=A−R. Here A→∞ and A/d→0. Indeed bounded A gives r=O(log²d), uniformly even near 0 by separating j=0. If A/d stays bounded below, r/d stays bounded below by the ratio of minimum and maximum reciprocal summands squared. Consequently H~log(d/A)→∞, J~1/A, K~1/(2A²), R~AH=o(d) and r~AH². These follow from integral comparison. For bounded real s take y=y0+s A^(1/3), B=A+s A^(1/3). Write the Cauchy normalized integral with phase
  Φ(θ,s)=Σ log(1+R(e^{iθ}−1)/(B+j))−irθ
and factor A_d(B)/(2π R^r). The branch of log is taken only for small angles where its argument is close to 1; the global integrand is the product without a logarithm. Put v=Hθ, t=A^(1/3)v. At s=0 the first two θ derivatives are exactly zero. In v the third derivative at zero is i(2r−2R³K)/H³=−i A(1+o(1)); in t, at bounded s, the first derivative tends to −is, second tends to zero, and third tends to −i. These follow by expansion of e^(iθ) and H(B)=H−(s A^(1/3))J+O(A^(2/3)K). More generally on |v|≤δ for sufficiently small absolute δ, Taylor control follows by |R(e^(iθ)−1)|≤C A |v| and Σ (B+j)^−k = O(A^(1−k)) for k≥2. All order ≥3 v derivatives up to any fixed order used here are O(A); the linear log term contributes O(A) as well since R H(B)/H^k=O(A) for k≥2. The imaginary part is odd in v. Thus on T≤|t|≤δ A^(1/3) the derivative of the imaginary phase has magnitude ≥c t² and second derivative O(|t|) when T is large depending on the compact s-range: expand the imaginary derivative through v² with error O(A v⁴), and the second derivative through v with error O(A|v|³).

For absolute size set c=cosθ. The real log product is one half the sum of logs of 1+2u_j(c−1), u_j=R(B+j−R)/(B+j)^2. It is concave in c; its slope at c=1 vanishes if s=0 and is O(A^(1/3)H²) in general, by R[H(B)−H]−R²[J(B)−J]. Its negative second derivative has magnitude comparable to AH⁴ on |θ|≤δ/H: use |u_j|=O(H²), Σu_j²=O(AH⁴), and u_j≈−R²/(B+j)^2 for j≤A. Thus the local modulus is bounded by exp(C A^(−1/3)t²−c_1 A^(−1/3)t⁴), at most a fixed constant. By concavity it is unimodal as a function of |t|, so its total variation is bounded. At |θ|=δ/H, both the negative log modulus and the positive log slope in c have orders at least A and AH² respectively. Supporting-line extrapolation gives the bound exp(−c_δ AH² θ²) on the entire far arc, since 1−cosθ≥2θ²/π². The same holds for any single omitted factor, as the omitted slope at c=1 is O(H²) and the remaining squared slopes still have the same size. This bound avoids any dependence on the possible extreme growth of H relative to A.

For the bounded-t convergence differentiated in s, the extra factor is
  F=A^(1/3)Σ[(B+j+Z)^−1−(B+j)^−1],  Z=R(e^(iθ)−1),
which tends to −it uniformly on bounded t; on the local arc F=O(|t|) and its t derivative is O(1) by the reciprocal bounds. On the far arc, differentiate the product directly, avoiding poles from any zero factor. Each differentiated normalized factor has absolute value A^(1/3)|Z|/(B+j)^2, and the remaining product is the omitted-factor product bounded above. Summed prefactor O(A^(1/3)H|θ|)=O(|t|), absorbed by the far gaussian in t, with t=H A^(1/3)θ.

Integration by parts in t against the imaginary phase on its intermediate arcs yields O(T^-2) for the integral tails, from bounded variation of the modulus, |φ'|≥c t² and |φ''|=O(|t|). With the s derivative factor F, the same computation gives O(T^-1): the product derivative terms from F′ are integrably O(t^-2), those from the modulus variation contribute O(T^-1) by bounded total variation, and the denominator derivative likewise gives O(T^-1). Far exponential tails vanish by previous bounds. On bounded t the phase tends to −i(t³/6+s t). It follows uniformly in C¹ on bounded real s that
  Q(y) R^r H A^(1/3)/A_d(B) → 2^(1/3) Ai(2^(1/3) s).
The real derivative barrier at A gives exactly y≤A−r/H=A−R for the greatest root. Together with C¹ convergence this localizes that greatest root near the largest Airy zero and shows there is exactly one root above any fixed interior point of the first negative Airy lobe and below the barrier. Choose a grid sample y_s near a fixed interior point of this lobe. It exists since the s-mesh is A^-1/3 and is an interior sample since R≫A. Its value has modulus ≥c A_d(B_s)/(R^r H A^(1/3)). There are no positive inward samples until at least c A^(1/3) integer steps below y_s (take a fixed compact negative segment around the witness). At least those many initial inward ratios are o(1) uniformly in θ, and all later products are bounded by the initial small factor times the product at the witness, by the circle comparison. The absolute angle integral at the witness is O(A_d(B_s)/H), from the bounded local magnitude on |θ|≤δ/H and the far gaussian. Multiplying by the inward exponential loss beats the polynomial loss A^(1/3) against the witness. This verifies the sampled condition in the divergent lower regime as well.

## Combined scope

Combined with compact positive κ, proportional r/d in a compact subinterval of (0,1), and the upper-end proof for r/d→1 (bounded gaps and divergent gaps separately), sequence compactness gives one dimension threshold beyond which every coefficient index satisfies the sharp bound. No numerical threshold has been derived. The source checks d≤1000; this is not by itself joined to that finite range. No all-dimension solution is claimed.

> **Supporting packet map:** Compact-positive-parameter regime is in [`supporting/analytic-tsuchiya-gamma-window.md`](supporting/analytic-tsuchiya-gamma-window.md); growing-gap and Airy regimes are in [`supporting/analytic-tsuchiya-growing-gap.md`](supporting/analytic-tsuchiya-growing-gap.md), [`supporting/root-tsuchiya-proportional-airy.md`](supporting/root-tsuchiya-proportional-airy.md), and [`supporting/root-tsuchiya-upper-end-airy.md`](supporting/root-tsuchiya-upper-end-airy.md). Simultaneous eventual coverage only; no explicit finite cutoff is claimed.

## Prior work and what is new

- [Tsuchiya, arXiv:1501.02138v3](https://arxiv.org/abs/1501.02138v3) (Eur. J. Combin. 51 (2016)): Conjecture 2.6; Corollary 2.5 (the cases $`r\in\{1,2,3,d-3,d-2\}`$ and all even $`d-r`$); Proposition 2.7 (sufficient condition for odd $`d-r`$); Lemma 1.1 (sharpness examples); computer verification of the Proposition 2.7 condition for $`d\le1000`$.
- Henk–Tagami, *Lower bounds on the coefficients of Ehrhart polynomials*, Eur. J. Combin. 30 (2009) (arXiv:0710.2665): the bound with $`M_{r,d}`$ and its sharpness for $`r\in\{1,2,d-2\}`$; Hibi's inequalities for $`h^*`$-vectors (used in the supporting files' pairing criterion).
- Root-barrier for repeated derivatives of real-rooted polynomials: Marcus–Spielman–Srivastava (finite free convolutions); proved directly in the "barrier" paragraph above.
- Standard asymptotics: Stirling's formula and the reciprocal Gamma function, the Airy integral and saddle-point/integration-by-parts estimates; the bulk zero distribution of repeated derivatives of equally spaced polynomials is not claimed (see the proportional file).
- What is new: the verification of Tsuchiya's sufficient condition (or the equivalent Hibi pairing criterion) in every asymptotic regime of $`(d,r)`$ simultaneously, hence Conjecture 2.6 for all sufficiently large $`d\ge d_0`$ (ineffective).
- Searches (December 2026 campaign): web searches for Tsuchiya's Conjecture 2.6, "best possible lower bounds" Ehrhart coefficients and later citing work; arXiv API title/abstract queries "Ehrhart coefficients" + lower bound. No resolution of Conjecture 2.6 beyond Tsuchiya's cases was found (negative search result, not a priority certificate).

## Reproducibility

The proof uses no computation. A `SANITY-ONLY` exact check of Tsuchiya's Proposition 2.7 condition for all odd gaps, [`checks/tsuchiya_prop27_check.py`](checks/tsuchiya_prop27_check.py) (commands and expected output in [`checks/REPLAY.md`](checks/REPLAY.md)), passes for $`3\le d\le500`$ and $`d\in\{1001,1201,1500,2000\}`$; with even gaps included it finds a failure ($`d=9,r=5`$), so the check is not vacuous.
