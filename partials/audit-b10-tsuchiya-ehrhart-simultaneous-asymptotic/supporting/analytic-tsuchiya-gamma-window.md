# B10: sharp Ehrhart bound in the positive reciprocal-gamma window

**Scope.** For every fixed 0<K0<K1<∞, for all sufficiently large d, and all odd gaps g=d-r with K0≤r/(log d)^2≤K1, the sharp inequality in [Tsuchiya Conjecture 2.6](https://arxiv.org/pdf/1501.02138#page=10) holds. This is a new regime of the existing question, not a proof for all d,r; no effective d0 is claimed. Exact source/provenance checks in the B10 notes found no matching public resolution. Even gaps, gap 3, and d≤1000 are prior in the source.

## 1. Sufficient signed grid comparison

Let C=(d−1)/2, P_d(x)=∏_{i=0}^{d−1}(x−C+i), and Q(x)=[z^r]P_d(x+z). The coefficients of the delta-vector expression for d!g_r(P) are a_j=Q(C+1−j). For odd g, Q is odd and a_{d+1−j}=−a_j. Put N=min_{2≤j≤ceil(d/2)} a_j. Hibi's prefix inequalities pair each upper-half delta mass at index d+1−j with unused lower-half mass at an index i≤j; center terms of zero coefficient cause no issue. Singles are at least N, including a_1≥0, and a pair contributes a_i−a_j. It suffices that every positive destination of an inward rise Q(x')>Q(x) (x≥x'≥0 on this grid) have magnitude at most −N: when the destination is nonpositive the rise is at most −N, and otherwise it is at most −2N. The a_0 term is unchanged. The resulting bound is sharp by Tsuchiya's Lemma 1.1.

## 2. Normalized coefficient limit

Write ℓ=log d, κ_d=r/ℓ², τ=r/ℓ, and x=C−τ+a. Define

```math
\mathcal Q_d(a)=\frac{\tau^r\sqrt{2\pi r}}{\Gamma(d)d^a}\,Q(C-\tau+a).
```

Along any subsequence with κ_d→κ∈[K0,K1], this converges locally uniformly in complex a, with derivatives, to

```math
F_\kappa(a)=\frac1{\sqrt{2\pi\kappa}}\int_{\mathbb R}e^{-u^2/(2\kappa)}\,\frac{du}{\Gamma(a+iu)}.
```

Indeed, Cauchy's circle of radius τ gives the product on that circle as Γ(d+v)/Γ(v), where v=a+τ(e^{iθ}−1); this identity also holds across reciprocal-gamma zeros. Uniformly for |v|=O(ℓ), Stirling's formula gives Γ(d+v)/(Γ(d)d^v)=1+O((1+|v|)^2/d). For u=τθ fixed, v→a+iu and ℓτ(e^{iθ}−1)−irθ→−u²/(2κ). On the entire circle, the real part of this phase is at most −c u²/κ_d, from 1−cosθ≥2θ²/π². Since |v|≤|a|+|u| and entire reciprocal gamma has the global growth bound |1/Γ(v)|≤exp(C(1+|v|)log(2+|v|)), the Gaussian supplies a uniform integrable majorant on compact a. The last bound follows from the Euler product, keeping the factors with index ≤2|v| and using quadratic expansion for the tail. The Cauchy prefactor after rescaling is exactly 1/√(2πκ_d); dominated convergence and Cauchy differentiation prove the claim.

The same absolute argument uniformly for real |a|≤Kℓ² (fixed K) gives

```math
|\mathcal Q_d(a)|\le C\exp(C(1+|a|)\log(2+|a|)).
```

Here the Stirling ratio error is uniformly o(1) even with |v|=O(ℓ²), and separate the growth bound using (1+|v|)log(2+|v|)≤C[(1+|a|)log(2+|a|)+(1+|u|)log(2+|u|)].

## 3. Top reciprocal-gamma heat roots are separated by >1

Approximate f(a)=1/Γ(a) by f_N(a)=N^(−a)p_N(a), p_N(a)=a∏_{j=1}^N(1+a/j), the usual Euler product. This convergence passes locally uniformly through the above Gaussian integral: for Re a bounded, for all sufficiently large j, bound the absolute complex factors by

```math
(1+\mathrm{Re}a/j)\sqrt{1+\bigl(\mathrm{Im}a/(j+\mathrm{Re}a)\bigr)^2}.
```

After extracting the bounded real product with N^(−Re a), the logs of the square-root factors sum to O(1+|Im a|) by splitting at j≈|Im a|, with finitely many remaining factors costing a fixed polynomial. Thus each tilted approximant is dominated by exp(O(1+|u|)) times a polynomial on bounded a sets. Its heat transform is, by differentiating the finite Gaussian exponential generating function,

```math
e^{-tD^2/2}f_N(a)=N^{-a}e^{-t(\log N)^2/2}(e^{-tD^2/2}p_N)(a+t\log N).
```

For real simple polynomial roots x_i(t) under backward heat the ODE is x_i'=∑_{j≠i}(x_i−x_j)^(−1), obtained by differentiating the zero identity. A consecutive gap Δ at a time when it is a minimum has derivative ≥2/Δ minus the contributions from other roots; on each side those contributions sum to at most (1/Δ)∑_{k≥1}1/(k(k+1))=1/Δ, with strict inequality for a finite sequence. Thus an initially unit mesh cannot decrease below one, the roots stay real/simple for all finite t, and the ODE continues by bounded speeds. For the top gap D, only one side contributes, and while 1≤D≤1+ε,

```math
D'\ge 2/(1+\varepsilon)-(1+\varepsilon)\sum_{k\ge1}1/(k(k+1))>0.
```

for fixed 0<ε<√2−1. It follows that the top gap is ≥1+min(ε,c t), uniformly in N. The exponential tilt shifts all the roots by the same amount, not their spacing.

Their largest roots stay bounded above after tilt. To see the required elementary barrier, p_t=e^(−tD²/2)p_N yields φ=(log p_t)' and φ_t=−φ''/2−φφ'. For z above roots, φ''>0 and φ'<0. Along z=b+tφ_0(b), b>0, φ cannot first cross upward above φ_0(b), since at equality the derivative is −φ''/2<0. Nor can z hit a root: approaching a first contact would make φ diverge. Hence the tilted top root is at most b+t(∑_{j=0}^N 1/(b+j)−log N)=b−tψ(b)+o(1).

The limit F_κ has infinitely many real roots. For real a→−∞ put A=1−a and B=A−κ log A. Euler reflection gives 1/Γ(a+iu)=Γ(A−iu)sin(π(a+iu))/π. Shift the integration line down by iκ log A (the integrand is entire; on the finite strip the Gaussian dominates the exponential growth at either horizontal end), and write u=v−iκ log A on that line. After division by the positive factor Γ(B)exp(κ(log A)^2/2)/π, the resulting integral is

```math
\frac1{\sqrt{2\pi\kappa}}\int_{\mathbb R}e^{-v^2/(2\kappa)}e^{iv\log A}\frac{\Gamma(B-iv)}{\Gamma(B)}\sin\bigl(\pi(a+\kappa\log A+iv)\bigr)\,dv.
```

The product preceding the sine tends to 1 after removing the Gaussian: Γ(B−iv)/Γ(B)∼B^(−iv), and |Γ(B−iv)|≤Γ(B). Dominated convergence, also using |sin(z)|≤e^{|Im z|} for the displayed sine, makes this e^(κπ²/2) sin(π(a+κ log A))+o(1). It changes sign infinitely often. By locally uniform approximation and the unit mesh, all limit zeros are real and simple. The finite upper barrier and the existence of at least two limit zeros imply that the largest two approximant zeros tend to the largest two limit zeros (Hurwitz on small disjoint neighborhoods and compact exclusion of any others). Thus the gap between the top two roots of F_κ exceeds one. Leading sign above the top root is positive: same for every approximating heat polynomial times positive tilt, then local convergence and no zero there. Therefore F_κ is strictly negative between its top two roots.

## 4. A true lattice witness dominates all relevant positive destinations

Proof by subsequence, avoiding implicit uniformity assumptions. If the asserted compact-κ bound fails arbitrarily far, take such a sequence and pass to κ_d→κ and a limit of the fractional shift of the a-grid (unit mesh). The top open negative interval of F_κ has length >1; choose a point of the limiting grid strictly inside it. Along the sequence there are grid points a_w tending to that point, in the admissible lower-half samples j≥2 because x=C−τ+O(1) and τ→∞. The value 𝒬_d(a_w) is negative and bounded away from zero.

The actual Q has only real simple zeros by Rolle. Its top x-root has a bounded a-coordinate: standard derivative barrier maxroot(P_d^(r))≤w−r/Φ_{P_d}(w), using w=C+b and Φ=∑_{j=0}^{d−1}1/(b+j)=ℓ−ψ(b)+o(1), gives a≤b−κψ(b)+o(1). The locally uniform coefficient limit, this upper bound, and simplicity of the limit top root imply there is exactly one actual root between a_w and the upper barrier, converging to the limit top root. Thus Q has no positive value on [a_w,actual top root]; above that root Q increases with x and cannot give a positive inward-rise destination.

All grid points farther inward than the witness have a≤a_w−1. For a≥−Kℓ², the estimate in §2 bounds the absolute ratio to witness by

```math
C d^{a-a_w}\exp(C(1+|a|)\log(2+|a|))=o(1).
```

uniformly on this region: for bounded a use a−a_w≤−1; further negative a has log(2+|a|)=O(log ℓ)=o(ℓ). For a<−Kℓ² and x≥0 let M count the factors with x−C+i≤0. Then min(M,d−M)≥Kℓ²−O(ℓ) and, by triangle inequality and spacing 1,

```math
|P_d(x+\tau e^{i\theta})|\le \frac{\Gamma(M+\tau+1)\Gamma(d-M+\tau+1)}{\Gamma(\tau+1)^2}.
```

By convexity of logΓ the right-hand side is largest at the smallest allowed shorter side M_*≈Kℓ². Relative to Γ(d), the gamma factor with argument d−M_*+τ+1 incurs exp(−Ω(ℓ³)) by Stirling's estimate or integrating ψ; the other factor grows at most exp(O(ℓ² logℓ)). This remains o(Γ(d)d^{a_w}/√r), the unnormalized circle-integral scale at the witness, so Cauchy's formula again gives o(1) relative absolute ratio. Consequently the negative witness dominates every possible positive destination of an inward rise. Applying §1 contradicts the assumed failing sequence and proves the precise claimed compact-κ window.

No claim is made for κ→0 or κ→∞ here, nor for the original all-d assertion until every regime and the finite-dimensional gap are addressed.
