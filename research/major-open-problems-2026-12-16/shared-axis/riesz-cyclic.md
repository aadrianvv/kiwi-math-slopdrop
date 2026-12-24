# Shared-axis interpolation for a lattice fundamental domain with interval fibres

Research note, 16 December 2026. [The paired proof](riesz-pairing.md) stands independently. The result here concerns only a **single** lattice fundamental domain A, not an arbitrary lattice multitile. The hypotheses on the other three domains are explicit; no geometric tiling obstruction is asserted.

## Theorem and normalization

Let
    A={(x,t): x∈X⊂R^p, α(x)≤t≤β(x)},
    Q={(y,t): y∈D⊂R^q, ℓ(y)≤t≤r(y)}
be bounded measurable sets with bounded measurable endpoints; assume α<β almost everywhere on X and ℓ≤r on D. Suppose A is a fundamental domain up to null sets for a full-rank lattice in R^p×R_t having a nonzero vertical lattice vector. Assume X, D and Q have exponential Riesz basis sets Γ_X,Γ_D and Σ_Q respectively. Then the shared-axis body
    K={(x,y,t):x∈X, y∈D, α(x)+ℓ(y)≤t≤β(x)+r(y)}
has an exponential Riesz basis. In particular, for convex bodies this is a Minkowski sum in the two coordinate subspaces sharing the t-axis.

Let T>0 be the least positive vertical lattice period. The primitive vector (0,T) extends to a lattice basis, whose other members project to a basis of R^p. After a linear change of x coordinates, the lattice is
    L={(h,T(k+ζ·h)): h∈Z^p, k∈Z}
for some ζ∈R^p. Transform Γ_X accordingly by inverse transpose. Working in these normalized coordinates, choose Σ' from Σ_Q by a uniform vertical perturbation at most δ, at distance at least δ from (1/T)Z, with 0<δ<1/(2T) small enough to preserve the basis on Q. Then the desired set is the disjoint union
    Λ₀={(m−nζ,γ,n/T):m∈Z^p, n∈Z, γ∈Γ_D},
    Λ₁={(κ,η,λ):κ∈Γ_X, (η,λ)∈Σ'}.
Undo the coordinate change contragrediently. The perturbation and separated-set Bessel arguments of [the paired proof, §1](riesz-pairing.md) apply directly: if |t|≤R on Q and U is original synthesis, ‖U'−U‖≤‖U‖(exp(2πRδ)−1) by the phase series, chosen below 1/‖U^{-1}‖. The admissible shifts exist by δ<1/(2T). Both factors in Λ₁ are separated by the lower Riesz estimates on bounded domains. Their product is separated, and hence Bessel on K by the smooth-majorant Gram argument. Real frequencies need not be a lattice.

## 1. Rows and grid analysis

Let C=[0,1)^p. For almost every s∈C enumerate the offsets h with s+h∈X. Their number d=d(s) is bounded by the fixed finite number d_* of integer translates of C meeting X, since X is bounded. It is positive almost everywhere by the tiling argument below. For such an offset h, write α_h=α(s+h), β_h=β(s+h). The fundamental-domain assumption says that for a.e. (s,u)
    Σ_{h:s+h∈X} Σ_{k∈Z} 1_{[α_h,β_h]}(u+Tζ·h−kT)=1.
Indeed this is the lattice periodization at (s,u) after relabeling h,k. Thus after shifts Δ_h=−Tζ·h modulo T these row intervals tile the line once by T-repetition. Almost every s has this property for a.e. u by Fubini.

Choose the representative Δ_h making α_h+Δ_h lie in [0,T), and label the d offsets by increasing shifted left endpoint A_i=α_i+Δ_i. No two left endpoints coincide, by positive lengths and single coverage. Put B_i=β_i+Δ_i. Extend indices periodically by A_{i+d}=A_i+T, B_{i+d}=B_i+T, Δ_{i+d}=Δ_i+T, repeating h_i,α_i,β_i. Exact tiling gives B_i=A_{i+1} for every i: any gap or overlap between consecutive positive intervals would have positive measure. All choices are measurable by a finite list of offsets, floors and comparisons. In particular Σ_{i=1}^d (β_i−α_i)=T.

For a zero-extended f∈L²(K) define on C×D×[0,T)
    Pf(s,y,u)=Σ_{i∈Z} f(s+h_i,y,u−Δ_i).
The occupied intervals for u are [A_i+ℓ(y),B_i+r(y)]. The two endpoint sequences increase, so the occupied indices form a contiguous run; the intervals cover because consecutive intersections are [B_i+ℓ(y),B_i+r(y)]. The run length is uniformly bounded by a constant M, since A_i∈[0,T) for the first d rows, 0<β_i−α_i≤T, ℓ,r are bounded and consecutive periods differ by T. For example M=d_*(5+2ceil(R₀/T)) suffices when |ℓ|,|r|≤R₀. Endpoint conventions have no effect by Fubini. No positive lower bound on individual row lengths is needed.

Summing squared slots and integrating over (s,y,u) gives ‖f‖², because for a fixed residue i mod d the translated [0,T) intervals in t partition the line. Hence P is bounded by √M and onto. One bounded right inverse R chooses each occupied slot equal to the given value divided by the run length; the unique representative u=t+Δ_i modulo T makes this a measurable prescription at every physical row point up to null sets.

Fourier analysis at Λ₀ is analysis of Pf in u by the ordinary period-T Fourier series, followed in mode n by multiplication by exp(2πi nζ·s), then Fourier series in s at m and Riesz analysis in y at γ. Indeed
    (m−nζ)·(s+h_i)+(n/T)(u−Δ_i)
    ≡ m·s−nζ·s+(n/T)u      mod 1.
The composed operator B₀ from L²(C×D×[0,T)) onto the base sequence space is a bounded isomorphism by Parseval and the hypotheses. Thus base analysis is B₀ P.

## 2. A single copy of L²(X×Q) as the kernel

Write H_i(y,v)=H(s+h_i,y,v) for H∈L²(X×Q), extended by zero off Q and periodic in i mod d for this notation. Define f=JH by
    f(s+h_i,y,t)=H_i(y,t−β_i)−H_{i−1}(y,t−α_i).
The two translated fibre intervals are contained in [α_i+ℓ,β_i+r]. For the edge i→i+1 of an occupied run write u=B_i+v with v∈[ℓ,r]. The row coordinates at its ends are v+β_i and v+α_{i+1}, respectively, and the contributions of H_i(y,v) cancel. This describes *every* adjacent edge by B_i=A_{i+1}. For given base row i mod d and v there is exactly one period shift with u=B_i+v∈[0,T), proving the integral of the squared edge values equals ‖H‖². This holds even for d=1: distinct period slots remain different vertices on a finite run, not a cycle.

Pointwise, signed edge differences identify the edge space of each finite path with the zero-sum vertex space. Each edge coordinate of the inverse is a sum of the vertex values on one side. The direct norm is at most 2, and the inverse at most M by Cauchy–Schwarz. These finite measurable formulas, integrated with the preceding slot and edge identities, show J is a bounded isomorphism of L²(X×Q) onto ker P.

## 3. Extra analysis and the cyclic matrix

Analyze H(x,·,·) on Q at Σ' for a.e. x; this is a bounded isomorphism
    L²(X×Q) → ℓ²(Σ'; L²(X)).
For each (η,λ), group x into the d(s) rows and let Ĥ_i denote the resulting coefficients. Analysis of JH in y,t gives the row values
    e^{−2πiλβ_i} Ĥ_i − e^{−2πiλα_i} Ĥ_{i−1}.
Unlike the finite-run incidence in §2, this is now a **weighted cyclic** difference on d coordinates. It factors as the unitary diagonal with entries exp(−2πiλβ_i) times I−U, where
    (Uv)_i=exp(2πiλ(β_i−α_i))v_{i−1}.
The unitary weighted cyclic shift satisfies U^d=exp(2πiλT)I. Its difference inverse is
    (I−U)^{-1}=(I+U+⋯+U^{d−1})/(1−exp(2πiλT)),
with norm at most d_*/(2 sin(πTδ)), uniformly in s and (η,λ). Equivalently the cyclic difference matrix determinant has modulus |1−exp(2πiλT)|. The inverse is measurable via the finite ordering partition in §1. Integration in s uses the exact identity ∫_X |v(x)|²dx=∫_C Σ_{i=1}^{d(s)} |v(s+h_i)|²ds. Thus this row operator gives a bounded isomorphism on the entire coefficient space, even though the number and ordering of rows vary with s.

Finally analyze the resulting functions on X at Γ_X separately for each (η,λ). This is another bounded isomorphism and completes analysis of JH at Λ₁, denoted B₁J. In the bounded coordinates f=Rg+JH, the full analysis is
    (g,H) ↦ (B₀ g, B₁R g + B₁JH).
The off-diagonal is bounded by the Bessel estimate; the diagonals are isomorphisms. Thus the claimed exponential system is a Riesz basis.

### Remarks on scope

The theorem permits iteration only when the new inputs have the stated bases and a genuine one-fold lattice fundamental domain is available on the peeling side. It does not infer a basis for X from A. For the paired model A={(x,t):x∈P₃, |t|≤1−‖x‖∞}=P₄ is a checkerboard fundamental domain with T=2 and ζ=(1/2,1/2,1/2) after the harmless vertical normalization, and Γ_X consists of the two parity cosets. The direct two-row proof does not rely on this remark.
