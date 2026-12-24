# Coupled spectral interpolation by bounded return towers

Research note, 16 December 2026. Positive result for certain nonperiodic shared axes. Both the horizontal index subset and the vertical perturbation can depend on the other frequency.

## Theorem

Let A={(x,t):x∈X, α(x)≤t≤β(x)} and Q={(y,v):y∈D, ℓ(y)≤v≤r(y)} be bounded measurable domains with bounded measurable endpoints and positive fibre lengths almost everywhere over X⊂R^p and D⊂R^q. Suppose A is a fundamental domain up to null sets for the lattice
    L={(h+n u,n a):h∈Z^p,n∈Z},  u∈R^p, a>0.
The normalization is allowed after a horizontal linear change and a linear shear t↦t+θ·x on A, extending the same change to K below. Suppose the base D and Q have exponential Riesz bases with frequency sets Γ_D and Σ_Q.

At almost every x∈X, the top of its A-row contacts the bottom of the next lattice-translated row on the same vertical line, with lattice offset
    ρ(x)=(x−σ x, β(x)−α(σ x))∈L.
Assume the integer height m(x)=ρ_t(x)/a is **strictly positive** almost everywhere. Then X packs modulo Z^p; write Y for the complement of its image in the torus T^p. Assume either
1. m=1 almost everywhere, or
2. Y has boundary of measure zero up to a change on a null set, admits an exponential Riesz basis with frequencies in Z^p, and 1,u₁,…,u_p are linearly independent over Q.

Then the shared-axis body
    K={(x,y,t):x∈X, y∈D, α(x)+ℓ(y)≤t≤β(x)+r(y)}
has an exponential Riesz basis. In the second alternative the basis assumption is equivalent to the analogous **integer-frequency** assumption on X, by the graph-complement argument in [the sparse prescription note](riesz-sparse.md). An arbitrary real-frequency basis on X is not assumed sufficient. In either case there is no vertical-period hypothesis.

More generally, both alternatives can be replaced by the following spectral assumption. For each vertical coordinate λ of Σ_Q there exists Γ_λ⊂Z^p indexing a Riesz basis on Y with uniform bounds and satisfying
    dist(κ·u+λa,Z)≥δ>0,   κ∈Γ_λ,                                (1)
for a common δ. In case 1, Y is null and we take Γ_λ=∅. In case 2, if Y has positive measure, it has measure strictly less than one since A has positive measure. Then (1) follows by the sparse replacement lemma in [the sparse prescription note](riesz-sparse.md): for each fixed R the resonance sets dist(κ·u+λa,Z)<δ are R-separated uniformly in λ once 2δ is smaller than the minimum of dist(h·u,Z) for 0<|h|≤R. All occurrences of frequencies below use negative Fourier analysis phases and positive synthesis phases.

## 1. Return towers

For almost every horizontal s∈R^p the intervals
    [α(s−h−n u)+n a, β(s−h−n u)+n a],
    (h,n)∈Z^p×Z,   s−h−n u∈X,                                   (2)
partition the line up to endpoints by Fubini. They have positive lengths and are locally finite, with a uniform bound on the number intersecting any interval of fixed length: only lattice elements in a translate of a fixed bounded box can occur. Remove exceptional s and their translates by all horizontal components of L at once. Adjacent intervals have matching endpoints since any gap or overlap would have positive measure. The offset ρ at x∈X is therefore uniquely defined. It takes finitely many values as ρ∈L∩(A−A); all choices are measurable by endpoint comparisons. The predecessor gives the inverse of σ by equivariance of the tiling, hence σ is a measure-preserving bijection modulo null sets by piecewise translation.

The heights n of the successive rows in (2) strictly increase by hypothesis, with increments m in [1,M] for some fixed M, and are unbounded both ways. Thus each level has at most one row, including level 0. This proves X packs mod Z^p. We identify it with its torus image, always retaining the unique physical lift when evaluating α,β or H below. The occupied levels for s are precisely the integers n with s−n u∈X mod Z^p. In particular, σ is first return to X of the rotation by −u, with return time m(x). Consequently the tower levels
    x−j u  (mod Z^p),   x∈X,   0≤j<m(x),                           (3)
partition the torus up to null sets: choose the last occupied n≤0 on the line at s. This proves also the assertion on Y when m=1.

## 2. Folding and incidence on finite runs

Let C=[0,1)^p and F=C×[0,a), a fundamental domain for L. For f∈L²(K), extended by zero, put
    Pf(s,y,b)=Σ_{ρ∈L} f(s−ρ_x,y,b−ρ_t),   (s,b)∈F, y∈D.
Call the summands whose coordinates lie in K the occupied slots. They come from the intervals (2) enlarged by [ℓ(y),r(y)]. Both endpoint sequences increase; the occupied slots are a single nonempty run of consecutive intervals, of uniformly bounded size N by the bounded endpoints. Slot integration of squared values equals ‖f‖² by the lattice partition with F. Thus P is bounded and onto, with bounded right inverse R assigning equal shares of the prescribed value to each occupied slot.

The base frequencies are
    Λ₀={(κ,γ,(n−κ·u)/a): κ∈Z^p, n∈Z, γ∈Γ_D}.
These are exactly L* in x,t paired with Γ_D in y. Analysis at them factors as B₀P, where B₀ is a bounded isomorphism on the folded space: lattice Fourier series on F and Riesz analysis in y. Directly the lattice series is horizontal Fourier series at κ followed by removing the κ-dependent phase in b and taking ordinary period-a series.

For H∈L²(X×Q), extended by zero in y,v, define
    JH(x,y,t)=H(x,y,t−β(x))−H(σ⁻¹x,y,t−α(x)).
Both terms are supported inside K. Adjacent slots in an occupied run meet precisely at a shared original endpoint enlarged by [ℓ(y),r(y)]. Assign to this edge the value H(x,y,v) where x is the physical horizontal coordinate in the lower slot and t=β(x)+v there, v∈[ℓ,r]. The physical vertical coordinate in the upper slot is α(σ x)+v. Hence J is signed incidence on the run, with plus on the lower slot and minus on the upper slot. These edge coordinates are exactly one copy of L²(X×Q): for each (x,y,v), the point (x,β(x)+v) has a unique lattice translate in F, and its translation index records the lower slot. This is bijective up to null sets by the adjacency rule, and preserves measure by fibrewise translation in v followed by piecewise lattice translations. Endpoints of intervals can be removed by Fubini.

On each finite path the incidence map identifies edge values with the zero-sum vertex space, with norm ≤2 and inverse norm ≤N by partial sums. This applies without any lower bound on individual row lengths. Integrating the measurable formulas proves J is a bounded isomorphism onto ker P.

## 3. Extracting the common factor

Let e(s)=exp(2πi s), κ∈Z^p, ν∈R^q, λ∈R, z=e(κ·u+λa). Then
    (JH)^∧(κ,ν,λ)
      = ∫_X e(−κ·x−λβ(x)) (1−z^{m(x)}) Ĥ_x(ν,λ) dx,             (4)
where Ĥ_x is Fourier analysis in y,v. Indeed in the second term change x to σ x. The phase ratio is e(κ·ρ_x+λρ_t), equal to z^{m(x)} since κ is integral.

Define the tower lift on T^p×R^q×R by
    (T H)(x−j u,y,t)=H(x,y,t−β(x)+j a),   0≤j<m(x).
By (3) this is well-defined and ‖TH‖²=∫_X m(x)‖H_x‖² dx≤M‖H‖². Its support lies in a fixed bounded box |t|≤R₁, y bounded. The identity 1−z^m=(1−z)Σ_{j=0}^{m−1} z^j gives
    (JH)^∧(κ,ν,λ)=(1−z)(TH)^∧(κ,ν,λ).                            (5)

## 4. Complementary Fourier coordinates for the lift

For each (ν,λ)∈Σ_Q set
    g(x)=e(−λβ(x)) Ĥ_x(ν,λ).
Taken jointly, these are a bounded isomorphism from L²(X×Q) onto ℓ²(Σ_Q;L²(X)), by Q-analysis and multiplication by phases. The partial y,t-analysis of TH at this frequency is the tower function
    V(x−j u)=e(λ j a)g(x).
This is a bounded isomorphism from L²(X) onto the closed subspace ker D_λ of L²(T^p), with norms controlled by √M, where
    D_λ V(s)=V(s)−e(λa)V(s+u),    s∈Y.
Indeed on nonbottom levels j≥1 the relation determines V from the preceding level, while V on X is free. For e_κ(s)=e(κ·s) one has
    D_λ e_κ=(1−e(λa+κ·u)) e_κ|_Y.
Consequently D_λ restricted to the closed torus Fourier span of Γ_λ is uniformly invertible onto L²(Y), by (1) and the uniform basis bounds. Projection to the complementary Fourier coefficients Z^p minus Γ_λ is therefore a uniformly bounded isomorphism on ker D_λ: prescribe those coefficients, synthesize with zeros on Γ_λ, and solve for the unique missing Γ_λ component making D_λ vanish. The correction norm is uniformly bounded since ‖D_λ‖≤2.

Combining these maps proves
    H ↦ ((TH)^∧(κ,ν,λ))_{(κ,ν,λ)∈S},
    S={(κ,ν,λ):(ν,λ)∈Σ_Q, κ∈Z^p minus Γ_λ},
is a bounded isomorphism onto ℓ²(S). This statement precedes removal of the common factor in (5).

## 5. Coupled perturbation

Choose for each index in S a shift λ′=λ′(κ,ν,λ), with |λ′−λ|≤η and dist(κ·u+λ′a,Z)≥aη. This is possible whenever 0<aη<1/2, by moving any phase within the excluded neighborhood to a nearest endpoint. Put
    Λ₁={(κ,ν,λ′(κ,ν,λ)):(κ,ν,λ)∈S}.
For η sufficiently small these indices remain distinct and separated: Σ_Q is separated by the lower synthesis inequality applied to two coefficients on the bounded set Q, and one may take η less than one quarter of its separation. There is no collision with Λ₀ by the phase choice.

The unperturbed S is Bessel on any bounded box in T^p×R^q×R, since it is contained in the separated product Z^p×Σ_Q. On a bounded Euclidean box the usual Bessel bound follows by majorizing its indicator by a nonnegative smooth compactly supported function, using rapid Fourier decay and packing to bound absolute Gram row sums. Let C_B be the analysis norm bound on a box supporting TH. Expanding the vertical phases in powers of λ′−λ gives
    ‖((TH)^∧(κ,ν,λ′)−(TH)^∧(κ,ν,λ))_S‖₂
       ≤ C_B √M (exp(2πR₁η)−1) ‖H‖.
In particular one may choose η so small that the perturbed analysis of the **same lift** remains an isomorphism by §4. There is no need to recompute Γ_λ after perturbing; (1) was used only for the unperturbed lift. Now (5) holds at λ′ and the common factor is bounded away from zero by 2 sin(πaη). Thus analysis B₁ of JH at Λ₁ is a bounded isomorphism on the kernel coordinates. Analysis B₁ on all L²(K) is bounded by separation and the same Bessel bound.

In bounded coordinates f=Rg+JH, analysis at Λ₀∪Λ₁ is
    (g,H)↦(B₀g, B₁Rg+B₁JH),
a triangular isomorphism. Its adjoint gives the desired exponential Riesz basis.

The construction does not assert that every projection X of an arbitrary lattice tile admits an integer basis, or that any chosen shear has positive transition heights. This construction uses perturbations depending jointly on the frequency coordinates. No claim concerning priority or a geometric obstruction to other methods is needed for this theorem.
