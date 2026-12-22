# Continuous-flow interpolation from a lattice multitile

Research note, 16 December 2026. This combines the [lattice exchange construction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/shared-axis/riesz-multitile-exchange.md) with the [irrational single-tile interpolation](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/shared-axis/riesz-flow.md). The new object is a vector-valued state propagating across exchange events. The sparse-insertion input is proved in [the sparse insertion theorem](riesz-sparse-real.md).

[The all-axis addendum](riesz-flow-all-axes.md) removes the restriction on the direction of the flow.

## Theorem and frequency sets

Let A={(x,t):x∈X, α(x)≤t≤β(x)} and Q={(y,v):y∈D, ℓ(y)≤v≤r(y)} be bounded measurable sets with bounded measurable endpoints and strictly positive fibre lengths almost everywhere, over X⊂R^p, D⊂R^q. Assume:

1. A tiles at multiplicity m≥1 up to null sets by a full-rank lattice L⊂R^p×R. The vertical flow is totally irrational: for η=(η_x,η_t) in the dual L*, η_t=0 implies η=0.
2. X is Jordan measurable up to a change on a null set. X, D and Q possess exponential Riesz bases with respective real-frequency sets Γ_X, Γ_D, Σ.

Then the body
    K={(x,y,t):x∈X, y∈D, α(x)+ℓ(y)≤t≤β(x)+r(y)}
admits an exponential Riesz basis.

Use e(t)=exp(2πit), with negative Fourier analysis phases and unnormalized Lebesgue measure. For j=0,…,m−1 choose (θ_j,ω_j)=j(θ,ω) so that
    θ·h+ω τ ∉ Z   for all 0≠(h,τ)∈L,
    kω ∉ {η_t:η∈L*}   for 1≤k≤m−1.
These exclude only countably many proper hyperplanes. In particular all vertical coordinates of
    Ω=⋃_j (L*+(θ_j,ω_j))
are distinct. For all real λ set
    E_λ={κ:(κ,ξ)∈Ω, |ξ−λ|<δ}.
For any requested separation one can take δ>0 small enough that the projected points κ in these slabs are distinct and have that separation, uniformly in λ. Indeed the set of differences of Ω is contained in a finite union of lattice cosets, so within any prescribed bounded horizontal range and vertical range ≤1 there are only finitely many such differences, all nonzero ones of nonzero vertical coordinate. Apply the sparse insertion lemma in [the sparse insertion theorem](riesz-sparse-real.md) to obtain a real-frequency Riesz basis set Γ_λ on X containing E_λ with uniform bounds and separation. Only countably many λ will be needed, so their choice presents no measurability issue.

The base frequencies are
    Λ₀={(η_x+θ_j,γ,η_t+ω_j):η∈L*, γ∈Γ_D, 0≤j<m}.
The further frequencies start at
    S={(κ,ν,λ):(ν,λ)∈Σ, κ∈Γ_λ}.
For κ∉E_λ use these unchanged. For κ∈E_λ let (κ,ξ)∈Ω be the unique point in that slab. Move λ to λ′ with |λ′−λ|≤ε and |ξ−λ′|≥ε; e.g. move to a nearest endpoint of the excluded interval when needed. Let Λ₁ denote the modified S. We prove Λ₀∪Λ₁ works for sufficiently small ε>0.

## 1. Slots, ordered exchanges, and the kernel

For a.e. s∈R^p the intervals
    [A_i,B_i]=[α(x_i)+τ_i, β(x_i)+τ_i],
    i=(h_i,τ_i)∈L,   x_i=s−h_i∈X,
cover the line at multiplicity m by Fubini. Remove the exceptional s and all their countably many translates by horizontal lattice components at once. The number of intervals meeting any interval of a given bounded length is uniformly bounded since only lattice points in a translate of a fixed bounded box can occur. All intervals have positive length on these good lines. At each shared endpoint equally many slots leave and enter. Pair ending and starting slots in their respective lexicographic lattice orders; process these exchanges in that order. This convention commutes with lattice shifts. Each exchange is indexed by its new slot i and has time A_i, with ties resolved by that order. The active sets immediately before and after every elementary exchange have m members, even at an intermediate step of a simultaneous event.

Give slot i the character column
    b_i=(e(θ_j·h_i+ω_jτ_i))_{0≤j<m}.
Any m distinct columns form a basis by the Vandermonde determinant. All active bases have uniformly bounded inverses: the intervals in an active basis contain a common point; subtracting one of the slots from all of them gives only finitely many possible lattice differences by boundedness of A, while multiplying all columns by a common unitary diagonal. For an incoming slot i let R_i be the unique relation
    R_i(i)=1,     Σ_l R_i(l)b_l=0,
supported on i and the m slots active immediately before the exchange. Relations on translated lines transform by simultaneous translation of slot indices. The coefficients belong to a fixed finite list and all choices are measurable by local finiteness and endpoint comparisons. In notation involving R_i the base point s of the line is implicit.

Choose a bounded fundamental parallelepiped F of L. Fold a function u∈L²(K) by taking the vector
    Pu(s,y,t)=Σ_i b_i u(s−h_i,y,t−τ_i),   (s,t)∈F, y∈D,
extending by zero. Occupied slots are precisely the intervals meeting [t−r(y),t−ℓ(y)]. Up to null endpoint exceptions these are the initial m active slots at t−r(y) and all incoming slots of events in that window, even those which also leave during it. Their number is uniformly bounded, say by N. The squared slot norm integrates to ‖u‖² by lattice folding. Thus P is bounded and onto, with bounded right inverse R assigning the prescribed vector by the inverse character matrix on the initial m slots. Base analysis at Λ₀ is B₀P, where B₀ on the folded space is an isomorphism: in each component remove the carrier e(θ_j·s+ω_j t), i.e. multiply by its conjugate, then use lattice Fourier series in F at L* and Γ_D analysis in y.

At a folded point the relations R_i for incoming slots in the window form a basis of the kernel of the character matrix. Each has a distinct new slot with coefficient 1, using only earlier slots otherwise. The dimension is the number of slots minus m. The synthesis and inverse are uniformly bounded by triangular elimination over at most N slots with bounded coefficients. For H∈L²(X×Q), zero-extended in y,v, assign coefficient
    H(x_i,y,t−A_i)
to R_i for each such event. This defines JH on the folded slots. These coefficients are exactly one independent copy of L²(X×Q), since (x,α(x)+v) has a unique lattice translate into F and the translate is recorded as the incoming slot; conversely every event so arises. This correspondence preserves measure by fibrewise vertical translation and piecewise lattice translation. Therefore J is a bounded isomorphism onto ker P. Lattice equivariance permits reading the slot formula on the whole unwrapped line, not just on F.

## 2. Single-frequency map and the normalized data

Fix λ∈R and g∈L²(X). Define f on X by the slot equations
    f′_l=e(−λτ_l) f(x_l)=Σ_i R_i(l) g′_i,     g′_i=e(−λτ_i)g(x_i).    (1)
These are consistent: under translation of the line by a lattice vector (h,τ), every coefficient with a prime is multiplied by the same e(−λτ). Thus one can define f using the slot l=0 on lines s=x∈X. Only incoming events with A_i∈[A_l,B_l] can contribute. Differences of their slot vectors from l belong to a fixed finite list, so f is a uniformly bounded operator on L²(X) by piecewise translations.

For the actual JH above, choose
    g(x)=e(−λα(x)) Ĥ_x(ν,λ),     Ĥ_x(ν,λ)=∫_Q e(−ν·y−λv)H(x,y,v)dy dv.
Then (1) gives exactly the partial y,t-analysis f of JH at (ν,λ): the shift from the event to physical slot l is A_i−τ_l. Conversely as (ν,λ) ranges over Σ the g jointly parametrize ℓ²(Σ;L²(X)) isomorphically by Q-analysis followed by these phases.

For (κ,ξ)=(η_x+θ_j,η_t+ω_j)∈Ω put b=ξ−λ and c_b(a)=∫₀ᵃ e(−br)dr, with signed limits and c₀(a)=a. An unprimed incoming slot 0 below is taken over the physical line s=x. The change of variables from each contributing event to its own physical line gives
    f̂(κ)=∫_X e(−κ·x)g(x) Σ_l R_0(l)e(κ·h_l+λτ_l) dx.                (2)
Indeed an event at slot 0 contributes R_0(l)e(λτ_l)g(x) to f(x−h_l); each contribution occurs once by translation equivariance. As e(κ·h_l+λτ_l)=b_{l,j} e(−bτ_l), cancellation of the j-th character relation gives
    f̂(κ)=2πi b p_{η,j},   where
    p_{η,j}=−∫_X e(−κ·x)g(x) Σ_l R_0(l)b_{l,j} c_b(τ_l) dx.           (3)
This definition of p is nonsingular even when b=0.

Our single-frequency assertion is the bounded isomorphism with bounds uniform in λ,
    g ↦ ( (f̂(κ))_{κ∈Γ_λ minus E_λ}, (p_{η,j})_{|η_t+ω_j−λ|<δ} ).     (4)
The upper bound follows from (1), the uniform upper analysis bound of Γ_λ, and
    c_b(a)=Σ_{k≥0}(−2πi b)^k a^{k+1}/(k+1)!.
Indeed only a fixed finite list of slots l can occur in R_0, so on each j the sum consists of bounded input multipliers and output scalars with |b|<δ.

## 3. A state that propagates at each exchange

On the unwrapped line at s, define the m-dimensional vector
    Z(s,t)=Σ_{l active at t} b_l Σ_{i future} R_i(l)g′_i,                (5)
between event times. The inner sum uses only events up to the departure of l. At an intermediate step of a simultaneous event use the current active set and the remaining ordered future events. Z is locally square integrable with norms on bounded boxes controlled by ‖g‖, since only uniformly bounded finite lists of slot indices can enter on such boxes. It transforms under a lattice shift (h,τ) by the diagonal factors e(θ_j·h+(ω_j−λ)τ).

At the exchange introducing i one has exactly
    Z^+−Z^−=b_i f′_i.                                               (6)
Indeed ongoing columns lose the term R_i(l)g′_i, and the departing column has no subsequent terms after losing it. Their net change is b_i g′_i by the relation. The incoming column adds b_i Σ_{k>i}R_k(i)g′_k, giving (6) by (1).

Demodulate to periodic functions
    W_j(s,t)=e(−θ_j·s+(λ−ω_j)t)Z_j(s,t).
The row jumps (6) give in distributions on the lattice torus
    (∂_t−2πi(λ−ω_j))W_j=μ_{j,f},                                  (7)
where μ_{j,f} is the pushforward of e(−θ_j·x+(λ−ω_j)α(x)) f(x)dx under x↦(x,α(x)) mod L. To see this directly, on each line the jump of Z_j is b_{i,j}e(−λτ_i)f(x_i); multiplication by the demodulator at A_i gives e(−θ_j·x_i+(λ−ω_j)α(x_i))f(x_i). The sum over slots is precisely the periodic lift of this graph measure. Fubini is legitimate by local finiteness and integrability. With Fourier coefficients on a fundamental cell defined using unnormalized Lebesgue measure, (7) is
    2πi b Ŵ_j(η)=∫_X e(−κ·x−bα(x))f(x) dx.                          (8)
For b≠0, comparison with (3) yields
    Ŵ_j(η)=p_{η,j}−∫_X e(−κ·x)c_b(α(x))f(x) dx.                       (9)
This remains true at b=0 by varying λ continuously with g fixed and η,j fixed. Indeed (1) and (5) on a bounded fundamental cell are finite sums of continuously varying phases times fixed bounded operators applied to g. The same is true of (3) with c_b, so both sides of (9) are continuous. This argument does not vary a chosen basis Γ_λ; (3) and (9) are identities for the fixed η,j at all λ.

## 4. Inverting the data and recovering the exchanges

Given arbitrary ℓ² data in (4), use (3) to prescribe the missing f̂ on E_λ and Γ_λ to recover f. Its L² norm is uniformly controlled. Define Ŵ_j on the resonant slab by (9), and elsewhere by division in (8). The equations (8) hold everywhere, including b=0. These coefficients are uniformly square summable. In the slab this follows from (9), the expansion of c_b and the uniform analysis bound of Γ_λ. Elsewhere split b into unit intervals [k,k+1). For each interval the projected κ, with multiplicities, are a union of a uniformly bounded number of 1-separated sets by packing in bounded lattice boxes and greedy coloring. Thus analysis on bounded X is uniformly Bessel: majorize the indicator by a nonnegative smooth compactly supported function and use rapid Fourier decay and packing in the Gram row sums. Absorb e(−kα(x)) into f and expand e(−(b−k)α(x)) in powers, using bounded α. The right side of (8) has ℓ² norm ≤C‖f‖ per interval. The supremum of 1/|b| outside the slab in each such interval is square summable in k, as required.

Synthesize W_j on the lattice torus, and undo the demodulators to obtain Z. We justify that this is the state (5) for some g. First, torus Fourier uniqueness gives (7) in distributions: test smooth periodic functions via rapidly converging Fourier series and lift to Euclidean space by periodizing compactly supported tests. On almost every line the remodulated Z is constant between events, with jumps b_i f′_i allocated sequentially to events at the same time. Indeed test the lifted (7) against products of horizontal and vertical smooth functions and apply Fubini; one countable dense collection of vertical tests on each bounded interval suffices by local integrability and local finiteness of the atoms. The one-dimensional distributional derivative of Z is then exactly the sum of these atoms. At a shared time allocate the known individual jumps in the chosen order; their sum is precisely the observed jump. Discard the null sets simultaneously for all lattice translates. Equivariance of the one-sided states and the intermediate states follows from periodicity and equivariance of the jump rule.

Write each state Z uniquely in its current active basis with coefficients C_l, setting them zero for inactive indices. At the exchange incoming i define
    g′_i=f′_i−C_i^+.
These coefficients transform under lattice translation (h,τ) by e(−λτ), since both states and active character columns transform by their common diagonals with exactly this relative factor. They therefore come from a function g on X by taking the physical slot i=0 at s=x.

This g is measurable and square integrable with
    ‖g‖₂ ≤ C(‖f‖₂ + Σ_j ‖W_j‖_{L²(F)}).
For details, the state immediately after the chosen step at A_0=α(x) is recovered by taking its average over future t in [A_0,A_0+1] and subtracting the averaged intervening jumps, including later simultaneous steps. More explicitly, for almost every such t, Z^+ at this step equals Z(x,t) minus the sum of all later jumps through time t. The averaged formula makes these states measurable; its norm is bounded by ∫_{A_0}^{A_0+1}|Z(x,t)|dt plus √m times the sum of |f(x−h_k)| for incoming slots in the same closed window. The window lies in a fixed bounded box for x∈X, so only a fixed finite list of k can occur. Integration of squares uses Cauchy–Schwarz and piecewise translations; |Z|²=Σ_j |W_j|² is lattice periodic, giving the claimed bound with the uniform active basis inverses. In particular narrow row lengths and slots active only at intermediate steps do not cause unbounded trace norms.

It remains to verify compatibility. The jump equation says
    Σ_{l old} b_l(C_l^-−C_l^+)=b_i(C_i^+−f′_i)=−b_i g′_i.
The unique expansion in the old active basis gives
    C_l^-−C_l^+=R_i(l)g′_i,      l old.                              (10)
For each l telescope (10) from the state being considered to the step at which l leaves; thereafter its coefficient is zero. Hence C_l is exactly the sum over future i in (5). Applied immediately after l enters this gives
    f′_l=g′_l+C_l^+=Σ_i R_i(l)g′_i.
Thus the synthesized Z is the true state, the reconstructed f satisfies (1), and (9) identifies every prescribed normalized datum p, including exact resonances. All steps were uniformly bounded. If the data vanish, f and W vanish, whence the trace formula gives g=0. This proves (4).

## 5. Removing the resonance factor by actual frequency shifts

By Q-analysis and (4), the unperturbed normalized data are an isomorphism L²(X×Q)→ℓ²(S). We verify that replacing the resonant rows by their normalized values at λ′ preserves this. In (3) each summand for a fixed j,l, including its sign, is analysis of H with phase e(−κ·x−ν·y−λ(v+α(x))) times the multiplier
    −R_0(l)b_{l,j} c_{ξ−λ}(τ_l).
Here R_0(l) is a bounded function of x, taken to be zero if that slot is absent. Write B for a uniform bound on |τ_l|, R₁ for a bound on |v+α(x)|, and a=λ′−λ, |a|≤ε. In
    c_{b−a}(τ_l)=∫₀¹ τ_l e(−brτ_l)e(arτ_l) dr
expand e(−brτ_l) in powers and compare the shifted phase e(−a(v+α(x)−rτ_l)) to 1 by its power series. The unweighted analysis with the above unshifted phase at S has bounded norm C₀ by Q-analysis and Γ_λ analysis. Each pair of series terms of degrees k≥0 and n≥1 introduces input factors bounded by B^{k+1}(R₁+B)^n times the fixed coefficient bound, and output factors b^k a^n of size ≤δ^k ε^n on the selected slots. Including the factorials and summing the finitely many j,l, the total operator error is at most
    C B exp(2πδ B)(exp(2π ε(R₁+B))−1).
This tends to zero. For small ε the perturbed normalized map is still an isomorphism. Multiplication of each resonant row by 2πi(ξ−λ′), with modulus between 2πε and 2π(δ+ε), now gives physical analysis of JH at Λ₁ by (3). No recomputation of Γ_λ was made after the shift.

The set S is uniformly separated by the separation of Σ and the uniform separation of Γ_λ, so tiny ε preserves distinctness and separation of Λ₁. It cannot meet Λ₀: off the slab the base horizontal index at the same vertical coordinate would belong to E_λ; within the slab choose ε<δ so any coincident base point would have to be the unique one with that horizontal index in the original slab, impossible by the shift. Thus analysis B₁ at Λ₁ on all L²(K) is bounded by the separated-set Bessel estimate. In bounded coordinates u=Rg₀+JH, the full analysis is
    (g₀,H) ↦ (B₀g₀, B₁Rg₀+B₁JH).
Both diagonal blocks are isomorphisms and the off-diagonal is bounded. This proves the theorem.

## Scope

This establishes the totally irrational case, with an actual real-frequency basis on X still a hypothesis. The distinct-source periodic theorem needs no Jordan assumption on X. The two proofs do not settle axes with intermediate-dimensional orbit closure. The present analytic result alone does not exclude any geometric prior family or prove priority.
