# Uniform sparse insertion into an arbitrary exponential Riesz basis

Research note, 16 December 2026. Companion to [integer sparse prescription](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/shared-axis/riesz-sparse.md). This version allows noninteger frequencies and inserts specified new exponentials. It is the needed input for the continuous-flow shared-axis theorem.

Let X⊂R^p be bounded, positive measure, with boundary of Lebesgue measure zero up to a change on a null set. Suppose the exponentials e_γ(x)=exp(2πiγ·x), γ∈Γ⊂R^p, form a Riesz basis of L²(X). Then for some R,D<∞ every R-separated E⊂R^p can be included in an exponential Riesz basis of L²(X) obtained from Γ by replacing a distinct γ_κ at distance ≤D from each κ∈E by κ. A frequency already present is retained. The new basis constants are uniform in E. In particular the resulting frequency sets have a uniform positive separation. No arbitrary large perturbation of a given basis is asserted.

## 1. Locality of coefficient extraction on separated additions

Write T:ℓ²(Γ)→L²(X) for the old synthesis and S_E:ℓ²(E)→L²(X) for synthesis of the requested additions. Γ is d-separated for some d>0 since ‖e_γ−e_{γ′}‖ on a bounded set tends to zero with |γ−γ′|, contradicting the lower synthesis bound for two distinct frequencies. Every 1-separated E has a uniform upper synthesis bound on a fixed bounded set: majorize the indicator by a nonnegative smooth compactly supported function; rapid Fourier decay, packing and the Schur test bound the resulting absolute Gram row sums.

We claim: given ε>0, for E sufficiently separated, A_E=T^{-1}S_E is within ε in operator norm of a matrix W_E with W_E(γ,κ)=0 whenever |γ−κ|>D, for some D depending on ε and the original data only.

Here are details of the claim. Approximate T^{-1}=(T*T)^{-1}T* in norm by P(T*T)T* for a polynomial P; the spectrum of T*T lies in a fixed compact positive interval. For example the inverse is a rescaled convergent Neumann series. The resulting error after composition with S_E is uniformly small. It remains to approximate finitely many words
    (T*T)^j T*S_E.
The following one-step estimate works for the rightmost cross Gram matrix T*S_E and all subsequent Gram matrices T*T restricted to columns at distance ≤D₀ of E, where D₀ is fixed before the step. Denote the column set by B, respectively E or Γ∩(E+closed ball of radius D₀). Frequencies in B are partitioned into clusters, each at distance ≤D₀ from one point of E (take D₀=0 in the first case), with at most N=N(D₀,d) points per cluster by packing. For E sufficiently separated these clusters are disjoint.

The matrix entries are
    ∫_X exp(2πi(b−γ)·x) dx,   γ∈Γ, b∈B.
To approximate the matrix, fix an arbitrarily small θ>0. Choose a bounded open neighborhood O of ∂X and a nonnegative smooth compactly supported ψ≥1 on O with ∫ψ<θ²/(2N); this is possible by compactness and nullity of ∂X. Choose a smooth compactly supported 0≤φ≤1 agreeing with 1_X off O. All supports may be taken in a single fixed bounded box. For coefficient sequences w on B, split w into ≤N pieces by selecting at most one point of each cluster per piece. On each piece the selected frequencies have separation at least sep(E)−2D₀. Hence for E sufficiently separated,
    ∫ ψ |Σ_b w_b e_b|² ≤ (θ²/N) ‖w‖²
for w on that piece: the diagonal is ∫ψ and the absolute off-diagonal Gram row sums tend uniformly to zero by rapid decay of ψ̂ and packing. Summing the pieces by Cauchy–Schwarz gives
    ‖1_O Σ_b w_b e_b‖₂ ≤ θ ‖w‖₂
for all w. All estimates are first for finite sums and extend by continuity. Replacing 1_X by φ in the matrix therefore costs at most C θ in operator norm, using the fixed Bessel bound C for analysis by Γ on the box. The new entries are φ̂(γ−b); their tails |γ−b|>D₁ have arbitrarily small operator norm for sufficiently large D₁, by rapid decay, the Schur test and the uniform separation of both Γ and B. This proves the one-step estimate with any prescribed error, with bandwidth and threshold independent of the particular E.

For each word process factors from right to left. Once earlier factors have been approximated with finite bandwidth, their collective output is supported in Γ within a fixed distance D₀ of E; this justifies the next use of the estimate. Projection to those columns costs nothing on that approximate output. The exact factors have fixed uniform norm bounds, and the approximants on the stated inputs have norm at most the same bounds plus the step error. Telescoping thus makes the total error as small as desired by choosing a sufficiently small step error before starting the finite induction and finally imposing all finitely many separation requirements. Total bandwidth is the sum of the step bandwidths. This proves the claim. We do not assert that the original Gram matrices admit global band approximation on all inputs.

## 2. Simultaneous basis exchange

Every column of A_E has norm at least c=|X|^{1/2}/‖T‖>0, as its synthesis is e_κ. A small technical issue is that taking an error small enough compared to one large entry in a column must not depend circularly on the approximation bandwidth. First apply the claim with ε₀=c/2, obtaining bandwidth D. Each true column then has norm at least c/2 on the ball of radius D about κ. There are at most N_D old frequencies in that ball by packing, so choose γ_κ there with
    |A_E(γ_κ,κ)|≥b=c/(2√N_D).
For κ∈Γ the column is precisely the unit coordinate vector, so the choice is necessarily γ_κ=κ.

Apply the claim a second time with ε₁<b/4, obtaining bandwidth D′. Increase the required separation beyond 2D and D+D′ and both thresholds. The selected γ_κ are distinct and the second approximate matrix restricted to these rows is diagonal. The true matrix on the same rows differs from its own diagonal by at most 2ε₁, because taking diagonals is a contraction and the restriction has error at most ε₁ to a diagonal matrix. Its diagonal moduli are at least b, so it is a bounded isomorphism ℓ²(E)→ℓ²({γ_κ}) with uniform inverse bound.

In original coordinates T^{-1}, synthesis of the new frequency set maps untouched old coordinates identically to themselves and has just-proved invertible block on the replaced indices. The other block is bounded by ‖T^{-1}‖‖S_E‖. Thus the triangular synthesis is a bounded isomorphism with uniform bounds in E. Uniform separation again follows by testing two coefficients, as at the start. This proves the result.

### Alternative proof of locating a large coordinate

For completeness, uniformly bounded local coordinates also follow by testing the synthesized e_κ against e_κ times a fixed smooth test function supported inside X with nonzero integral. The rapidly decaying Fourier tails against Γ and the bounded coefficient norm force a sizable nearby coordinate. This is not needed for the two-bandwidth argument above.
