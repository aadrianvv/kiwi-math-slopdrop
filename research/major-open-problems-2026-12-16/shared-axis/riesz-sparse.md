# Sparse prescription in integer exponential Riesz bases

Research note, 16 December 2026. This is an auxiliary tool for the [irrational shared-axis argument](riesz-tower.md); priority is not yet established. The statement concerns existence of **chosen** replacements, not arbitrary bounded perturbations.

Let Y⊂T^p=R^p/Z^p have boundary of Haar measure zero, with 0<|Y|<1, and let Γ⊂Z^p index a Riesz basis of exponentials on Y. Use normalized measure and e_k(x)=exp(2πi k·x). Then there is a separation threshold R and a displacement bound D such that for any R-separated E⊂Z^p one can replace every member of Γ∩E by a distinct frequency outside Γ∪E at distance ≤D, retaining every other member of Γ, to obtain another Riesz basis on Y. The new bounds are uniform in E. All constants can be chosen in terms of Y and bounds for the original synthesis and its inverse.

## 1. Local substitute for each index

Write T:ℓ²(Γ)→L²(Y) for synthesis and g_k=(T^{-1})*δ_k for the dual vectors, extended by zero to the torus. Thus ‖g_k‖≤C=‖T^{-1}‖ and their Fourier coefficients on Γ are δ_k. There exist constants c>0 and D<∞ such that each k∈Γ has a nonzero v_k∈Z^p of length ≤D with
    |ĝ_k(k+v_k)|≥c.
Indeed, for every f supported on Y with integral one and norm ≤C, at least one of its finitely many chosen nonzero Fourier coefficients must be bounded below uniformly. Otherwise taking larger and larger balls and smaller thresholds gives a weakly convergent subsequence whose limit is supported on Y, has integral one and vanishes at every nonzero Fourier frequency, impossible since |Y|<1. Apply this to e_{−k}g_k. In particular k+v_k is outside Γ. If R>2D, all proposed substitute frequencies for k∈Γ∩E are distinct and outside E.

## 2. Uniform band approximation on sparse inputs

Let U be unitary Fourier synthesis on T^p, P the coordinate projection to Γ, and Q=U* M_{1_Y} U the orthogonal projection in frequency coordinates for restriction to Y followed by zero extension. The matrix G with columns ĝ_k, k∈Γ, is
    G=QP(PQP|_{ℓ²(Γ)})^{-1}.
Indeed PQP on ℓ²(Γ) is T*T, and dual synthesis is T(T*T)^{-1}. Its spectrum there is contained in [C^{−2},1]. For each ε>0 we claim that G on sufficiently separated input coordinates can be approximated to ε in operator norm by a single finite-band matrix W. More precisely there are R₀,D₀<∞, with W_{i,k}=0 for |i−k|>D₀, such that
    ‖(G−W)P_A‖<ε
for every R₀-separated A⊂Γ. Here P_A denotes the corresponding coordinate restriction. No global operator-norm approximation of a discontinuous multiplication operator is being asserted.

First, fix any finite set of shifts F⊂Z^p. On vectors supported in A+F, Q can be approximated to arbitrary accuracy by U* M_h U for a trigonometric polynomial h, once A is sufficiently separated. To see this, fix a small η>0. Since ∂Y is compact and null, choose an open neighborhood O of ∂Y and a nonnegative trigonometric polynomial b≥1 on O with ∫b<η²/|F|. For example start with a continuous function equal to 2 on a smaller closed neighborhood, supported in an arbitrarily small open neighborhood, approximate uniformly and add the uniform error. Choose a continuous function in [0,1] agreeing with 1_Y outside O and approximate it uniformly to η by h, so |1_Y−h|≤1_O+η and ‖h‖∞≤1+η.

For input w supported in one translate A+f the integral ∫ b|Uw|² equals (∫ b)‖w‖² once A has separation greater than the bandwidth of b; this follows by orthogonality for finite inputs and then continuity. Thus for general input w supported in A+F decompose into ≤|F| disjoint pieces assigned to these translates; Cauchy–Schwarz gives ‖1_O Uw‖≤η‖w‖. Consequently the approximation error is ≤2η, and the approximating multiplier has norm ≤1+η and finite propagation.

By the spectral interval, the inverse in G is approximable in norm by a fixed polynomial, for instance the Neumann series in I−PQP on ℓ²(Γ). Thus it suffices to approximate finitely many words in P and Q on sparse inputs. In each word process the factors from right to left. The current approximated output is supported on A+F for a fixed finite F, initially {0}; P preserves it and the preceding paragraph replaces the next Q, enlarging F by only the finite frequency support of the chosen h. Choose η small according to the finite word lengths and coefficients: the error for a word of length L is at most 2η L(1+η)^L by telescoping. Afterwards choose the separation threshold larger than all the finitely many bandwidths required. This proves the claim, with constants independent of A and of Γ once C is bounded.

## 3. Simultaneous replacements

Take ε<c/4 and let A=Γ∩E. Increase R above R₀,2D,D₀+D. Restrict G to columns k∈A and rows i=k'+v_{k'}, k'∈A. The corresponding restriction of W is diagonal. The actual matrix therefore differs from its own diagonal by at most 2ε in norm: the error to the diagonal approximant is <ε, and taking diagonals is a contraction. The true diagonal has entries of modulus ≥c. Hence this restricted matrix and its adjoint are invertible with inverse norm ≤1/(c−2ε).

In the coordinates given by T^{-1}, the new synthesis sends the untouched coordinates Γ minus A to themselves. The projection of the new columns onto the A coordinates is the adjoint of that restricted matrix, and their entire synthesis is bounded by C in these coordinates since the new integer frequencies are orthonormal before restriction. Thus the new synthesis is a bounded triangular isomorphism with uniform inverse bound. This proves the sparse avoidance statement.

## 4. Consequences

* For u∈R^p with 1,u₁,…,u_p rationally independent, the sets
      E_τ={k∈Z^p:dist(k·u+τ,Z)<δ}
  are uniformly R-separated for sufficiently small δ>0, since all finitely many 0<|h|≤R have dist(h·u,Z)>0. Thus Y admits Riesz bases avoiding E_τ, uniformly in τ.
* The complementary integer frequencies Z^p minus Γ give a Riesz basis on T^p minus Y. Indeed synthesis on the torus gives the orthogonal direct sum of the Γ and complementary subspaces. Since restriction of the first to Y is an isomorphism, that subspace is the graph of a bounded operator L²(Y)→L²(Y^c). Its orthogonal complement is the graph of the negative adjoint over L²(Y^c), with norm bounds controlled in terms of C. Applying avoidance to this complement forces inclusion of any sufficiently separated set of desired indices on Y.
* More generally any zero-one prescription on one sufficiently separated set E is possible, with uniform bounds: first exclude the undesired indices, then apply avoidance on the frequency complement to the desired ones. The second operation adds the desired indices, removing no earlier excluded index from the complementary basis because all its removals occur at desired sites. The thresholds for the second stage may be chosen in advance by the uniformity just proved.
