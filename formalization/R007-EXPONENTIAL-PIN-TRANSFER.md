# Exponentially accurate removal of the Gaussian end pins

**Statement (Gaussian reference only).** For the literal truncated cusp integral on [0,T], let A_T be the event of staying nonpositive across this whole interval. Let θ and δ>0 be the rate and spectral gap in the actual continuously killed stationary-state asymptotic. Then there are c>0 and K<∞ such that, for all sufficiently large real T,

```
|exp(θT) P(A_T) − c| ≤ K exp(−δT/2).
```

This controls the Gaussian finite-cutoff error; it makes no convergence-rate claim about discrete partitions, their strong approximation or exact-size conditioning. It does not depend on differentiability of any eigenfunction or on conditioning a Gaussian pin at a point.

**Quantitative pin sandwich.** Write Φ_T(s)=exp(−s/2)+exp(−(T−s)/2), F_T(d)=P(X_inner(s)≤d Φ_T(s) for all 0≤s≤T), and a_T=exp(θT). Let p_e=P(0≤N(0,1/2)≤e) for 0<e≤1. Let B_T(e) denote a_T times the joint probability of full-line hard survival and both independent exterior pins in [0,e], divided by p_e². The exact independent pin sandwich gives a_T F_T(−e)≤ B_T(e) ≤a_T F_T(0). For all sufficiently large T two macroscopic boxes provide constants 0<m≤M<∞ such that m≤a_T F_T(−1)≤a_T F_T(0)≤M: the box [1,2] lies below the first quantity and [−2,−1] above the last. Both normalized box limits are finite and positive by the actual killed Perron pairing.

Gaussian log-concavity gives F_T(−e)≥F_T(−1)^e F_T(0)^(1−e). Dividing by F_T(0)>0 and using those two anchors therefore yields, simultaneously for every 0<e≤1 and every sufficiently large T,

```
0 ≤ a_T F_T(0)−B_T(e) ≤ M[1−exp(−e log(M/m))] ≤ M log(M/m)e.
```

**Sharp normalization of the spectral error.** Under the unrestricted stationary 2D state law the two terminal linear forms used on the two different ends each have marginal N(0,1/2). Restricting that state law to its negative-position half-space only decreases mass. Thus both L² norms of the endpoint strip indicators are at most sqrt(p_e). The positive rank-one expansion, paired with these two indicator vectors, has numerator error at most K₀ exp(−δT) p_e. Consequently the normalized box B_T(e) differs from its fixed-width limit b_e by at most K₀ exp(−δT)/p_e. In particular no strip-uniform pointwise kernel estimate is needed. The N(0,1/2) density π^(−1/2) exp(−x²) gives p_e≥π^(−1/2)exp(−1)e for e≤1.

**Take the limits in the right order.** The qualitative pin transfer gives a_T F_T(0)→c>0. Passing to the limit at fixed e in the uniform sandwich gives |c−b_e|≤M log(M/m)e. For any large T apply the triangle inequality through B_T(e) and b_e. Taking e=exp(−δT/2) balances the two errors and establishes the statement. In physical cutoff N=exp(T), the resulting relative error after multiplying by N^θ is O(N^(−δ/2)). Independent channels tensorize, with the same power-saving error after normalization and product leading coefficients.

**Status.** This is a quantitative consequence of the qualitative finite-pin transfer and the controlled Perron remainder. Do not treat this note alone as a strict Lean receipt or a formalization of the partition equivalent.
