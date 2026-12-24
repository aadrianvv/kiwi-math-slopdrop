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

## An exponentially accurate product law for the two raw boundary sheets

Let the threshold be D exp(−η min(s,T−s)), for fixed D≥0 and η>0. Fix a boundary width R. Record the raw sheet on [0,R] and on [T−R,T], the latter translated back to its own origin; one may equivalently use fixed countable Hilbert coordinates for each sheet. Write Z_T(E) for exp(θT) times the probability of acceptance and of a measurable joint event E in these two boundary records. The following strengthens a product limit on individual cylinder events to a **total-variation** estimate. It is conditional on the actual uniform one-unit comparison and support estimates discussed in R007-LOCAL-WHITE-INTERFACE.md and on the Hilbert–Schmidt killed-state gap, not an assertion that the discrete profiles have this additional accuracy.

1. Fix L≥R, 2L<T, and 0<e≤1/2. Replace the barrier by zero on the central interval [L,T−L], and require the independent exterior coefficients of the full-line field in [0,e]², dividing by p_e². For the finite-sheet marks, the difference between this proxy and Z_T(E) is O_D(e+exp(−ηL)) uniformly in E: the removed positive tail costs exp(O(D exp(−ηL))) relatively, the small exterior pins cost O(e) relatively, and exp(θT) times unmarked soft acceptance is bounded. Both probability differences are controlled by the **unmarked** discrepancies; neither an individual probability of E nor any regularity of E is needed.
2. Conditional on the two interface states, integrate out the left and right private residual Gaussian sheets. This gives a jointly measurable function w_E(z,z') taking values in [0,1]. It need not factor for a general E. However it is bounded by u(z)v(z'), the two separate conditional probabilities of the corresponding pin/cap conditions. Under the unrestricted stationary endpoint law π, each integral of u or v is at most p_e, simply by dropping all its cap conditions except the one actual exterior pin. Thus for the negative-state restriction ν≤π we have ‖w_E‖_{L²(ν⊗ν)}≤p_e. These bounds use conditional distributions of Gaussian sheets, **not** independence of the true two endpoint states.
3. Set Q_s=exp(θs)T_s for the killed operator and let P be its rank-one limiting projection. Q_1 is Hilbert–Schmidt because the actual Gaussian two-state likelihood has finite second moment and killing only decreases the joint endpoint measure. Since Q_1P=P (take an operator-norm limit in Q_1Q_s=Q_{s+1}), the norm estimate improves to ‖Q_s−P‖_{HS}≤‖Q_1‖_{HS}‖Q_{s−1}−P‖_{op}=O(exp(−δs)) for s≥2. Pairing its L² kernel against w_E bounds the normalized spectral error by O(exp(2θL−δ(T−2L))/p_e), uniformly over **all measurable joint E**, not just rectangles. The projection delivered by this replacement is a finite product measure H_{L,e} on the fixed pair of boundary-record spaces: its two factors are obtained by integrating the left and right cap measures against the two Perron vectors. These factors need not individually be probability measures.
4. First let T→∞ at fixed L,e to compare any two H_{L,e} in total variation, through the same actual Z_T. They form a Cauchy family as L→∞ and e↓0, because Step 1 is uniform in E. Its limit H has positive finite mass (the soft event contains the hard event), and its normalization is a product: normalized H_{L,e} are products, their marginals converge in total variation, and products are continuous in that metric. Steps 1–3 give, uniformly in E,

```
|Z_T(E)−H(E)| ≤ C_D [e + exp(−ηL) + exp(2θL−δ(T−2L))/p_e].
```

Take α=δ/[2(θ+δ+η)], L=αT, and e=exp(−ηαT). Then L≥R and 2L<T for all large T, and p_e≥ce, giving an O_{D,R}(exp(−βT)) error with β=ηδ/[2(θ+δ+η)]>0. Dividing by the unmarked acceptance gives the product approximation in total variation for the data from both true finite boundary sheets conditioned on acceptance. This statement concerns fixed-width raw Gaussian boundaries, not the entire growing pair of half-sheets. The Hilbert–Schmidt smoothing in Step 3 is essential: a bound for separated tests *by itself* would not justify total variation over arbitrary joint events.

### A direct test bound for the smoothing step

The Hilbert–Schmidt step in (3) can alternatively be checked entirely with ordinary Cauchy–Schwarz. For a finite end-state partition, the joint test has rows w_E(x,·) in H=L²(ν); write k₁(x,·) for the corresponding time-one killed density rows, and A=Q_{s−1}−P. After the semigroup composition, the joint test is bounded by

    |∫ ⟨k₁(x,·), A w_E(x,·)⟩ ν(dx)| ≤ ‖k₁‖_{L²(ν²)} ‖A‖_{op} ‖w_E‖_{L²(ν²)}.

This is the L²(ν;H) Cauchy–Schwarz inequality followed by the norm bound for the pointwise action of A. Rectangular simple functions give the identity directly by Fubini; their span is dense in L²(ν²), so the inequality extends to every bounded measurable joint test. In particular w_E can depend on both actual raw boundary sheets and on T. Its cap/pin domination by u(x)v(y) gives ‖w_E‖≤p_e without any independence of the *two endpoint states*. The native target for this general row estimate is JointEndpointSmoothing. This observation does not remove any Gaussian pin, compact-support or discrete-coupling hypothesis in the statement above.

### Separate clipped grids at the two interfaces

For the unmarked fixed-cap proxy no raw-sheet disintegration is required. Write the total interval as L+S+L and shift its central left endpoint to zero. On the past side retain every readout at grid(L,q)−L against D exp(−η grid(L,q)), together with the actual left pin readout at −L. On the future side after S retain all readouts at S+grid(L,q) against D exp(−η(L−grid(L,q))), and the right pin readout at S+L. These are one Borel past mark and one fixed Borel future mark, so the exact killed process's marked Perron theorem handles them across the entire hard middle [0,S]. Their shapes are independent of S. Use three clipped rational grids rather than coercing the two interfaces to rational times. On the smooth soft barrier each component is a dense test for its whole interval; on the truncated barrier the hard middle includes both interfaces and hence supplies the correct (smaller) value there. The arbitrary-monitor joint Gaussian Gram identity justifies both endpoint pins with precisely these observation times. This gives the fixed-(L,e) convergence needed above without a tacit assertion that one clipped grid contains both interfaces.
