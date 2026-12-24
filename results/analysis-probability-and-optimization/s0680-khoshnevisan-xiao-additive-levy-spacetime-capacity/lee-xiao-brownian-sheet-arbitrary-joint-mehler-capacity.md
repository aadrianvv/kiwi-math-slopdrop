# An exact smoothed Mehler energy for arbitrary Brownian-sheet time–space targets

Same-package quantitative companion to the additive Lévy time–space estimate. No new claim to the rectangle polarity theorem. Lee–Xiao, [Hitting probabilities, thermal capacity, and Hausdorff dimension results for the Brownian sheet](https://arxiv.org/abs/2501.14255v2), Theorem 1.2 and §3, already prove a two-sided thermal-capacity comparison for compact rectangles E × F with null F in a bounded window, using pinned-sheet Gaussian estimates and the commuting-filtration maximal inequality. The distinction here is an exact Mehler time-pair regularization, uniform constants without a fixed window, arbitrary joint targets, and diagonal time atoms allowed. Hirsch–Song [Markov properties of multiparameter processes and capacities](https://doi.org/10.1007/BF01199031), §§1, 5 and 7, already compare state-target hitting and variational resolvent capacity for multiparameter symmetric Markov processes; this note instead integrates a measure on the joint time–space target.

Let W be the standard N-parameter Brownian sheet in R^d with independent components. On (0,∞)^N × R^d put
    Φ(t,x) = ((log t_j)_j, x/(∏t_j)^(1/2)).
Write γ for standard d-dimensional Gaussian measure and q_b(x,y) for the symmetric Mehler density relative to γ with correlation b∈(0,1). For r(a,b)=exp(−||a−b||_1/2), define, for probability measures μ supported on bounded time–space sets,
    I_ε(μ) = ∬ q_{e^(−ε)r(a,b)}(x,y) μ(da dx) μ(db dy),
    I(μ) = lim_{ε↓0} I_ε(μ).
For a Borel set A⊂R^N × R^d define C(A) as the supremum of 1/I(μ) over all probabilities μ carried by compact subsets of A, with 1/∞=0 and the empty supremum zero.

**Theorem.** For every Borel G⊂(0,∞)^N × R^d,
    C(Φ G) ≤ P{∃t : (t,W(t))∈G} ≤ 16^N C(Φ G).
The limit defining I is monotone. These are actual hits. At a single fixed logarithmic time a, C({a}×F)=γ(F) for every Borel F: the regularization has not discarded an admissible atom of the time marginal.

## Proof

The process U(a)=exp(−Σ a_j/2) W(e^{a_1},…,e^{a_N}) is continuous stationary Gaussian with unit marginal and covariance r(a,b) per coordinate. All claims now concern its graph. Let h_k be the multivariate normalized Hermite basis. The expansion q_c(x,y)=Σ_k c^{|k|}h_k(x)h_k(y) is uniformly absolutely summable on bounded x,y for c≤c_0<1: use Cauchy–Schwarz and the diagonal bound at any c_1∈(c_0,1), leaving the geometric factor (c_0/c_1)^K on |k|≥K. Each integrated coefficient ∬r(a,b)^{|k|}h_k(x)h_k(y) dμ² is nonnegative, because a product of one-dimensional exponential covariance kernels is positive definite (the constant term is 1). This proves monotonicity and I≥1.

Let Z_ε=∫q_{e^(−ε)}(x,U(a)) μ(da dx). Stationarity gives E Z_ε=1. The conditional two-point law is Mehler with parameter r(a,b); semigroup composition twice gives E Z_ε²=I_{2ε}(μ), including a=b by composing the two regularizing kernels.

**Lower bound.** Take μ carried by compact K⊂A. Let H_δ be the event that inf_{(a,x)∈K}|U(a)−x|≤δ. On its complement, Z_ε→0 uniformly as ε↓0. Indeed q_c(x,u)=(1−c²)^(−d/2) exp(−|x−cu|²/[2(1−c²)]+|x|²/2), and |x−cu|≥cδ−(1−c)|x| when |x−u|≥δ; x is bounded. Hence 1≤o(1)+P(H_δ)^(1/2) I_{2ε}(μ)^(1/2). Let ε↓0, δ↓0; compactness and continuity identify the intersection as an actual graph hit of K. The claim is trivial if I=∞.

**Upper bound.** First take bounded Borel A, with graph-hit probability p>0. Choose a universally measurable hit (T,U(T)) on the hit event, using the Borel graph relation in continuous-path space and analytic selection; do not require a stopping point. Let μ be its conditional law. For each of the 2^N orientations σ of coordinate order, use a stationary white-noise representation of U in those oriented coordinates:
    U(a) = ∫_{v≤a} exp(−Σ(a_j−v_j)/2) M(dv).
Here and below the orientation has been absorbed into coordinates; the law of U is invariant under that reflection. The past F_a consists of the white noise on {v≤a}. For b≥a, split the integral at that lower rectangle: U(b)=r(a,b)U(a)+independent N(0,(1−r(a,b)²)I_d). Thus for rational a in that orientation, positivity and Mehler give
    E[Z_ε | F_a] ≥ ∫_{b≥a} q_{e^(−ε)r(a,b)}(U(a),y) μ(db dy).
Call the supremum of the right side D_σ. The commuting slab projections multiply to conditioning on F_a: for white noise on two measurable regions, decompose into the common region and the independent exclusive regions. Each one-coordinate rational maximal operator has L² norm at most 2 by Doob. Positivity permits applying their successive maxima to |Z_ε|, so ||D_σ||_2 ≤2^N I_{2ε}(μ)^(1/2). D_σ is a path functional of U; although different white-noise realizations were used to prove each norm estimate, all D_σ are evaluated on the same U when summed.

On a hit path, approximate T by rational vectors strictly below it in each oriented coordinate. Every b≥_σ T, *including* equality faces, remains in the domain of integration. Continuity and Fatou give
    D_σ ≥ ∫_{b≥_σ T} q_{e^(−ε)r(T,b)}(U(T),y) μ(db dy).
The orthants cover all b. Integrate over hit paths and apply Cauchy–Schwarz:
    p I_ε(μ) ≤ E[1_hit Σ_σ D_σ] ≤ p^(1/2) 4^N I_{2ε}(μ)^(1/2).
Thus p≤16^N/I(μ). The bounded-target μ is Radon, and restrictions to compact K⊂A with μ(K)→1 have normalized energies ≤I(μ)/μ(K)^2, by positivity at every ε. This gives the stated C(A) upper bound. For arbitrary Borel A, use increasing bounded windows and continuity of probability from below.

Finally for a fixed time, the smoothed energies are squared L²(γ) norms of the Mehler smoothing of μ in the space coordinate. Finite I gives bounded L² norms; any weak subsequential limit represents μ by convergence against bounded continuous tests, so μ has an L²(γ) density and I is its squared norm by strong continuity. Conversely an L² density has this limit directly. Cauchy–Schwarz minimizes the squared norm among probability densities carried by F at 1/γ(F), attained by the conditional Gaussian density when γ(F)>0; for the compact-restriction convention use inner regularity. This also explains why suppressing all equal-time contributions would not give the quantitative theorem.
## Scope relative to overlapping work

[Hexagon 2612.03404v1](https://hexagonmath.org/pdf/2612.03404v1), Theorem A §3.4, December 2026, already asserts arbitrary joint bounded-box targets for fractional Brownian sheets using smoothed energy, and §4.3 flags the Lee–Xiao gap. We do not claim first arbitrary joint-target capacity. The distinct refinements here are the exact Mehler representation, constants uniform in the time box, and exact single-time capacity.
