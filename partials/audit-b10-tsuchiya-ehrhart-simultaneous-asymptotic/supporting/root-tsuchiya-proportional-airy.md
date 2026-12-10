# The sharp Tsuchiya bound in the fixed proportional interior

For every fixed 0<ε<1/2 there is d_0(ε) such that [Tsuchiya Conjecture 2.6](https://arxiv.org/pdf/1501.02138#page=10) holds for d≥d_0(ε) and εd≤r≤(1−ε)d. The even gaps are prior; this proves the odd gaps throughout the compact proportional regime. This is not a full resolution: the crossover regimes r=o(d) and d−r=o(d) are not uniformly covered (the earlier d−r≤c d^(1/3) window remains valid).

## Coefficient and edge scalings

Set P_d(x)=Π_{i=1}^d (x+i−(d+1)/2) and A_d(x)=P_d^(r)(x)/r!, ρ=r/d. The exact Ehrhart coefficient array is A_d((d+1)/2−j) for 1≤j≤d. The half-grid pairing criterion, with its proof from Hibi's inequalities, is in analytic-tsuchiya-growing-gap.md, §1. It suffices to find a negative allowed sample whose modulus dominates all positive destinations of inward rises; the rest, including sharpness, follows there. Below we prove the stronger absolute domination of all samples interior to a cutoff strictly inside the outermost negative lobe.

Write G(z)=∫_{−1/2}^{1/2} log(z+t)dt in the half-plane Re z>1/2; its real part extends as the logarithmic potential U(z) of the real interval. Choose the unique w>1/2 with
    D=w²−1/4, L=log((w+1/2)/(w−1/2)), ρ=D L².
Indeed D L² increases from 0 to 1, with derivative 2L(wL−1)>0. Set τ=DL, λ=w−τ and b=ρ(wL−1)>0. On the compact regime all these quantities are bounded, w−1/2, L, τ, b and λ are bounded away from zero, and λ<1/2. For the last two facts, λ=w−D L=∫_{−1/2}^{1/2}[w−D/(w+t)]dt; equivalently substituting L=2 atanh(1/(2w)) and its series gives 0<λ<1/2 continuously from the limits 1/2 (w→1/2) and 0 (w→∞), and λ'(w)=2−2wL<0.

By Cauchy use radius dτ for [z^r]P_d(x+z), with x=d(λ+δ). Divide by the positive scale
    E_d(δ)= d^(d−r) τ^(−r) exp(d G(w+δ)),
defined for δ close to zero. The resulting integral is (2π)^−1 ∫ exp(d Φ(θ;δ)) S_d(θ;δ)dθ on a small arc around 0, where
    Φ=G(λ+δ+τ e^(iθ))−G(w+δ)−iρθ.
The factor S_d is the exponential of the midpoint Riemann sum error for the full log product, hence 1+O(d^−1) with derivatives on that small arc, uniformly in the parameters. The grid of original linear factors is exactly the midpoint grid. Taylor expansion gives
    Φ(θ;δ)=−iLδθ−i b θ³/3+O(δ² |θ|+|δ|θ²+|θ|⁴).
The vanishing linear and quadratic terms at δ=0 use τL=ρ=τ²/D; the cubic derivative is −2i b.

### Uniform Airy limit, including derivative

Put s=(L/b^(1/3)) d^(2/3)δ. Uniformly for s in any fixed compact real interval,
    b^(1/3) d^(1/3) A_d(d(λ+δ))/E_d(δ) = Ai(s)+o(1),
and the convergence is C^1 in s. For completeness, on |θ|≤R d^−1/3 substitute h=(bd)^(1/3)θ and use the exact expansion. The oscillatory conjugate integral exp(−i(h³/3+s h)) gives the usual real Airy integral. For the intermediate tails use integration by parts in θ: if θ≥R d^−1/3 and is within a sufficiently small fixed arc, then |Φ'|≥c θ² and |Φ''|≤C |θ|. At δ=0, Re Φ as a function of 1−cosθ is strictly concave with derivative zero at 0, since each squared factor modulus is affine in 1−cosθ and log is concave. The local bound is Re Φ≤−cθ⁴+C|δ|θ²≤C d^−4/3 for bounded s. The boundary and ∫ |Φ''|/(d |Φ'|²) bound are O(d^−1/3 R^−2). For the s derivative, the differentiated exponential adds a prefactor d ∂_sΦ=O(d^(1/3)|θ|), with its θ derivative O(d^(1/3)); the same integration gives O(d^−1/3/R), including S_d derivatives. This also proves convergence to the derivative of the Airy integral by the corresponding integrable-by-parts tail.

The remaining arc is exponentially small, including its s derivative. At δ=0 the same log-affine concavity gives a strict uniform gap wherever 1−cosθ stays away from zero. It applies globally by allowing log zeros in the potential and continuity of U. For the finite product use
    Σ_i log|z+t_i| ≤ d U(z)+O(log d)
uniformly for z in a fixed bounded set, t_i the midpoints. To see the upper inequality, on grid cells at distance ≥1/d from −Re z the total variation bound on the log is O(log d); on the O(1) remaining cells compare the supremum and mean of the log, bounded above in difference by O(1+log d), including when a midpoint equals a zero. The derivative of the product is bounded in the identical way by omitting one factor and summing d terms (the corresponding missing integral slot costs at most O(log d)). The strict gap survives the O(d^−2/3) δ perturbation by uniform continuity, even near a factor zero. These estimates justify the cited limit without choosing a complex Airy contour or asserting derivative convergence from real uniform convergence alone.

## Transfer to the exact grid and all inward samples

Write a_2<a_1<0 for the two largest Airy zeros. Fix two constants a_2<s_*<s_N<a_1, and let x_* = dλ+(b^(1/3)/L)s_*d^(1/3). Take the allowed grid point x_N closest to dλ+(b^(1/3)/L)s_N d^(1/3). These lie in the positive admissible portion of the grid for large d since 0<λ<1/2 uniformly. The mesh shift in s is O(d^−1/3). Thus A_d(x_N)<0 and
    |A_d(x_N)| ≫ d^−1/3 d^(d−r) τ^(−r) exp(d U(x_N/d+τ)).
Constants may depend on ε.

Let ξ be the largest zero of A_d. The real-rooted derivative log-barrier inequality, applied at dw, gives ξ≤dw−r/(P'_d/P_d)(dw)=dλ+O(d^−1), because the midpoint estimate for the log derivative is L+O(d^−2). This standard inequality is the repeated-derivation root estimate of Marcus–Spielman–Srivastava (see [Finite free convolutions of polynomials](https://pmc.ncbi.nlm.nih.gov/articles/PMC9013345/), see also the explicit Marcus proposition on slide 23 of [Ravichandran's Borcea–Brändén talk](https://staff.math.su.se/shapiro/IMLConference/Ravichandran.pdf)). On [s_*,0+o(1)] the Airy function is negative before a_1 and positive afterwards, and its derivative is strictly positive in a small fixed neighborhood of a_1. The uniform C^1 limit gives exactly one root on this interval, using derivative positivity near a_1 and uniform nonvanishing on the compact regions on either side. The positive scale E_d never alters sign. In particular every positive point above x_* is beyond ξ. On that ray A_d is increasing by real-rootedness and its positive leading coefficient, so no such positive point can be an inward-rise destination.

For all 0≤x≤x_* the Cauchy modulus is exponentially smaller than the negative witness. Here is the full uniform comparison. For fixed Im z, U(z) is even and increasing in |Re z|; the derivative for positive Re z is explicitly
    (1/2)log(((Re z+1/2)^2+(Im z)^2)/((Re z−1/2)^2+(Im z)^2)).
Given θ, reflect cosine if necessary to θ' with cosθ'=|cosθ| and sinθ'=sinθ. Then
    U(x/d + τe^(iθ)) ≤ U(x_*/d+τe^(iθ')).
For θ' outside a small fixed arc, critical angular gap plus continuity gives a loss Ω(1) relative to U(w), more than the O(d^−2/3) witness displacement. For θ' in that arc, the derivative of U with respect to the real part is uniformly ≥(1−η)L along the move from x_*/d up to λ, with η as small as desired by shrinking the arc and taking d large. The critical maximum is U(w); hence the right side is at most
    U(w)−(1−η)L(λ−x_*/d).
The witness has U(x_N/d+τ)=U(w)−L(λ−x_N/d)+O(d^−4/3) by Taylor. Choose η small enough that (1−η)|s_*|>|s_N|. This gives a uniform potential gap ≫ d^−2/3. Multiplying by d and using the upper O(log d) finite-product error, the ratio of the maximum Cauchy bound for x≤x_* to the negative witness tends to zero as exp(−Ω(d^(1/3))) times a polynomial. Therefore the witness dominates all eligible positive inward-rise destinations. The Hibi pairing criterion proves the sharp conjectured bound in the stated proportional range.

## Scope and priority

The equally spaced repeated-derivative bulk distribution is studied in [Zeros and Exponential Profiles of Polynomials I, §4.2](https://link.springer.com/article/10.1007/s00365-026-09778-z); we do not claim new bulk root asymptotics. The ingredients here are finite-grid outer-lobe control and a global amplitude bound sufficient for Tsuchiya. Exact target and latest searchable literature produced no matching proportional-range result. The endpoint crossover and an all-d exact certificate are open in this pass.
