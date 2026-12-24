# The sharp automatic ladder-renewal threshold of Wachtel

Research manuscript, 18 December 2026. Independently checked within the project; not externally refereed. The automatic result answers Wachtel's 2010 conjecture in its original integer class. The endpoints below the threshold are deliberately distinguished from the earlier counterexamples. A functional convergence criterion for conditioning to die at zero is separate.

## 1. Statement and primary comparison

Let S_n be an iid-increment walk starting at 0, with S_n/a_n converging, without centering, to a nondegenerate strictly α-stable law Z, 0<α≤2, with ρ=P(Z>0)∈(0,1). Use a_n in RV(1/α). The stable conventions here are those of Wachtel and Vatutin–Wachtel (in particular the standard symmetric Cauchy normalization in index one). Let H_0=0,H_1,H_2,… be the strict ascending record heights, U=Σ_{k≥0} Law(H_k), V(x)=U([0,x]), and β=αρ; 0<β≤1. Then:

* If the increments are integer-valued and gcd of their support is one, and α+β>1, then U({x})∼β V(x)/x as integers x→∞. No regularity of single-increment point masses is assumed. Fixed-time periodicity, e.g. an odd-increment law, is permitted.
* For a nonlattice increment law (not supported on any translate of a discrete subgroup), if α+β>1, then for every fixed ℓ>0, U([x,x+ℓ))∼ℓβ V(x)/x as real x→∞.
* For every 0<α<1 and 0<ρ<1 with α+β≤1, there are full-support integer increment laws with exactly these stable parameters for which limsup xU({x})/V(x)=∞. At equality, this supplies the sharp automatic boundary. The same construction without rounding gives genuinely nonlattice examples with limsup xU([x,x+ℓ))/V(x)=∞ for every ℓ>0.

Exact original question: Vitali Wachtel, *Local limit theorem for the maximum of asymptotically stable random walks*, PTRF 152 (2012), 407–424, online 9 October 2010, [printed p.411](https://link.springer.com/content/pdf/10.1007/s00440-010-0326-3.pdf#page=5), asks whether (10) holds for every walk with α(1+ρ)>1. The paper's gcd aperiodicity definition is printed p.408. Theorem 1 makes the integer SRT imply his local limit for the maximum, uniform on x≥a a_n for each fixed a>0. Example 4 already gave the unbounded ratio strictly below α(1+ρ)=1 and separately refuted an unconditional local theorem for the *first* ascending ladder height. Neither of those results is claimed here. His closing sentence proposes a nonlattice analogue; we prove the interval-renewal part, and do not need a nonlattice extension of his maximum Theorem 1.

**Prior boundaries.** The unconditional SRT for a nonnegative renewal law of index β>1/2 is classical; the difficult range here has β≤1/2. [Caravenna–Doney, EJP 24 (2019), paper 72, Theorems 1.1 and 1.4](https://arxiv.org/abs/1612.07635) prove original-walk (unconstrained) local large-deviation estimates and characterize SRT for a general nonnegative renewal law by a small-integration criterion on that renewal law itself; these do not supply an automatic condition on the underlying walk's α,ρ. Their critical slow-variation tests for generic renewals are prior. [Chi, *Strong renewal theorems with infinite mean beyond local large deviations*, Theorem 2.4](https://arxiv.org/pdf/1505.07622#page=7) treats ladder laws of index ≤1/2 but assumes the additional original-increment local integral condition (2.9). [Uchiyama, *The two-sided exit problem … II*, Lemma 7.1 and Remark 7.1(a)](https://arxiv.org/pdf/2102.04102#page=31) gives substantial prior scope, including 1<α<2 and also the two-sided regime where max(αρ,α(1−ρ))>1/2 by his remark. The both-small regime is real (for example α=.8, ρ=.5): no ladder SRT is automatic by its index alone. [Doney–Jones (2012), Theorem 0.2 and Lemma 1.2](https://doi.org/10.1214/ECP.v17-2282) prove sharper far-tail conditioned equivalents where applicable; their pointwise equivalents and corresponding pointwise bound require local tail regular variation. The weaker bound below is unconditional and comes directly from a three-block argument. [Vatutin–Wachtel (2009), equation (31), Theorems 2–5](https://arxiv.org/abs/0711.1302) are the fluctuation and local-limit inputs; their exact affine lattice formulas handle the original gcd convention.

## 2. A direct small-time bound for the bivariate ladder renewal

Write q_m(E)=P(S_j>0 for 1≤j≤m, S_m∈E), R_m=q_m((0,∞)) for m≥1 and R_0=1. Reversing the increments up to time m takes the strict record event at m to the positive path event. Thus U=δ_0+Σ_{m≥1}q_m. The standard fluctuation estimates give R_m∈RV(ρ−1), V∈RV(β) and V(a_m)≍mR_m; the last comparison is also (31) of Vatutin–Wachtel, with the immaterial open/closed convention at the growing endpoint. Let A be positive, nondecreasing, bounded away from zero, and an asymptotic inverse of a_n, so A∈RV(α). 

First P(|S_k|≥y)≤Ck/A(y), uniformly in k≥1 and y>0. Here is a proof that includes α=1,2 and requires no truncated first-moment calculation. By the uncentered iid stable functional limit theorem, the laws of max_{j≤n}|S_j|/a_n are tight. Fix a small η>0 and take n_y=floor(A(η y)); then a_{n_y}∼η y. For every large y, P(max_{j≤n_y}|S_j|≥y/2)≤1/2. For k≤n_y, cut the walk into floor(n_y/k) independent full blocks of length k. If any block displacement has absolute value ≥y, an endpoint has absolute value ≥y/2. With p=P(|S_k|≥y), independence gives 1−(1−p)^{floor(n_y/k)}≤1/2, hence p≤(log 2)/floor(n_y/k)≤Ck/A(y). Increase C for k>n_y and bounded y.

The inherited survival factor in the corresponding conditioned tail follows by going back in geometric blocks from the terminal time. Put m_j=floor(m/2^j) up to its first zero, and take d_j=(1−2^{−γ})2^{−γj}, whose infinite sum is 1. On S_m≥y some block (m_{j+1},m_j] has displacement ≥d_jy. On survival to m it has a surviving prefix through m_{j+1}. That prefix and the block displacement are independent, so
\[
 q_m([y,\infty)) \le C\sum_{j:\,m_j\ge1} R_{m_{j+1}}\,\frac{m_j-m_{j+1}}{A(d_jy)}
 \le C' R_m\,\frac m{A(y)}. \tag{1}
\]
Indeed, for ε>0 and γ>0 sufficiently small, the summand divided by R_m m/A(y) is at most a constant times 2^{j[-ρ+ε+γ(α+ε)]}. This follows from Potter inequalities for R and A and m_j−m_{j+1}≤Cm2^{-j}. At the last block m_{j+1}=0, use R_0=1 and 1/R_m≤Cm^{1−ρ+ε} with 2^j comparable to m. Potter for A applies when d_j y is sufficiently large; otherwise A is bounded away from zero and A(y)≤C y^{α+ε}≤C' d_j^{−α−ε}. These checks give (1), including all floors.

For J_y={y} in the integer case or J_y=[y,y+ℓ) in the nonlattice case, split m≥3 into three independent consecutive blocks of comparable lengths. On S_m∈J_y at least one of their displacements is ≥y/3. If it is the first block, use (1) for that block and the unrestricted concentration bound C_ℓ/a_m for another block, ignoring all remaining positivity. If it is either later block, retain survival in the first, use the free tail bound for the specified large block, and the unrestricted concentration bound for the other late block. In each case apply the concentration bound after conditioning on the two other blocks; the desired endpoint interval is then a translate of the same singleton or fixed interval. Gnedenko's or Stone's LLT supplies this bound (uniform over translates); R and a at comparable times are comparable. Therefore, increasing the constant for m=1,2 via the unconditional tail,
\[
 q_m(J_y)\le C_\ell\,\frac{mR_m}{a_m A(y)}. \tag{2}
\]
The point of (2) is to retain both survival and local concentration without requiring any bound on individual increment atoms.

Fix y_N/a_N→x>0 as N→∞. Using Karamata on the sequence mR_m/a_m∈RV(ρ−1/α) gives, provided α+β>1,
\[
 \limsup_{N\to\infty}\frac{\sum_{m\le\delta N}q_m(J_{y_N})}{NR_N/a_N}
 \le C_x\,\delta^{\,1+\rho-1/\alpha}, \qquad 0<\delta<1. \tag{3}
\]
In fact A(y_N)≍N and ρ−1/α>−1 is exactly the claimed threshold.

## 3. Matching the surviving time window to V

Let g be the density of the endpoint of the length-one stable meander, and f_s(x)=s^{ρ−1−1/α}g(x s^{-1/\alpha}). Write I(x)=∫_0^∞ f_s(x) ds. We give the normalization explicitly rather than assuming a renewal density exists.

The conditioned LLTs of Vatutin–Wachtel (Theorems 2 and 4) say, for fixed positive compact time bands δ≤m/N≤L, that
\[
 q_m(J_{y_N})=(R_N/a_N)\,[b_{m,y_N}\,f_{m/N}(x)+o(1)]
\]
uniformly, with b=ℓ in the nonlattice case. In the integer case let h be the maximal affine span and c the residue of the increments mod h. Then b=h on y_N≡mc mod h and q_m=0 on the other times. Gcd of the support is one, so gcd(c,h)=1: one time residue out of h is allowed for each y_N, and the Riemann sum over this possibly varying time residue is 1/h of the full limit. Consequently the sum over a positive compact band divided by NR_N/a_N tends to b_*∫_δ^L f_s(x)ds, where b_*=1 for singleton and b_*=ℓ for interval.

We also have, for fixed M and a fixed local width, q_m(J_y)≤C_{\ell,M} V(y+1+ℓ)/(m a_m) if 0<y≤M a_m. For y/a_m→0 this is Theorem 3 (the integral of the strict ladder renewal function on a fixed interval) or Theorem 5 (the analogous lattice statement), including the fixed affine span factor. An argument by subsequences gives uniformity: if y/a_m stays bounded above and does not tend to zero, take a subsequence bounded below, use Theorem 2 or 4 and V(a_m)≍mR_m. The nonlattice bound also applies to (0,ℓ) because (y,ℓ) is contained in the interval starting at y and increases to (0,ℓ) as y↓0. This gives
\[
 \limsup_{N\to\infty}\frac{\sum_{m>LN}q_m(J_{y_N})}{NR_N/a_N}\le C_x L^{-1/\alpha}, \qquad L\ge 2, \tag{4}
\]
by summing 1/(m a_m), using V(y_N+1+ℓ)≍NR_N and the asymptotic tail of a regularly varying summable sequence.

To compute V(a_N)/(NR_N), use the same bands in the identity V(a_N)=1+Σ q_m((0,a_N]). The early contributions are at most Σ_{m≤δN}R_m=O(δ^ρ NR_N) in the iterated limit. Cover (0,a_N] by O(a_N) fixed-width cells (singletons or intervals), and apply the preceding upper bound, with V(a_N+O(1)) in place of V(y+1+ℓ), to obtain a late contribution O(L^{-1/α}NR_N). On δ≤m/N≤L, use the time-one meander limit, or sum its local limit: conditional on survival the endpoint divided by a_m converges in law to g, and a_N/a_m→s^{-1/α} uniformly on each band. The continuous limiting CDF gives a uniform band limit by subsequences. Hence
\[
 \frac{V(a_N)}{NR_N}\longrightarrow K:=\int_0^\infty\int_0^1 f_s(z)\,dz\,ds.
\]
The band bounds show K is finite and it is positive. Substituting s=x^α u shows I(x)=x^{β−1}I(1). Tonelli then yields I(1)=βK, and V(y_N)∼x^β K NR_N. In particular
\[
 \frac{NR_N}{a_N}\,I(x)\sim \frac{\beta V(y_N)}{y_N}. \tag{5}
\]
For the renewal mass at the single moving endpoint, combine the band result, (3), (4) and (5), sending δ↓0 and L↑∞. This proves both asserted SRTs along every sequence y_N/a_N→x>0, and hence without scale restriction by taking N to be a regularly varying inverse of a_n (equivalently apply the same estimates along any subsequence N→∞).

## 4. At equality automatic renewal fails

Assume 0<α<1 and fix ρ∈(0,1) with α+αρ≤1. Take a strictly α-stable real variable Z of positivity parameter ρ (both tails have positive constants c_±), and an independent Pareto variable B≥1 with P(B>b)=b^{-1} for b≥1. Let C=B^{1/α}Z. Conditioning on Z gives P(C>x)=E min(1,(Z_+/x)^α)∼α c_+ x^{-α}\log x, and similarly on the left, by integrating the stable tail. Independent of C take integer J≥0 with p_j=P(J=M_j)=η_j M_j^{−α}, η_j=2^{-j-1}, at increasing large integers M_j, and remaining probability at zero. Then P(J>x)=o(x^{-α}) since x^α P(J>x)≤Σ_{j:M_j>x}η_j. The full-support integer variable X=ceil(C)+J has the same two regularly varying tails as C: sandwich by thresholds (1±ε)x and use P(J>εx)=o(x^{-α}) before ε↓0. Thus X has the required uncentered stable attraction; its norm inverse A(x) is asymptotic to a positive multiple of x^α/log x.

For an independent n-sample, condition on all B_i. The sum Σ C_i is a positive scaling of Z, its sign probability is exactly ρ, and its conditional density is bounded by C_0 n^{−1/α}, since the scaling is (Σ B_i)^{1/α}≥n^{1/α}. Rounding moves that sum by at most n, and J_i are independent of it. Bounding the crossing interval by conditional density and then using min(1,Σ b_i)≤Σ min(1,b_i) gives
\[
 0\le P(S_n>0)-\rho\le C_1 n^{1-1/\alpha}
       +C_1 n\sum_j p_j\min\{1,M_j n^{-1/\alpha}\}.
\]
The series of these errors divided by n converges: the first series converges since α<1, and for each j splitting at n=M_j^α bounds the sum of the min terms by C M_j^α, so the total is at most CΣη_j. The strict Sparre Andersen identity Σ R_n z^n=exp(Σ_{n≥1} z^n P(S_n>0)/n), followed by the monotone Tauberian theorem (R_n decreases), now gives R_n∼c n^{ρ−1}. By (31) of Vatutin–Wachtel or §3, V(x)∼c' x^{αρ}(\log x)^{-ρ} for some c'>0.

On the other hand U({M_j})≥P(X=M_j)≥P(ceil(C)=0)p_j. Therefore M_j U({M_j})/V(M_j) is bounded below by a positive multiple of η_j M_j^{1−α−αρ}(\log M_j)^ρ. Choose M_j to make this grow to infinity, possible even when 1−α−αρ=0. The unrounded variable C+J has exactly the same proof (the rounding error term is absent); its local lower uses P(C∈[0,ℓ))p_j>0 for every fixed ℓ. This completes the sharpness assertion without claiming that every law at or below the threshold fails.

## Reviewed companion from the December campaign

Full proof read. Positive-start one-sequence condition equivalent to Skorokhod tightness and joint bridge/lifetime limit; defect r_N>1 yields exact atom 1−1/r at zero. Uses threshold paper positive time and late estimates, cumulative renewal normalization, decomposes via fixed-lifetime Caravenna–Chaumont bridges and identifies stable dying-at-zero h-transform. Novel scope relative to global assumption is necessity and sequence-specific lifetime defect, not bridge invariance itself. See [caravenna-chaumont-die-at-zero-renewal-criterion](supporting/caravenna-chaumont-die-at-zero-renewal-criterion.md).
