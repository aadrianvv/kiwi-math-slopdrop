# The finite lamplighter spectral profile on cubes and expanders

Research manuscript. The two support regimes, crossover and prior scope have been independently checked within the project. This estimates the full finite spectral profile in Montenegro–Tetali's 2006 Open Problem 4, not only the relaxation or mixing time.

Let a reversible Markov base \(P\) on \(V\), \(|V|=N\ge 2\), have the uniform stationary law. The binary lamplighter has states \((\eta,x)\in\{0,1\}^{V}\times V\), with uniform stationary law and \(M=N2^N\) states. Its switch–walk–switch transition resamples the lamp at the current site, makes a \(P\)-move, then resamples the lamp at the arrival site. Optional lazification by a fixed factor changes only constants. For \(1\le m\le M\) let \(\Lambda(m/M)\) be the spectral profile of [Goel–Montenegro–Tetali (2006)](https://doi.org/10.1214/EJP.v11-300): the infimum of the Dirichlet form divided by the stationary variance over nonzero nonnegative test functions with positive variance supported on at most \(m\) states. All logarithms without a subscript are natural.

**Theorem.**
* If the base is the \(d\)-dimensional discrete cube, \(N=2^d\), put \(k=1+\log_2 m\) and \(\ell=\max(1,\log_2(M/m))\). Uniformly over all \(m\) and \(d\ge1\),
\[
 \Lambda(m/M)\asymp
 \begin{cases}
 d^{-1}\log(eN/k), & m\le 2^{N/2},\\[1mm]
 (Nd)^{-1}\ell\log(eN/\ell), & m>2^{N/2}.
 \end{cases}
\tag{1}
\]
The switch between the two formulas is not a claimed sharp transition location: both estimates are of order \(1/d\) near the split.
* The same estimates hold if the base is the product of \(d\) reversible uniform chains of sizes \(2\le b_i\le B\), one uniformly chosen coordinate updated per step, with coordinate spectral gaps \(\ge\gamma_0>0\). Here \(N=\prod_i b_i\) and constants may depend on \(B,\gamma_0\), but not on the product or \(m\).
* If the base is an arbitrary regular expander, or more generally any uniform reversible base of gap \(\gamma>0\), then with the same \(\ell\)
\[
 c\gamma\min\{1,\ell/N\}\ \le\ \Lambda(m/M)
 \ \le\ C\min\{1,\ell/N\}.
\tag{2}
\]
In particular this gives a two-sided profile with uniform constants on any regular expander family.

**Prior and scope.** [Montenegro–Tetali, *Mathematical Aspects of Mixing Times in Markov Chains*, §7, Open Problem 4 (2006)](https://tetali.math.gatech.edu/PUBLIS/survey.pdf#page=118) asks to estimate the spectral profile for the binary lamplighter on a discrete cube or expander, referencing the model of [Peres–Revelle (2004)](https://doi.org/10.1214/EJP.v9-198). [Abakumov et al. (2013)](https://doi.org/10.1016/j.jmaa.2012.10.002) estimate a single log-Sobolev constant (and use the *base* spectral profile); their cube example is not a full lamplighter spectral profile. The expander order can also be recovered from that log-Sobolev bound and elementary lamp cylinders, so the principal scope here is the cube's size-dependent profile, the extension to finite bounded-factor products, and the proof linking the two ranges. [Komjáthy–Miller–Peres (2014), Theorem 1.1](https://doi.org/10.1214/13-AIHP547) already proves the order of uniform mixing on the cube; no novelty is claimed for that mixing order. [Miller–Peres (2012)](https://doi.org/10.1214/10-AOP624) treat total-variation cutoff, a different statistic. The [Ganapathy–Tetali preprint](https://arxiv.org/abs/math/0610345) also concerns mixing time, not the all-size profile ([its author's correction notice](https://tetali.math.gatech.edu/RESEARCH/pubs.html) flags a main-theorem gap). Targeted exact-result searches did not find an all-size finite cube profile.

## 1. Two comparable forms and the Fourier reduction

Use normalized counting measures throughout. Write \(\mathsf M\) for the base transition acting on \(x\) only, \(\mathsf S\) for the orthogonal projection resampling the lamp at \(x\), and \(Q=\mathsf S\mathsf M\mathsf S\). For a self-adjoint transition \(T\) write \(E_T(f)=\langle f,(I-T)f\rangle\); set \(E_*(f)=E_{\mathsf M}(f)+E_{\mathsf S}(f)\). The identity
\[
 E_Q(f)=\|(I-\mathsf S)f\|_2^2+E_{\mathsf M}(\mathsf S f)
\]
gives \(E_Q\asymp E_*\) with absolute constants: \((I-\mathsf M)^{1/2}\) has norm at most \(\sqrt2\), so passing between \(f\) and \(\mathsf S f\) in either energy seminorm costs at most \(\sqrt2\|(I-\mathsf S)f\|_2\). Thus it is enough to bound \(E_*\). Also, for \(r\le1/2\) and support of measure \(\le r\), the variance is between \((1-r)\|f\|_2^2\) and \(\|f\|_2^2\); we can use the uncentered norm in that range.

Expand in Walsh characters on the lamps, \(f(\eta,x)=\sum_{S\subset V}h_S(x)\chi_S(\eta)\). Resampling at \(x\in S\) kills the character, otherwise keeps it. Hence
\[
 E_*(f)=\sum_{S\subset V}\left(E_P(h_S)+\|1_S h_S\|_2^2\right).
\tag{3}
\]
Write \(\lambda_D(S^c)\) for the least Rayleigh quotient of \(I-P\) on nonzero functions vanishing on \(S\). For \(S\ne V\), each summand of (3) is at least \(c\lambda_D(S^c)\|h_S\|_2^2\): put \(h_0=1_{S^c}h_S\), use
\[
 E_P(h_0)\le2E_P(h_S)+4\|1_Sh_S\|_2^2,\qquad
 \|h_S\|_2^2=\|h_0\|_2^2+\|1_Sh_S\|_2^2,
\]
and \(\lambda_D(S^c)\le2\). For \(S=V\) the summand is already at least \(\|h_S\|_2^2\).

## 2. Product base: the capacity of a small killed set

For a product base in the theorem, Poincaré and log-Sobolev constants in inverse time units are \(\gtrsim 1/d\). Indeed each coordinate gap is at least \(\gamma_0\), and on uniform spaces of size \(\le B\), \(\operatorname{Ent}(h^2)\le C_B\operatorname{Var}(|h|)\). The latter follows by compactness after \(\|h\|_2=1\) and replacing by its absolute value: away from constants, entropy is \(\le\log B\), and near the positive constant the ratio to variance is bounded by Taylor's formula. Apply classical tensorization for the product, whose generator is the sum of coordinate generators divided by \(d\). We use the corresponding [Gross hypercontractivity](https://doi.org/10.2307/2373688) with rates \(c/d\).

Let \(S\ne\varnothing\) have relative size \(s=|S|/N\). We claim
\[
 \lambda_D(S^c)\ \gtrsim\ d^{-1}s\log(e/s), \qquad 0<s<1.
\tag{4}
\]
For \(s\ge1/2\), the base gap proves this directly since a function vanishing on \(S\) has variance at least \(s\) times its squared norm. For \(s\le1/2\) let \(L=I-P\) and \(v=1_S-s\). Hypercontractivity and self-adjointness give
\[
 0\le \langle v,e^{-tL}v\rangle
   \le \|e^{-tL/2}1_S\|_2^2
   \le s^{\,2/(1+e^{-a t/d})}
\]
with some fixed \(a>0\). On \(0\le t\le d\), the exponent is at least \(1+c t/d\); integration gives \(O(sd/\log(1/s))\). Beyond \(d\), the base gap bounds the same centered covariance by its value at \(d\) times \(e^{-c(t-d)/d}\), and the remaining integral is \(O(ds^{1+c})\). Consequently
\[
 \langle v,L^{-1}v\rangle
     \le C sd/\log(e/s)
\tag{5}
\]
on the mean-zero subspace. If \(h=0\) on \(S\) and \(\bar h\) is its mean, then \(|\langle v,h\rangle|=s|\bar h|\). The energy Cauchy–Schwarz inequality with (5) bounds \(|\bar h|^2\le C dE_P(h)/(s\log(e/s))\). Poincaré bounds the variance by \(C dE_P(h)\), proving (4). For any uniform base of gap \(\gamma\) the direct Poincaré argument instead gives \(\lambda_D(S^c)\ge \gamma s\) for all \(s\).

These lower bounds and (3) also give the lamplighter gap \(\gtrsim 1/N\) on the products, and \(\gtrsim\gamma/N\) on a uniform base: use \(s\ge1/N\) in every nonempty mode, and base Poincaré after subtracting the overall mean in the empty mode. Here \(\log N\asymp_B d\). This takes care of the lower bounds at \(m>M/2\), where the denominator really is variance.

## 3. Lower bound on large domains: discard the sparse position fibers

Let \(r=m/M\le1/2\), and normalize \(\|f\|_2=1\) for a test on support of measure at most \(r\). Let \(\gamma_b\) be the base gap. If \(E_*(f)\ge\varepsilon\gamma_b\) for a sufficiently small fixed \(\varepsilon\), the desired lower bound already holds (the function \(s\log(e/s)\) is bounded by one). Otherwise put \(g(\eta)=\mathbb E_x f(\eta,x)\); Poincaré gives \(\|f-g\|_2^2\le\varepsilon\). Let \(a_\eta\) be the relative base size of the support of \(f(\eta,\cdot)\) and \(B_0=\{\eta:a_\eta\ge3/4\}\), a set of lamp measure \(\le4r/3\). Off \(B_0\), each fiber is zero on at least \(1/4\) of base positions, so \(\|g1_{B_0^c}\|_2^2\le4\varepsilon\). Thus \(g_0=g1_{B_0}\) satisfies \(\|f-g_0\|_2^2\le5\varepsilon\), using orthogonality of the base-constant projection.

Set \(u=\min(\log(1/r),N)\) and \(\tau=1/u\). The lamp cube noise operator \(T_{\exp(-\tau)}\) multiplies each \(S\)-mode by \(e^{-\tau |S|}\), and [Bonami hypercontractivity](https://doi.org/10.5802/aif.357) bounds its \(L^2\) norm by the input \(L^{1+e^{-2\tau}}\) norm. Applied to \(g_0\) and then using its support, this gives
\[
 \sum_{|S|<\delta u}|\widehat g_0(S)|^2
 \le e^{2\delta}(4r/3)^{\tanh(\tau)}\|g_0\|_2^2.
\tag{6}
\]
Since \(u\ge\log2\), \(u\tanh(1/u)\) is bounded below by an absolute positive constant; also \(\log(3/(4r))\ge c u\). Taking \(\delta>0\) small gives a fixed factor strictly less than 1 in (6). Choose \(\varepsilon\) smaller in terms of that factor. An orthogonal projection has norm one, so the \(f\)-modes with \(|S|\ge\delta u\) then carry a fixed positive part of \(\|f\|_2^2\), by the triangle inequality and \(\|g_0\|_2\ge1-\sqrt{5\varepsilon}\).

Combining (3)–(4) with monotonicity of \(s\log(e/s)\) proves
\[
 E_*(f)\ \gtrsim\ \frac{u}{Nd}\log(eN/u)
\tag{7}
\]
for products. The \(S=V\) modes satisfy this too by their direct penalty. For arbitrary uniform bases the Poincaré version gives \(E_*(f)\gtrsim\gamma u/N\). This proves the lower bound in (2) and the larger-domain lower bound in (1), since \(u\asymp\ell\) when \(m>2^{N/2}\) and \(r\le1/2\). It also gives \(\gtrsim 1/d\) throughout \(m\le2^{N/2}\).

## 4. Lower bound on tiny domains: orient the induced lamp graph

Again use \(\|f\|_2=1\) and \(m\le2^{N/2}\). Let \(\mathcal A=\{\eta:f(\eta,\cdot)\not\equiv0\}\). The induced adjacency graph of these lamp configurations in the lamp cube has a directed orientation with outdegree \(\le\log_2|\mathcal A|\le\log_2 m\): every induced cube subgraph on \(a\) points has at most \(a\log_2 a/2\) edges, so iteratively delete a minimum degree vertex and orient edges toward those deleted later. For completeness, the edge bound follows by splitting an ambient cube along a coordinate into parts of sizes \(a_0,a_1\), inducting within them and charging at most \(\min(a_0,a_1)\) crossing edges. The needed inequality is the chord lower bound for binary entropy, \(H_2(p)\ge2\min(p,1-p)\).

For each \(\eta\in\mathcal A\) let \(B_\eta\subset V\) be the coordinates whose flip edges are outgoing. Thus \(|B_\eta|\le k=1+\log_2 m\). On an oriented flip edge, the squared value of \(f\) at the head state with that coordinate is at most twice the squared value at the tail state plus twice their squared difference. States whose flip leaves \(\mathcal A\) have zero value at the other endpoint and are charged to the switch form. In detail, \(E_{\mathsf S}(f)=\frac14\mathbb E_{\eta,x}(f(\eta,x)-f(\eta^x,x))^2\); each internal edge is counted in both directions. If \(U=\mathbb E_{\eta,x}[f^2\,1_{\{x\in B_\eta\}}]\), summing tail, head and exterior contributions gives \(1\le3U+6E_{\mathsf S}(f)\). Hence either \(E_{\mathsf S}(f)\) is bounded below by a positive constant, or \(U\ge1/6\).

In the second case apply the entropy variational inequality on each base fiber, testing with the function equal to \(\log(N/k)\) on \(B_\eta\) and zero elsewhere. Its exponential mean is at most 2. This gives, after averaging over lamps,
\[
 \mathbb E_\eta\operatorname{Ent}_x(f^2)
   \ge U\log(N/k)-\log 2.
\]
The product-base log-Sobolev inequality bounds the left side by \(C d E_{\mathsf M}(f)\). Thus if \(\log(N/k)\ge12\log2\), the second case gives \(E_*(f)\gtrsim d^{-1}\log(eN/k)\). The first case already gives this because \(\log N\lesssim_B d\). If \(\log(N/k)<12\log2\), use the \(1/d\) bound from (7). This establishes the small-domain lower estimate.

## 5. Matching cylinders

For a product base a subcube generalizes to a cylinder \(W\) obtained by pinning the values of the first \(h\) coordinates. Its size \(K=N/\prod_{i=1}^h b_i\) satisfies \(h\le\log_2(N/K)\). The possible \(K\)'s run from \(N\) to 1 with successive ratios at most \(B\); the chance to leave \(W\) in one step is at most \(h/d\).

For small domains, leave precisely the lamps in such a \(W\) free, fix all others at 0, and require base position in \(W\). The test indicator has no switch energy, base Dirichlet quotient \(\le h/d\), and support size \(K2^K\). If \(m\ge4\), choose \(K\) as the greatest available cylinder size at most \(\frac12\log_2m\); then \(K\ge (\log_2m)/(2B)\) and \(K2^K\le2^{2K}\le m\). For \(m<4\), use a single state. The supports have measure \(<1/2\) and this proves the first upper bound in (1).

For large domains pin the lamps in a cylinder \(W\) of size \(K\), leave the others free, and require base position outside \(W\). Again switch energy is zero, and the base quotient is at most \((K/(N-K))h/d\) by stationarity. If \(\ell\le N/(2B)\), choose \(K\in[\ell,B\ell]\) from the cylinder sizes, so \(K\le N/2\). Then support size \((N-K)2^{N-K}\le M 2^{-\ell}\le m\), and the quotient is \(\lesssim_B (\ell/(Nd))\log(eN/\ell)\). Its support measure is \(<1/2\) even for \(m>M/2\). If \(\ell>N/(2B)\), the desired bound is comparable to \(1/d\); choose the earlier free-cylinder test with \(K\) between \(N/(4B)\) and \(N/4\), for which \(K2^K\le2^{N/2}<m\) and the quotient is \(O_B(1/d)\). If \(N<4B\) the finitely bounded product sizes are handled by the universal single-state upper and the lower bounds above. This proves (1).

For (2), pin \(\lceil\ell\rceil\) lamps and allow all base positions if \(\ell\le N\). Support size is at most \(m\), base energy is zero, and the switch quotient is \(O(\lceil\ell\rceil/N)\); support measure is at most \(1/2\). If \(\ell>N\), a single state gives the constant upper bound. This completes both estimates.
