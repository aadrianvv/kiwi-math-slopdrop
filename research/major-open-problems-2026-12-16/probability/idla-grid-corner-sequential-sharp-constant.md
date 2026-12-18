# Exact corner and worst-origin sequential dispersion constant on the square grid

Research proof, 18 December 2026. Not externally refereed. Same [two-dimensional IDLA problem](idla-two-dimensional-grid-dispersion-sharp.md), not an additional count.

**Theorem.** On the \(L\times L\) square grid with ordinary nonlazy simple random walk (no boundary self-loops), put \(N=L^2\). For sequential IDLA from a corner the dispersion time, divided by \(N(\log N)^2\), tends to \(1/\pi\) in probability and in mean. The worst-origin expected sequential dispersion time has the same equivalent, and the upper constant holds uniformly in probability over the origin. No lower constant for interior origins or exact parallel constant is claimed. The named problem, the earlier bounds and the separate same-package torus coefficient are described in [the grid order proof](idla-two-dimensional-grid-dispersion-sharp.md) and [the torus constant proof](idla-torus-sequential-dispersion-sharp-constant.md).

## 1. The four-lift Green bound and the upper constant

Use the symmetric continuous-time graph Laplacian \(\mathscr L=\operatorname{diag}(d_x)(I-P)\), putting rate one on each edge and writing \(P\) for the ordinary step kernel. This has uniform stationary measure. Fold each coordinate of the length-\(2L\) cycle by \(j\mapsto\min(j,2L-1-j)\) for \(0\le j<2L\). The resulting process on the grid is precisely this continuous-time walk: at a folded endpoint one cycle edge changes the grid coordinate at rate one and the other is invisible, while at an interior point both edges change the coordinate at rate one. The two-coordinate folding has four lifts of each grid vertex. For any one lift \(\hat x\) of \(x\), the mean-zero Green kernels consequently satisfy
\[
             G_{\rm grid}(x,y)=\sum_{\hat y:\,\hat y\mapsto y}
                                                G_{2L}(\hat x,\hat y).
\tag{1}
\]
Indeed sum the lifted transition probabilities over the four preimages, subtract \(4/(2L)^2=1/N\), and integrate in time. The torus estimate in [§1 of the torus constant proof](idla-torus-sequential-dispersion-sharp-constant.md) gives \(G_{2L}(\hat x,\hat y)=(2\pi)^{-1}\log(2L/(|\hat x-\hat y|+1))+O(1)\) with centered torus displacement, uniformly.

For a nonempty target set \(A\) of \(m\) grid vertices put \(G_\mu=\sum_y \mu(y)G_{\rm grid}(\cdot,y)\), where \(\mu\) is uniform on \(A\). Each of the four lift choices maps \(A\) to \(m\) distinct torus points, so the same distance counting rank bound used on the torus gives
\[
     \sup_x G_\mu(x)-\inf_x G_\mu(x)
       \le \frac{4}{2\pi}\log(2L/\sqrt m)+C.
\]
Explicitly the ordered distances to \(m\) distinct lifts satisfy \(r_i+1\ge c\sqrt i\); the average log is at most \(\log(2L/\sqrt m)+O(1)\). The minimum of each lifted Green term is bounded below by \(-C\), and the four lift sums preserve the bound. Outside \(A\) the mean discrete increment of \(G_\mu\) is \(1/(N d_x)\ge 1/(4N)\), by its Poisson equation. Stopping before or at the first hit and letting the time cutoff grow proves
\[
           \sup_x\mathbb E_x T_A\le \frac{4N}{\pi}\log(N/m)+CN.             \tag{2}
\]
In detail, the expectation of accumulated increments up to \(T_A\wedge k\) is at least \(\mathbb E(T_A\wedge k)/(4N)\), while the bounded potential difference is at most the displayed oscillation. The factor \(4N\) with the four terms of (1) yields (2) after \(\log(2L/\sqrt m)=\tfrac12\log(N/m)+\log2\).

Apply the factorial-moment hitting bound from [§2 of the torus proof](idla-torus-sequential-dispersion-sharp-constant.md) with \(M_m\) the right-hand side of (2): \(\sup_x\mathbb P_x(T_A>t)\le\epsilon^{-1}\exp[-(1-2\epsilon)t/M_m]\) for large \(N\). At each sequential launch condition on the past set of \(m\) holes, and sum this bound over \(m=1,\ldots,N\). For \(t=bN(\log N)^2\), \(b>1/\pi\), choose \(\epsilon\) with \(D=(1-2\epsilon)\pi b/4>1/4\). For \(\alpha_m=\log m/\log N\), the tail is at most \(\epsilon^{-1}N^{-D/(1-\alpha_m+O(1/\log N))}\). As \(\alpha(1-\alpha)\le1/4\), choose a fixed \(\eta>0\) so for large \(N\) the exponent exceeds \(\alpha_m+\eta\) uniformly. The sum tends to zero as \(O(N^{-\eta}\log N)\). For \(u\) above a fixed large cutoff, using \(\max_m M_m=O(N\log N)\) instead yields the uniform tail \(C N e^{-c u\log N}\) for the dispersion divided by \(N(\log N)^2\), proving uniform tail integrability. This proves the upper constant and the expected upper bound uniformly over origins.

## 2. Quarter-plane energy and a sharp step clock

Start from a corner. The degree-normalized completed odometer bound in [the grid order proof, §§1–2](idla-two-dimensional-grid-dispersion-sharp.md) applies with \(K=\lfloor\sqrt N\rfloor\), because the cumulative departure cap in those last walks is still \(\le CK\log^2 N\), while the full uniform martingale error remains \(O(\sqrt N\log^3 N)\). Thus before those \(K\) walks start, all holes lie in the fixed opposite-corner box \(B\) of radius \(R=C N^{1/4}(\log N)^2\) with probability \(1-o(1)\). This localization event is measurable before the final \(K\) independent paths are used, although its probability is proved by the completed odometer. All later stopping lengths dominate the respective independent hitting times of \(B\).

For the variable-speed edge-rate-one grid walk, the two distances from the opposite endpoint are independent birth–death coordinates and are maximized at the starting corner. Monotone coupling therefore bounds survival before \(T_B\) from this corner below by survival from uniform stationarity. The killed self-adjoint spectral Jensen bound gives
\[
  \mathbb P_{\rm corner}(T_B^{\rm CT}>s)
  \ge \|f\|_{2,\pi}^2
       \exp\!\left[-s\langle f,\mathscr L_B f\rangle_\pi/\|f\|_{2,\pi}^2\right]
\]
for \(0\le f\le1\) vanishing on \(B\) and \(\pi\equiv1/N\). Centred at the opposite corner, use Euclidean distance \(r\), \(R'=3R\), \(L_0=L/4\), \(h=\log(L_0/R')\), and take \(f=0\) for \(r\le R'\), \(f=1\) for \(r\ge L_0\), \(f=\log(r/R')/h\) between. Then
\[
 \|f\|_{2,\pi}^2=1-o(1),\qquad
 \langle f,\mathscr L_B f\rangle_\pi
             =\frac{\pi/2+o(1)}{N h},\qquad
 h=\tfrac14\log N+O(\log\log N).                                         \tag{3}
\]
The torus log-energy calculation applies in a quadrant, so the leading integral is \((\pi/2)\log(L_0/R')\) before the \(h^{-2}\) factor, instead of \(2\pi\log(L_0/R')\). For clarity, orient both coordinate edges away from the opposite corner, once each. For an interior-annulus point with coordinate vector \(x\) in the quadrant, the two squared increments sum to \(1/(h^2 r^2)+O(1/(h^2 r^3))\), by the gradient of \(\log r\). Unit-square integration over the quadrant gives the leading integral, with error \(O(1/R')\) before \(h^{-2}\): both radial end shells and the strips along the coordinate axes have integral of \(r^{-2}\) of size \(O(1/R')\). Missing external edges at the two distant sides are in the constant part of \(f\). This proves the energy coefficient; the norm tends to one because outside any fixed small macroscopic quarter-disk the logarithmic ratio tends uniformly to one.

It is essential not to lose a factor at boundary vertices when returning to step time. Use the four-lift construction dynamically. The total number \(J(s)\) of jumps of the underlying \((2L)^2\)-torus rate-four walk by time \(s\) is Poisson(\(4s\)). Subtract the invisible jumps \(I(s)\) (those folded to the same vertex) to obtain the number of actual discrete grid steps \(J(s)-I(s)\). The intensity of invisible jumps is \(4-d_{X_s}\), at most the sum of the two indicators that a coordinate is at a path endpoint. Uniformly in the start, the one-dimensional reflecting transition kernel is at most \(C(1+t)^{-1/2}+C/L\), by summing the cosine expansion with \(\lambda_k\ge4 k^2/L^2\) (for \(t\le1\) use the trivial bound). Hence
\[
                    \mathbb E I(s)\le C(\sqrt s+s/L).
\]
For \(u=bN(\log N)^2\), \(0<b<1/\pi\), take \(s=(1+\delta)u/4\) with a small fixed \(\delta>0\). The probability that the grid jump count by \(s\) is at most \(u\) is bounded by a Poisson Chernoff term \(e^{-c_\delta u}\) plus \(\mathbb P(I(s)\ge\delta u/2)=O_\delta(N^{-1/2})\), by the expectation bound. This is negligible relative to the continuous hitting survival from (3), whose lower bound is \((1-o(1))\exp[-(\pi b(1+\delta)/2+o(1))\log N]\). Indeed choose \(\delta>0\) small so its power exponent is \(<1/2\). If \(T_B^{\rm CT}>s\) but its visible step count to hit is \(\le u\), necessarily the visible jump count by \(s\) is \(\le u\). Subtracting the just-bounded event therefore gives a discrete hitting tail at \(u\) of at least \(N^{-\beta}\) for some \(\beta<1/2\).

The independent maximum for the last \(K\) walks exceeds \(u\) with probability \(1-o(1)\), and their past localization event transfers the lower bound. Taking all \(b<1/\pi\) completes convergence in probability from a corner; the uniform tail integrability from §1 gives mean convergence and identifies the worst-origin expected equivalent. This proof does not replace the step kernel by a lazy walk at the boundary or identify a constant for the parallel dynamics.
