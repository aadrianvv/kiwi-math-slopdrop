# An equal-means anisotropic walk with an arcsine range limit, and the general moving-Green law

Research manuscript, 19 December 2026. The proof was independently checked within this campaign. Same package as the existing anisotropic range counterexample, but answers the expectation-normalized question it left open.

[Csáki–Földes, *Some Open Questions About the Anisotropic Random Walks*, Entropy 26 (2024), 1082, §5, Question 10](https://pmc.ncbi.nlm.nih.gov/articles/PMC11675976/pdf/#page=10) ask whether the periodic range equivalent and strong law can be generalized assuming only the common half-line mean \(\gamma>1\). The [earlier equal-means example](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/anisotropic-walk-range-no-cesaro-limit.md) has two different subsequential expected \(N/\log N\) coefficients and explicitly leaves \(R_N/\mathbb E R_N\) open. Here the scaled expectation **has** a limit, but the scaled range has a nondegenerate affine-arcsine limit. In particular normalization by the actual expectation does not yield even a weak law. We also give the general functional subsequence description for every uniformly elliptic row profile and an exact weak-law criterion under equal means.

[Okamura, *Some Results for Range of Random Walk on Graph with Spectral Dimension Two*](https://arxiv.org/pdf/1903.07990#page=9), Theorems 1.3–1.5 and 1.8, gives extremal almost-sure bounds and earlier expectation oscillation on roughly square-lattice graphs. His proof of Theorem 1.3(i) uses short no-return windows, grouped by residue class, to dominate the range by a worst-site escape term. We retain the actual space-dependent conditional expectation and control the two-sided error, leading to a weighted occupation process, not just an upper bound or a nonconvergent mean. The periodic expected equivalent (Roerdink–Shuler), range laws (Nándori) and Brownian clocks for the spatial path (Csáki–Földes) are prior. The new conclusions concern the nonconstant Green-weighted range; no general nonelliptic claim is made.

## 1. Statements

At row \(j\), let the probability of each vertical step be \(p_j\), and of each horizontal step \(1/2-p_j\). Write
\[
 c_j=(2p_j)^{-1}-1,\qquad \gamma_j=1+c_j,\qquad \pi_j=2\gamma_j.
\]
Assume \(0<c_{\min}\le c_j\le c_{\max}<\infty\). Start \(X=(X^1,X^2)\) at zero, put \(R_m=|\{X_0,\ldots,X_m\}|\) and \(G_j(N)=\sum_{r=0}^N P_{(0,j)}(X_r=(0,j))\). Define step functions on \(\mathbb R\) by using \(j=\lfloor\sqrt N\,x\rfloor\):
\[
 a_N(x)=\gamma_j,\qquad b_N(x)=\gamma_j\,\frac{\log N}{G_j(N)}.
\tag{1}
\]
On every subsequence on which \((a_N,b_N)\) tends weak-* in \(L^\infty(\mathbb R)\) to \((a,b)\), let \(B,W\) be independent standard Brownian motions started at zero and set
\[
 A(s)=\int_0^s a(B_v)\,dv,\qquad \tau=A^{-1}.
\]
Then, jointly on every compact time interval, after linear interpolation,
\[
 \left(\frac{X^1_{\lfloor Nt\rfloor}}{\sqrt N},
       \frac{X^2_{\lfloor Nt\rfloor}}{\sqrt N},
       \frac{R_{\lfloor Nt\rfloor}\log N}{N}\right)
 \ \Longrightarrow\
 \left(W_{t-\tau(t)}, B_{\tau(t)}, \int_0^{\tau(t)} b(B_v)\,dv\right).
\tag{2}
\]
Every sequence has such a further subsequence. All fixed positive moments of the range coordinate at fixed times converge, as do mixed positive-power moments at any fixed finite list of times.

If the two Cesàro means \(\lim_{r\to\infty}r^{-1}\sum_{j=1}^r\gamma_{\pm j}\) exist and equal \(\gamma\), then \(a=\gamma\) on every subsequence. In this case
\[
 R_N/\mathbb E R_N\ \longrightarrow\ 1\quad\text{in probability}
 \quad\Longleftrightarrow\quad
 \text{every weak-* cluster point of } b_N\text{ is constant a.e.}
\tag{3}
\]
The constants in this criterion need not agree across subsequences.

In the explicit example in §4 choose distinct \(u,v>0\), \(c_*=(u+v)/2\), \(\gamma=1+c_*\), and write
\[
 b_+=2\pi\sqrt{c_*},\qquad b_-=\pi(\sqrt u+\sqrt v).
\]
Both half-line means equal \(\gamma\). The full sequence satisfies
\[
 \frac{R_N\log N}{N}
 \ \Longrightarrow\ \frac{b_-+(b_+-b_-)\mathsf A}{\gamma},
 \qquad
 \mathsf A\sim\operatorname{Beta}(1/2,1/2).
\tag{4}
\]
The scaled mean converges to \((b_++b_-)/(2\gamma)\), and the actual scaled variance converges to \((b_+-b_-)^2/(8\gamma^2)>0\). The expectation-normalized range does not converge in probability to any random variable on the walk's probability space.

## 2. A two-sided approximation by the moving Green weight

We first prove, for every fixed \(T>0\), uniformly in the initial vertex,
\[
 \mathbb E \max_{m\le TN}
 \left|\frac{R_m\log N}{N}
       -\frac1N\sum_{i=0}^{m-1}\frac{\log N}{G_{X^2_i}(N)}\right|
 \le C_T\,\frac{\log\log N}{\log N}\qquad(N\text{ sufficiently large}).
\tag{5}
\]
This section apart from the heat-kernel proof applies to any countable time-homogeneous Markov chain with the same uniform bounds on its diagonal probabilities and truncated Green function.

Write \(G_z(m)=\sum_{r=0}^m P_z(X_r=z)\), \(F_z(m)=P_z(T_z^+>m)\). The uniformly elliptic walk satisfies
\[
 P_z(X_r=z)\le C/(r+1),\qquad P_z(X_{2r}=z)\ge c/(r+1).
\tag{6}
\]
For the lower bound \(X_r-z\) is a martingale with second moment \(r\); at least \(3/4\) of its mass lies in a ball of radius \(2\sqrt{r+1}\) and cardinality \(O(r+1)\). Cauchy–Schwarz and reversibility, with weights \(\pi_j\) comparable to one, give the result. For the upper bound apply a Nash inequality to \(Q=P^2\) on each parity class. Its uniformly positive diagonal-neighbor transitions and comparable weights dominate the usual square-lattice energy after the linear change of axes on that class. The standard two-dimensional inequality \(\|f\|_2^4\le C\|f\|_1^2\mathcal E_Q(f)\) follows there by Fourier splitting into frequencies below and above radius \(r\le1\): \(\|f\|_2^2\le C r^2\|f\|_1^2+C r^{-2}\mathcal E_Q(f)\); choose \(r\) a sufficiently small fixed multiple of \(\|f\|_2/\|f\|_1\) and absorb. With the reversible norms and \(f_r=Q^r(\mathbf1_z/\pi_z)\), positivity of the spectrum of \(Q\) gives \(\|f_r\|_2^2-\|f_{r+1}\|_2^2\ge\mathcal E_Q(f_r)\). Since \(\|f_r\|_1=1\), the resulting reciprocal recursion gives \(\|f_r\|_2^2\le C/(r+1)\). This yields the return bound at multiples of four, hence at all even times by monotonicity \(P_z(X_{2r}=z)=\|P^r\mathbf1_z\|_2^2/\pi_z\); odd returns vanish. In particular \(G_z(m)\asymp\log(m+2)\) uniformly.

The identity \(1=\sum_{r\le m}P_z(X_r=z)F_z(m-r)\) yields \(F_z(m)G_z(m)\le1\). At time \(2m\), the part of this sum with \(r\le m\) is at most \(F_z(m)G_z(m)\); the remaining terms total at most \(C m^{-1}\sum_{r<m}F_z(r)=O(1/\log(m+2))\). Thus
\[
 F_z(m)=G_z(m)^{-1}+O(\log^{-2}(m+2))
\tag{7}
\]
uniformly. Fix \(s=\lfloor N/(\log N)^{10}\rfloor\), \(M=\lfloor TN\rfloor\). For \(s\le h\le\max(N,M)\), the absolute Green difference \(|G_z(h)-G_z(N)|\) is \(O_T(\log\log N)\) by (6). From (7),
\[
 \sup_{z,\ s\le h\le\max(N,M)}
       |F_z(h)-G_z(N)^{-1}|
 =O_T(\log\log N/\log^2 N).
\tag{8}
\]

Let \(I_i^m\) mean no return to \(X_i\) from \(i+1\) through \(m\), so \(R_m=\sum_{i\le m}I_i^m\). For \(i\le M-s\), put \(J_i=I_i^{i+s}\) and \(D_i=J_i-F_{X_i}(s)\). For \(i\le m-s\), \(0\le J_i-I_i^m\le J_i-I_i^M\); the latter indicators summed over all \(i\le M-s\) have expectation \(O_T(N\log\log N/\log^2 N)\) by (8) and the Markov property. The last \(s\) positions in \(R_m\) are bounded by \(s\) deterministically, also covering horizons below \(s\) up to an additive one. For each residue class modulo \(s\), the \(D_i\) there are martingale differences relative to the filtration whose \(i\)-th difference is measurable at time \(i+s\); it starts with conditional mean zero at time \(i\). By Doob and Minkowski, the \(L^2\) norm of the maximum of the whole partial sum is at most \(2s\sqrt{1+M/s}=O_T(\sqrt{Ns})\). Replacing \(F_{X_i}(s)\) by \(1/G_{X_i}(N)\) uses (8); restoring at most \(s+1\) omitted terms costs \(O(s+1)\). Multiplication by \(\log N/N\) proves (5). In particular no independence of overlapping no-return indicators has been assumed.

For every fixed integer \(r\ge1\) one also has
\[
 \sup_{N\ge2,z}\mathbb E_z[(R_{\lfloor TN\rfloor}\log N/N)^r]<\infty .
\tag{9}
\]
Indeed, for \(0\le i_1<\cdots<i_q\le M\) the product of their \(I^M\) indicators is bounded by the events of no returns through the next listed time, or through \(M\) for the final indicator. Conditioning backwards at the listed times and using (7) bounds its expectation by \(\prod_{\ell=1}^q C/\log(i_{\ell+1}-i_\ell+2)\), where \(i_{q+1}=M\). The gaps determine \(i_1\), and their sum can be dropped as a restriction. The sum over each gap of the upper bound is \(O_T(N/\log N)\). This gives factorial moments through order \(r\), then (9). Hence convergence of the interpolated range in distribution implies the stated positive-moment convergence by uniform integrability at a higher order.

## 3. Convergence of the random clock and of triangular-array row weights

Let \(Z_m\) be the simple symmetric vertical jump skeleton. At row \(Z_m\) an independent (conditional on the entire skeleton) positive geometric holding duration \(D'_m\) of mean \(\gamma_{Z_m}\) counts the steps through the next vertical move. The horizontal signs form another independent simple symmetric walk \(U_m\), independent of \(Z,D'\). This is an exact construction: choose all vertical signs, generate the geometric numbers of horizontal failures before each next vertical success, and choose a fresh horizontal sign at each failure. If \(H_l=\sum_{m<l}D'_m\) and \(V_i=\max\{l:H_l\le i\}\), then \(X^2_i=Z_{V_i}\) and \(X^1_i=U_{i-V_i}\).

For a deterministic bounded row weight \(w_N(j)\), the physical sum \(\sum_{i<\lfloor Nt\rfloor}w_N(X_i^2)\) equals \(\sum_{m<V_{\lfloor Nt\rfloor}}D'_m w_N(Z_m)\) up to the final incomplete duration times the uniform bound. The incomplete-duration error is \(O_{\mathbb P}(\log N)\) uniformly through fixed \(TN\), by the uniform geometric tails and \(V_{\lfloor TN\rfloor}\le TN\). The conditional centered sums with \(D'_m-\gamma_{Z_m}\), divided by \(N\), converge uniformly on \(m\le KN\) to zero in \(L^2\) for each fixed \(K\), by Doob and the uniform conditional variance bound. This applies both to \(w_N=1\) for the clock and to \(w_N(j)=\log N/G_j(N)\) for (5).

Here is the weighted invariance principle used on the skeleton. Suppose \(f_N\) is a uniformly bounded family constant on the cells \([j/\sqrt N,(j+1)/\sqrt N)\), converging weak-* to \(f\). Then jointly with the ordinary Donsker limits of \(Z,U\),
\[
 \frac1N\sum_{m<Ns} f_N(Z_m/\sqrt N)
 \ \Longrightarrow\ \int_0^s f(B_v)\,dv
\tag{10}
\]
uniformly on compact time intervals, with the same conclusion for any fixed finite family of weights. To show this without a local time invariance theorem, fix \(L<\infty\) and approximate \(f\) in \(L^1([-L-1,L+1])\) by a uniformly bounded smooth function \(g\) with error at most \(\eta\). Weak-* convergence and the uniform bounds imply uniform convergence of the primitives \(\int_0^x(f_N-f)\) on that interval (first at fixed rational endpoints, then by equicontinuity). The discrete forcing \(w_j=f_N(j/\sqrt N)-g(j/\sqrt N)\) has all one-sided prefix sums from zero bounded by \((\eta+o(1))\sqrt N\) through distance \(L\sqrt N+1\), with an additional \(o(\sqrt N)\) Riemann error for \(g\). Solve \((h(j+1)-2h(j)+h(j-1))/2=w_j\) by two sums, anchoring \(h(0)=0\), \(h(1)-h(0)=0\). On this interval its increments are \(O((\eta+o(1))\sqrt N)\) and its values \(O_L((\eta+o(1))N)\).

Stopped at exit from \([-L\sqrt N,L\sqrt N]\), \(h(Z_l)-\sum_{m<l}w_{Z_m}\) is a martingale; its increments obey the same first-difference bound up to the enlarged boundary. Doob bounds the normalized maximum of the forcing sum through time \(KN\) in \(L^2\) by \(C_{L,K}(\eta+o(1))\). The exit probability is \(O_K(L^{-2})\). Brownian additive integrals of \(f-g\) before exit are bounded in expected absolute supremum by \(C\sqrt K\,\eta\), since the normal density at time \(v>0\) is bounded by \(C/\sqrt v\). The smooth weights obey (10) directly by Donsker and continuous mapping. Let \(\eta\downarrow0\), then \(L\uparrow\infty\), proving (10). The bounded representatives of \(f\) are immaterial since Brownian motion spends zero Lebesgue time in null spatial sets. Floors or linear interpolation cause at most \(O(N^{-1})\) error in the weighted sums.

Apply (10) to the two weights (1). By (6), both are bounded above and bounded away from zero, uniformly in \(N,x\). Weak-* limits exist subsequentially by Banach–Alaoglu and separability of \(L^1\). For the clock, \(H_{\lfloor Ns\rfloor}/N\) has limit \(A(s)\), a strictly increasing bi-Lipschitz function with \(A(s)\ge s\). Consequently \(V_{\lfloor Nt\rfloor}/N\) converges jointly to \(\tau(t)\): uniform convergence of monotone clocks to a continuous strictly increasing clock gives uniform inverse convergence wherever the clock is defined, and one may take skeleton horizons larger than \(TN\). Apply the same time change to the weighted sum and the two independent Donsker paths. The limit horizontal time \(t-\tau(t)\) is nonnegative, nondecreasing. By (5) this proves (2). Conversely any subsequential law has a further subsequence whose bounded fields converge weak-*, so (2) describes all subsequential laws.

When the Cesàro means equal \(\gamma\), taking differences of prefixes and approximating arbitrary \(L^1\) tests by bounded compactly supported step functions shows \(a_N\rightharpoonup^*\gamma\). For completeness, if \(b\in L^\infty\), then \(\int_0^T b(B_s)\,ds\) is deterministic for one \(T>0\) **only if** \(b\) is a.e. constant. Let \(P_s\) be the Gaussian heat semigroup and \(v(t,x)=\int_0^{T-t}P_s b(x)\,ds\). For bounded smooth mollifications \(b_\epsilon\), Itô applied to \(v_\epsilon(t,B_t)+\int_0^t b_\epsilon(B_s)\,ds\) gives variance \(\mathbb E\int_0^T|\partial_x v_\epsilon(t,B_t)|^2\,dt\). This passes to the limit by dominated convergence: \(b_\epsilon\to b\) at Lebesgue points and \(B_s\) has a density for \(s>0\); the smoothed heat gradients converge and are dominated before the \(s\)-integration by \(C\|b\|_\infty s^{-1/2}\). The same domination shows that \(\partial_x v\) is continuous on \(0<t<T\). Zero variance and strictly positive normal densities force \(\partial_x v=0\) there everywhere. As \(t\uparrow T\), \(v(t,x)/(T-t)\to b(x)\) at Lebesgue points, implying constancy a.e. By (9), all subsequential normalized means in (2) converge to their positive limiting means. Applying this deterministic criterion and subsequence compactness proves both directions of (3).

## 4. A full nondegenerate limit with equal means

Set \(c_j=c_*\) for \(j\ge0\), and likewise in a fixed small central window. On the negative half-axis, for the annulus \(2^k\le -j<2^{k+1}\) with integer \(k\ge4\), put \(k\) successive pairs of \(d_k=\lfloor2^k/(2k)\rfloor\) rows of type \(u\) followed by \(d_k\) of type \(v\). Put the fewer than \(2k\) remaining rows at type \(c_*\). Each full annulus has exactly mean \(c_*\); the incomplete annulus gives prefix discrepancy \(O(r/\log r)\) through \(-r\). The analogous negative-side mean of \(\sqrt{c_j}\) is \((\sqrt u+\sqrt v)/2\): the incomplete annulus has that same order of discrepancy, and the exceptional rows in all complete annuli total \(O((\log r)^2)\). These statements imply the weak-* convergence of the positively rescaled step profiles to their respective constant half-side means, by the interval-testing argument of §3.

We check the required weighted Green profile, which cannot be inferred merely from the fixed-start on-diagonal return law. Let \(r_N=\lfloor\sqrt N/(\log N)^4\rfloor\), \(s=\lfloor N/(\log N)^{10}\rfloor\). At a row more than \(r_N\) from every type boundary, couple the walk with the homogeneous conductance \(c\) equal to that row's type until vertical distance \(r_N\) from the starting point. The vertical martingale has bounded increments, so the probability of failure by time \(s\) is at most \(2\exp[-r_N^2/(2s)]\) by the maximal Azuma inequality. Therefore the Green sum up to \(s\) differs from its homogeneous value by \(o(1)\), uniformly on those rows. The homogeneous walk, of period two and one-step covariance \(\operatorname{diag}(c,1)/(1+c)\), has by the lattice local CLT
\[
 G^{(c)}(s)\sim \frac{1+c}{2\pi\sqrt c}\log s.
\]
Indeed the two period points double the normal density at even times, whose reciprocal-time sum carries a factor one-half. By (6), the extra Green sum between \(s\) and \(N\) is \(O(\log\log N)\). Thus \(b_N(j/\sqrt N)=2\pi\sqrt{c_j}+o(1)\) uniformly off the boundary rows. In every fixed compact rescaled interval the number of row boundaries is \(O((\log N)^2)\), so the bad rows number \(O((\log N)^2(r_N+1))=o(\sqrt N)\). Their rescaled measure tends to zero and the profiles are bounded. The full weak-* limit is hence \(b_+\) on the positive half-line and \(b_-\) on the negative one. Both differ since \(\sqrt{\cdot}\) is strictly concave.

Formula (2) now gives the entire range limit
\[
 \frac{b_-t}{\gamma}+(b_+-b_-)\int_0^{t/\gamma}\mathbf1_{\{B_s>0\}}\,ds .
\]
At \(t=1\), the classical Brownian arcsine law gives (4), and (9) gives the mean and variance conclusions. For the last probability assertion, compare size \(N\) with size \(2N\) on the same path using (2) on \([0,2]\) and the convergent mean. If \(R_N/\mathbb E R_N\) converged in probability, the difference between these two expectation-normalized variables would converge in probability to zero. Their joint limit instead uses the Brownian positive fractions over \([0,1/\gamma]\) and \([0,2/\gamma]\), which differ with positive probability. For instance, Brownian full support gives positive probability of paths positive with a fixed margin on most of the first interval and negative with a fixed margin on most of the second, with short allowed transition intervals. This proves the claimed nonconvergence even though the expectation-normalized sequence does have a full distributional limit.