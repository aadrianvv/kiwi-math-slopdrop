# Zeros and ones of a two-parameter walk: a noncancelling Brownian-sheet limit

**Research draft, 19 December 2026.** [Khoshnevisan–Révész (2010), *Zeros of a two-parameter random walk*, §4 Question 5, final author PDF p. 18](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=18) ask what can be said about their zero count minus the count of sites with value one. On the natural scale \(N\), these counts have a common Brownian-sheet local-time limit, but with different coefficients: the zero count's bulk coefficient is \(3/2\), the one count's \(1/2\). Thus the difference does not cancel. This is a joint weak limit, not a pathwise convergence of the normalized counts.

Let \(S(i,j)=\sum_{u\le i,v\le j}X_{u,v}\) for independent symmetric signs on positive indices, with \(S=0\) on the axes. Let \(B(s,t)\) be the standard real Brownian sheet (covariance \((s\wedge s')(t\wedge t')\)), and write \(\mathcal L_0\) for its zero time-occupation density as a measure on \([0,1]^2\), constructed below. For fixed integer \(k\) set
\[
  \mu_{N,k}=\frac1N\sum_{i,j=1}^N \mathbf1_{\{S(i,j)=k\}}
                               \delta_{(i/N,j/N)}.
\]
Let \(B_N\) be the bilinear interpolation of \(S(i,j)/N\) on its scaled grid. For any finite family of fixed levels, jointly with \(B_N\Longrightarrow B\) in the continuous-function topology,
\[
           \mu_{N,k}\Longrightarrow c_k\mathcal L_0,\qquad
           c_k=\begin{cases}3/2,&k\ \text{even},\\[2pt]1/2,&k\ \text{odd}.\end{cases}
           \tag{1}
\]
The measures have their usual weak topology. In particular with \(\gamma_N,\gamma'_N\) defined by the **printed** sums over \([0,N]^2\) (including axes),
\[
 \left(\frac{\gamma_N}{N},\frac{\gamma'_N}{N},
       \frac{\gamma_N-\gamma'_N}{N}\right)
   \Longrightarrow \left(2+\tfrac32 L_0,\ \tfrac12 L_0,\ 2+L_0\right),
 \quad L_0=\mathcal L_0([0,1]^2).
 \tag{2}
\]
The deterministic \(2\) is omitted if the prose convention \([1,N]^2\) is used instead. The random variable \(L_0\) is finite, strictly positive a.s., and nonconstant, with \(\mathbb E L_0=4/\sqrt{2\pi}\). Thus either convention gives a positive nondegenerate limit. On the measure level, including axes at \(k=0\) adds the two deterministic length measures on the axes; that adjustment is absent for \(k=1\).

## 1. Smoothing and the limiting field

Use a nonnegative continuous compactly supported mollifier \(\varphi_\eta(x)=\eta^{-1}\varphi(x/\eta)\) with integral one. For each fixed \(s>0\), \(t\mapsto B(s,t)\) is a Brownian motion of variance \(s\) per unit time. Let \(L_{s,t}^{\mathrm{time}}(x)\) denote the local time density for integration against \(dt\), not quadratic variation. Its jointly continuous version at fixed \(s\) gives the finite measure \(d_t L_{s,t}^{\mathrm{time}}(0)\). For continuous \(f(s,t)\), the limit at each such \(s\) of
\(\int_0^1 f(s,t)\varphi_\eta(B(s,t))dt\) is \(\int f(s,t)d_t L_{s,t}^{\mathrm{time}}(0)\). Convergence holds also in \(L^2\): the two-time normal density is bounded by \(C/[s\sqrt{t(t'-t)}]\) for \(0<t<t'\), and continuous in its two values; dominated convergence of the two-mollifier correlations proves \(L^2\)-Cauchy and identifies the limit with the pathwise one. The \(L^2\) norm here is at most \(C\|f\|_\infty/\sqrt s\), uniformly in \(\eta\). Integrating in \(s\) by Minkowski and dominated convergence defines
\[
 \mathcal L_0(f)=\int_0^1\int_0^1 f(s,t)\,d_t L_{s,t}^{\mathrm{time}}(0)\,ds
      =L^2\!-\!\lim_{\eta\downarrow0}\int_{[0,1]^2}f\,\varphi_\eta(B)\,ds\,dt.
 \tag{3}
\]
Measurable versions for the integrals in \(s\) follow by taking limits of the measurable mollified occupation, using Fubini for the fixed-line constructions. The same proof applies with integration restricted to a rectangle away from the axes, or to the complement of such a rectangle. This yields a positive finite measure from the integrated one-dimensional local-time measures. The one-dimensional occupation density is positive at zero for Brownian motion started there, at time 1, almost surely; Fubini thus gives \(L_0>0\) almost surely. The mean is the integral of the one-point density \((2\pi st)^{-1/2}\). Nonconstancy follows by the strictly positive integrated covariance: for distinct interior parameter points, the bivariate Gaussian zero density strictly exceeds the product of the one-point zero densities (their covariance is strictly positive and the determinant is nonzero). Dominated moment convergence on interior rectangles and (3) on the full square give the positive variance, since the nonnegative bivariate densities have increasing interior integrals and the limits of the second moments and means exist.

For the scaled walk, the ordinary multiparameter invariance principle gives \(B_N\Longrightarrow B\); here it also follows directly by rectangle-increment CLT for finite-dimensional distributions and a uniform bound \(\mathbb E|B_N(s,t)-B_N(s',t')|^p\le C_p(|s-s'|+|t-t'|)^{p/2}\) for any \(p>4\). To see the bound, first at grid points on a common row or column apply the moment bound for a sum over a rectangular strip; for a single fractional step use its linear interpolation factor \((N|s-s'|)^p\) (or the same in \(t\)). Splitting a general increment at grid edges and along coordinate directions yields the displayed bound. The two-dimensional Kolmogorov criterion gives tightness. At fixed \(\eta>0\), the Riemann-sum quantity
\[
 \nu_{N,\eta}(f;\delta)=N^{-2}
     \sum_{(i/N,j/N)\in[\delta,1]^2}
                     f(i/N,j/N)\varphi_\eta(S(i,j)/N)
\]
then converges jointly with \(B_N\) to \(\int_{[\delta,1]^2} f\varphi_\eta(B)\). The grid interpolation error is \(o_{\Pr}(1)\) since the field moduli are tight and \(f,\varphi_\eta\) are continuous bounded on the relevant domains.

## 2. Two-point lattice estimates and parity

For two index rectangles anchored at zero corresponding to sites \(p=(i,j)\), \(q=(i',j')\), let \(A\) be the number of common summands, \(D_1,D_2\) the two exclusive counts. Then the two field values have the form \(U+V,U+V'\), where \(U,V,V'\) are independent sums of \(A,D_1,D_2\) signs. For all integer values \(k,\ell\),
\[
 \Pr(S(p)=k,S(q)=\ell)
  \le \frac{C}{\sqrt{A+1}\sqrt{D_1+D_2+1}},
 \tag{4}
\]
by conditioning on \(V,V'\), bounding the mass of \(U\), and using that \(V-V'\) is a symmetric sum of \(D_1+D_2\) signs. On the restricted grid both coordinates of both sites are at least \(\delta N\), so \(A\ge\delta^2N^2\) and \(D_1+D_2\ge\delta N (|i-i'|+|j-j'|)\), as follows by splitting the symmetric difference into row and column strips. If \(d=|i-i'|+|j-j'|\ge1\), the normalized bound in (4), multiplied by \(N^2\), is at most \(C_\delta(d/N)^{-1/2}\); on the diagonal it is \(C_\delta N\). In the normalized double grid sums \(N^{-4}\sum_{p,q}\), the diagonal contributes \(O_\delta(1/N)\) under this bound. Pairs with \(1\le d\le\varepsilon N\) contribute \(O_\delta(\varepsilon^{3/2})\), using at most \(C d\) partners at distance \(d\) from each site. Away from this small diagonal neighborhood, the remaining near-equal-coordinate strips each have vanishing total bound as their width tends to zero. This supplies uniform integrability at all shared-coordinate and diagonal sets used below.

On compact regions of parameter pairs separated from the axes and both equal-coordinate planes, for bounded \(k/N,\ell/N\) the two-point local limit is
\[
 N^2\Pr(S(p)=k,S(q)=\ell)
     =4\, g_{p/N,q/N}(k/N,\ell/N)+o(1)
 \tag{5}
\]
when \(k\equiv ij\pmod2\) and \(\ell\equiv i'j'\pmod2\), and the probability is zero otherwise. Here \(g\) is the nonsingular joint Gaussian density of the two sheet values. For nested rectangles, use the two independent binomial masses of the common sum and the difference, each of lattice step two and both of order \(N^2\) summands. For crossing rectangles, \(A,D_1,D_2\) are all bounded below by \(cN^2\); sum \(p_A(r)p_{D_1}(k-r)p_{D_2}(\ell-r)\) over \(r\equiv A\bmod2\). Once the two displayed parities hold they are the only constraints: for every such \(r\), both residual values have the required parity. Uniform Stirling asymptotics give a factor \(2/N\) in each term-density, and lattice Riemann-sum mesh \(2/N\) for \(r/N\) removes one factor, leaving exactly \(4/N^2\). The truncation \(|r|>CN\) has error at most \(N^{-2}C' e^{-cC^2}\), by the two uniform exclusive mass bounds and the common sum's Gaussian tail. This also proves uniformity in (5).

## 3. From smooth occupation to one lattice level

Fix \(\delta>0\) and restrict \(\mu_{N,k}(f)\) to the same grid square \([\delta,1]^2\), writing \(\mu_{N,k}(f;\delta)\). A site has even \(ij\) exactly on three of the four parity classes \((i\bmod2,j\bmod2)\), and odd \(ij\) on the other one. Write \(w_k=3/4\) for even \(k\) and \(1/4\) for odd \(k\). Riemann sums over fixed parity classes give the factor \(w_k\) at each site independently in the **summation parameters**, not an independence assertion about field values.

For brevity put \(K=[\delta,1]^2\), which will stay a positive distance from the axes. Equations (4)–(5) and parity Riemann summation give
\[
\begin{split}
 \lim_N\mathbb E[\mu_{N,k}(f;\delta)^2]
 &=4w_k^2\iint_{K^2} f(s)f(t)\, g_{s,t}(0,0)\,ds\,dt,\\
 \lim_N\mathbb E[\mu_{N,k}(f;\delta)\nu_{N,\eta}(f;\delta)]
 &=2w_k\iint_{K^2} f(s)f(t)
             \int_{\mathbb R}\varphi_\eta(z)g_{s,t}(0,z)\,dz\,ds\,dt .
\end{split}
 \tag{6}
\]
In the mixed expression first fix the parity of the exact site. At the smoothed site the sum over its allowed output values has Riemann-sum mesh \(2/N\) in the scaled value; therefore it contributes \(N/2\) times the output integral. This cancels one lattice factor in (5), regardless of that site's coordinate parity. For any fixed \(\eta\) the bound (4) controls the mixed sums too, since \(N^{-1}\sum_\ell |\varphi_\eta(\ell/N)|\) stays bounded. Thus first omit the strips near the equal-coordinate planes, use the uniform limit, then add them back by the integrable estimate. The Gaussian analog of (4), with normalized area counts, follows likewise by conditioning on the two exclusive independent Gaussian sums and bounding their difference; its singularity bound on \(K\) is \(C_\delta\|s-t\|_1^{-1/2}\).

At fixed \(\eta\), \(\nu_{N,\eta}(f;\delta)\) converges jointly with the field to its continuum counterpart, and its boundedness gives convergence of its second moment. By (3) and dominated convergence of the Gaussian integrals in (6) (using also \(\int\varphi_\eta=1\)), this establishes
\[
 \lim_{\eta\downarrow0}\limsup_{N\to\infty}
     \mathbb E\big|\mu_{N,k}(f;\delta)-2w_k\,\nu_{N,\eta}(f;\delta)\big|^2=0.
 \tag{7}
\]
The usual convergence-together argument for any finite list of \(f,k\), jointly with the field, identifies the desired restricted limiting measures.

Finally, uniformly in the chosen fixed level, the expected mass of \(\mu_{N,k}\) in the union of the positive-coordinate strips \(i\le\delta N\) or \(j\le\delta N\) is at most \(C\sqrt\delta\). Indeed use the binomial mass bound \(C/\sqrt{ij}\) and sum first over the thin coordinate, then divide by \(N\). The corresponding continuum expected mass is bounded the same way using its one-point density. Markov's inequality now removes the restriction \(K\), first for finitely many tests and then for the weak measure topology by tightness of total masses on the compact square and a countable dense test family. This proves (1), with \(c_k=2w_k\). The deterministic axes add \(2N+1\) zeros and no ones at the level of total counts. This yields (2) exactly under the printed convention, completing the stated weak-limit answer.
