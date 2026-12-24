# Sharp observation-time windows for Aldous's Bayesian Laplacian on paths

Let the known edge support be the path on \(n\) vertices, with edge \(i\) between vertices \(i\) and \(i+1\) and true conductance \(w_{i,n}\in[m,M]\) for fixed \(0<m\le M<\infty\). At a deterministic time \(t=t_n\to\infty\) observe independent \(N_i\sim\operatorname{Poi}(t w_{i,n})\). Independently given the counts, draw conductances
\[
 C_i\mid N_i\sim \operatorname{Gamma}(N_i+1,\text{rate }t+\rho),
 \qquad \rho\in\{0,1\}.
\]
Here \(\rho=0\) is the normalized Poisson likelihood as a density in the conductance (flat prior); \(\rho=1\) uses the proper rate-one exponential prior and also gives the stated exponential initialization at \(t=0\). Write \(L_n^{\rm post}\) for the unnormalized positive Laplacian, with vertex counting measure, and \(0=\lambda_0<\lambda_1\le\cdots\) for its spectrum.

This is the known-path-support case of [Aldous's Bayesian graph-Laplacian questions](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), under the normalized Gamma conventions just specified. The page's displayed factor \(t^{-1}\) does not normalize the density in the conductance; the flat-prior normalization is \(t\) times the displayed Poisson probability with mean \(st\). Its motivating [Aldous–Li paper](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf#page=2) appeared in 2018 and treats the distinct frequentist direct-count observation model. The theorem here concerns posterior draws at deterministic times and does not assume that unobserved nonedges are assigned Gamma weights.

**Unit-path theorem.** For \(w_{i,n}=1\), with \(\lambda_1^{\rm true}\) the gap of the unit-weight path,
\[
 [1+(t_n+\rho)e^{-t_n}\log n]\,
 \frac{\lambda_1(L_n^{\rm post})}{\lambda_1^{\rm true}}
 \ \xrightarrow{\mathbb P}\ 1.
 \tag{1}
\]
In particular, if \(t_n=\log\log n+\log\log\log n+s+o(1)\), the gap ratio tends to \(1/(1+e^{-s})\). The ratio tends to one precisely when \(t_n-\log\log n-\log\log\log n\to+\infty\), and tends to zero precisely when this difference tends to \(-\infty\).

The mechanism is an inhomogeneous resistance limit, not an approximation of every conductance. Define
\[
 c_i=(t+\rho)e^{-t w_{i,n}},\quad
 r_i^*=\frac1{w_{i,n}}+c_i\log n,\quad
 A_n=\frac1n\sum_{i=1}^{n-1}r_i^*,\quad
 \eta_n=\frac1{n A_n}\sum_{i=1}^{n-1}r_i^*\,\delta_{i/n}.
 \tag{2}
\]
Let \(\eta_n\) converge weakly to \(\eta\), and \(\nu\) be the image of Lebesgue probability on \([0,1]\) by the distribution function \(F_\eta\). Choice of the CDF value at its countably many jump points is irrelevant. For a probability \(\nu\) on \([0,1]\), let \(\Lambda_j(\nu)\), \(j=0,1,\ldots\), be the min–max values of \(\int_0^1 |g'|^2/\int |g|^2\,d\nu\) on \(H^1([0,1])\), using \((j+1)\)-dimensional spaces on which the denominator is positive definite. Thus \(\Lambda_0=0\); the condition that \(\operatorname{supp}\nu\) have at least \(j+1\) points makes \(\Lambda_j\) finite.

**Inhomogeneous theorem.** For each such fixed \(j\),
\[
 n^2 A_n\lambda_j(L_n^{\rm post})\ \xrightarrow{\mathbb P}\ \Lambda_j(\nu).
 \tag{3}
\]
The same convergence holds deterministically for the path with resistance \(r_i^*\) on edge \(i\). In particular this allows resistance atoms and macroscopic insulating interfaces, as below.

## 1. Uniform cumulative resistance approximation

Put \(T=t+\rho\). Write \(R_i=C_i^{-1}=R_i^++R_i^0\), restricted respectively to \(N_i\ge1\) and \(N_i=0\) (set the term to zero otherwise). For positive counts,
\[
 \sup_{w\in[m,M]}\mathbb E\bigl|R_i^+-1/w\bigr|\ \longrightarrow\ 0.
 \tag{4}
\]
Indeed \(N_i/(tw)\to1\) in probability uniformly, and the ratio of a shape-\(N_i+1\), rate-one gamma to \(N_i+1\) does too, by its conditional variance bound on \(N_i\ge tm/2\). This gives convergence of \(R_i^+\) in probability to \(1/w\), uniformly. Its mean is \(T\mathbb E[N_i^{-1};N_i\ge1]\). On \(N_i\ge tw/2\), \(T/N_i\) is uniformly bounded and tends in probability to \(1/w\); on \(1\le N_i<tw/2\), the expectation is at most \(T e^{-c_m t}\) by Poisson concentration. Thus its mean tends to \(1/w\) uniformly. The convergence in \(L^1\) follows, for example, from \(\mathbb E|R_i^+-1/w|=\mathbb E(R_i^+-1/w)+2\mathbb E(1/w-R_i^+)_+\) and boundedness of the negative part. By (4) and Markov,
\[
 \max_{k<n}\left|\sum_{i=1}^k (R_i^+-1/w_{i,n})\right|=o_{\mathbb P}(n).
\]

The zero-count tail is
\[
 \mathbb P(R_i^0>x)=e^{-t w_{i,n}}\,[1-e^{-T/x}]\le c_i/x,\qquad x>0 .
\]
Let \(B_n=n A_n\) and \(Y_i=\min(R_i^0,B_n)\). The probability of any truncation is at most \((\sum c_i)/B_n\le1/\log n\) by (2). Also \(\operatorname{Var}(Y_i)\le2B_n c_i\) by integrating \(2x\,\mathbb P(R_i^0>x)\) up to \(B_n\). Kolmogorov's maximal inequality for the independent centered \(Y_i\) gives
\[
 \max_{k<n}\left|\sum_{i=1}^k(Y_i-\mathbb EY_i)\right|=o_{\mathbb P}(B_n).
\]
Their means satisfy \(\mathbb E Y_i=c_i[\log_+(B_n/T)+O(1)]\), uniformly: split the tail integral at \(x=T\), using \(1-e^{-T/x}=T/x+O(T^2/x^2)\) above that point. The difference from \(c_i\log n\), summed in absolute value and divided by \(B_n\), is bounded by
\[
 \frac{\sum c_i}{B_n}\bigl(O(1)+|\log A_n|+|\log T|\bigr)=o(1).
\]
Here \(A_n\) is uniformly bounded below, \(A_n=O(1+\log n)\) since \(\sup_{t\ge1}Te^{-mt}<\infty\), and \((\sum c_i/B_n)|\log T|\le O(Te^{-mt}|\log T|)\to0\). The positive-part function is one-Lipschitz, so this comparison is also valid when \(B_n<T\).

Combining the two parts proves the cumulative bound, including the total:
\[
 \max_{0\le k\le n-1}
 \frac{\left|\sum_{i\le k}R_i-\sum_{i\le k}r_i^*\right|}{n A_n}
 \ \xrightarrow{\mathbb P}\ 0.
 \tag{5}
\]

## 2. Spectrum in resistance coordinates

Set \(\mathcal R_n=\sum_i R_i\), and put vertex \(i\) at \(y_i=\sum_{h<i}R_h/\mathcal R_n\); the endpoints have coordinates \(0,1\). The proxy vertex coordinates \(y_i^*=\sum_{h<i}r_h^*/(n A_n)\) satisfy \(\max_i|y_i-y_i^*|\to0\) in probability by (5), and \(\mathcal R_n/(n A_n)\to1\). If \(\eta_n\Rightarrow\eta\), the empirical law of \(y_i^*\) converges weakly to \(\nu\) above. For details, for \(x\in((i-1)/n,i/n)\), \(F_{\eta_n}(x)=y_i^*\); the distribution functions converge at almost every Lebesgue \(x\), so pushforwards converge by bounded convergence. The empirical law of the actual \(y_i\) has the same limit in probability.

For any vector \(f_i\), let \(g\) interpolate it linearly on the resistance coordinates. Then
\[
 \frac{\sum_i C_i(f_{i+1}-f_i)^2}{\sum_i f_i^2}
 =\frac1{n\mathcal R_n}
       \frac{\int_0^1 |g'|^2\,dy}{n^{-1}\sum_i g(y_i)^2}.
 \tag{6}
\]
For any deterministic sequence of grids whose empirical law converges to \(\nu\), the \(j\)-th min–max value of the last quotient tends to \(\Lambda_j(\nu)\). To see the upper bound, take a fixed \((j+1)\)-dimensional \(H^1\) test space on which the limiting denominator is positive definite, sample its functions on the grid, and interpolate. The empirical denominator converges uniformly on this finite dimensional space, by weak convergence, while interpolation does not increase energy (Cauchy–Schwarz on each interval). For the lower bound, choose \(j+1\) empirical-orthonormal eigenvectors and interpolate. Their energies are uniformly bounded by the preceding upper bound; each has a grid site of absolute value at most one, so the interpolants are bounded and uniformly \(1/2\)-Hölder by Cauchy–Schwarz. Along a subsequence all converge uniformly and weakly in \(H^1\). The limiting family is \(\nu\)-orthonormal, and weak lower semicontinuity of energy on every linear combination gives the matching min–max lower bound. This argument works even if \(\nu\) has atoms or is supported away from some intervals. Applying it along almost surely convergent subsubsequences of the empirical laws proves the convergence in probability in (3).

This is the reflecting-endpoint form of the resistance-coordinate method; compare the Dirichlet operator approach of [Faggionato, Electron. J. Probab. 17 (2012), Theorem 2.1](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-17/issue-none/Spectral-analysis-of-1D-nearest-neighbor-random-walks-and-applications/10.1214/EJP.v17-1831.full). The specific triangular-array posterior resistance estimate (5) is the input here.

For the unit path, \(r_i^*=1+Te^{-t}\log n\) for every edge, so \(\eta=\nu\) are Lebesgue, \(\Lambda_j(\nu)=\pi^2j^2\), and \(A_n=(1-1/n)(1+Te^{-t}\log n)\). As \(\lambda_1^{\rm true}=2(1-\cos(\pi/n))\sim\pi^2/n^2\), (1) follows. In the stated critical window \(Te^{-t}\log n\to e^{-s}\). The precise off-window statements follow from monotone decrease of \(Te^{-t}\) for all sufficiently large \(t\), by comparison with fixed translates of the critical window.

## 3. A spatially localized Bayesian bottleneck

Suppose \(w_{i,n}=w(i/n)\) where \(w\) is positive and \(C^2\) on \([0,1]\), with unique minimum \(m=w(x_0)\) at an interior point \(x_0\), and \(w''(x_0)>0\). Take instead the window
\[
 m t_n=\log\log n+\tfrac12\log\log\log n+s+o(1).
 \tag{7}
\]
In this case the unnormalized deterministic resistance measures in (2) satisfy
\[
 \frac1n\sum_{i<n}r_i^*\delta_{i/n}
   \ \Rightarrow\ w(x)^{-1}dx+\kappa\delta_{x_0},
 \qquad
 \kappa=e^{-s}\sqrt{\frac{2\pi}{m w''(x_0)}}.
 \tag{8}
\]
Indeed the positive-count part is an ordinary Riemann sum. The zero-count part has factor \(Te^{-mt}\log n\) times the Riemann sum of \(e^{-t(w(x)-m)}\). The latter has mean asymptotic to \(\sqrt{2\pi/[t w''(x_0)]}\) and, normalized, concentrates at \(x_0\) by the elementary Gaussian Laplace method. The discrete sum has the same asymptotic since the integrand's Lipschitz constant is \(O(t)\), so the relative Riemann-sum error is \(O(t^{3/2}/n)\). For weak convergence it is enough to use the same argument without a test function and note that each fixed neighborhood complement has an exponentially smaller contribution than \(t^{-1/2}\), uniformly on the grid. With (7), \(\sqrt t e^{-mt}\log n\to e^{-s}/\sqrt m\), proving (8).

Here the limiting eigenvalues of \(n^2 L_n^{\rm post}\), at fixed index, are the min–max values in Lebesgue \(L^2(0,1)\) of the energy
\[
 \int_0^{x_0}w(x)|u'(x)|^2\,dx
 +\int_{x_0}^1w(x)|u'(x)|^2\,dx
 +\frac{|u(x_0+)-u(x_0-)|^2}{\kappa}
 \quad
 \text{on }H^1(0,x_0)\oplus H^1(x_0,1).
 \tag{9}
\]
In fact \(A_n\to A=\int w^{-1}+\kappa\), and the resistance coordinate
\(y(x)=A^{-1}(\int_0^x w^{-1}+\kappa\mathbf1_{x\ge x_0})\) has a gap of length \(\kappa/A\) across the interface. With \(u(x)=g(y(x))\), Lebesgue \(L^2\) mass equals the \(\nu\)-mass of \(g\). The energy \(\int |g'|^2/A\) equals the two integrals in (9) on the image of the two intervals. On the gap the minimum-energy interpolation is linear between the two traces and gives exactly the last term. This yields (9) from (3). The atom is thus a single macroscopic interface in the spectral limit, with a different secondary log from the uniform path.

No conclusion about all graphs, simultaneous observation times, or posterior models on unknown edge support is made.
