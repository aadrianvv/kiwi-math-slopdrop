# The two space-time random-walk hull lengths have joint Gaussian fluctuations

**Source and scope.** [Alsmeyer–Kabluchko–Marynych–Vysotsky, *How long is the convex minorant of a one-dimensional random walk?*, EJP 25 (2020), Remark 1.4](https://arxiv.org/pdf/1909.12322#page=3) explicitly leave joint convergence of the lower and upper hull lengths open in cases (A) and (B), after establishing the two marginal limits. Here is the full finite-variance case (A), with explicit off-diagonal covariance and a nondegenerate perimeter limit. The \(\alpha\in(1,2)\) statement is not part of this theorem. [Bang–González Cázares–Mijatović (2022), §1.3](https://www.numdam.org/item/10.5802/ahl.136.pdf#page=10) study joint statistics of a *single* side of a continuous-time Lévy hull, not the pair of opposite hull lengths of a sampled walk. Searches for the exact joint question and the degenerate planar perimeter did not locate an intervening result.

Let \(\xi_i\) be iid, \({\bf E}\xi_i=0,\ 0<\sigma^2={\bf E}\xi_i^2<\infty\), \(S_j=\sum_{i\le j}\xi_i\), and \(L_n^-,L_n^+\) the lengths of the lower and upper boundaries of the convex hull of \((j,S_j)_{j=0}^n\). Put \(\sigma_j^2=\operatorname{Var}(\xi_1{\bf1}_{|\xi_1|\le\sqrt j})\), \(b_n=\sum_{j=1}^n\sigma_j^2/(2j)\). Then
\[
  \frac{(L_n^- -n-b_n,\ L_n^+ -n-b_n)}{\sqrt{\log n}}
       \ \Longrightarrow\ N_2\left(0,\sigma^4
              \begin{pmatrix} 3/4&\chi\\ \chi&3/4\end{pmatrix}\right),
\quad
 \chi=-\frac{\log 2}{2}
       +\frac12\sum_{k\ge2}\frac1{k^2}
                   \left(\log\frac{k^2}{k^2-1}-\frac1{(k-1)^2}\right).     \tag{1}
\]
In particular \(\chi\simeq-0.44517528\); the Gaussian limit of the perimeter centered at \(2n+2b_n\) and divided by \(\sqrt{\log n}\) has variance \(\sigma^4(3/2+2\chi)\simeq0.60964944\,\sigma^4\). Convergence of the actual normalized variances is not claimed. The matrix is positive definite: the summands in parentheses are negative, and \(|\chi|\le(\log2)/2+(1/2)\sum_{k\ge2}[k(k-1)]^{-2}\le(\log2)/2+1/4<3/4\). Under the additional original assumption \({\bf E}\xi^2\log_+|\xi|<\infty\), \(b_n\) can instead be replaced by \((\sigma^2/2)\log n\). No nonlattice assumption or higher moment is imposed.

## 1. Conjugate maxima and independent ends

For a path \(s=(s_0,\dots,s_m)\) with \(s_0=0\), define
\[
 M_m^\pm(c;s)=\max_{0\le j\le m}(\pm s_j-cj),\quad
 A_m^\pm(s)=\int_0^\infty \frac{M_m^\pm(c;s)}{(1+c^2)^{3/2}}\,dc .
\]
On the lower boundary the absolute negative-slope excess of arclength over horizontal length equals \(A_m^-(s)\). Indeed the horizontal length on which the convex-minorant slope is \(<-c\) equals a minimizer of \(s_j+cj\) for almost every \(c>0\). Layer-cake applied to \(\sqrt{1+u^2}-1\) gives the integral of \(c/\sqrt{1+c^2}\) times this minimizer. It is the negative derivative of \(M_m^-(c)\), so integration by parts gives the formula (vanishing boundary terms). Reflection gives the corresponding positive-slope excess \(A_m^+(s)\) on the upper boundary. Write \(s^\leftarrow_j=S_n-S_{n-j}\) for the walk from the reversed increment order. Reflection in horizontal time yields
\[
      L_n^--n=A_n^-(S)+A_n^+(s^\leftarrow),\qquad
      L_n^+-n=A_n^+(S)+A_n^-(s^\leftarrow).                                \tag{2}
\]
Slope ties affect only finitely many integration parameters and require no genericity.

Replace each end's full horizon by \(m=\lfloor n/2\rfloor\). The error is \(O_{\mathbb P}(1)\) since it is nonnegative and Spitzer's finite maximum expectation formula gives
\[
 \begin{split}
 {\bf E}[A_n^\pm(S)-A_m^\pm(S)]
   &=\sum_{j=m+1}^n\frac1j\int_0^\infty
          \frac{{\bf E}(\pm S_j-cj)_+}{(1+c^2)^{3/2}}\,dc\\
   &\le \sum_{j=m+1}^n\frac{{\bf E}S_j^2}{2j^2}=O(1).
 \end{split}                                                             \tag{3}
\]
The two remaining end-vectors are independent: they use disjoint increments. The sign swap in the second end of (2) is exact.

## 2. Logarithmic slope blocks at one end

It suffices at each end to replace \(\xi_i\) by \(\bar\xi_i=\xi_i{\bf1}_{|\xi_i|\le\sqrt i}\), with partial sums \(\bar S_j\). Finite variance gives \(\sum_i{\bf P}(|\xi_i|>\sqrt i)<\infty\); the sum of absolute removed increments is a.s. finite. It bounds all the changes of \(A_m^\pm\) at once, by Lipschitzness in the sup norm and the integrable weight. In the following intermediate construction the \(\bar\xi_i\) are not recentered in the path. Write \(M^\pm(c)=\sup_{j\ge0}(\pm\bar S_j-cj)\) and
\[
      X_k^\pm=\int_{e^{-k-1}}^{e^{-k}}M^\pm(c)\,dc,\qquad k\ge0 .
\]

Here are bounds uniform in \(k\), for each fixed moment order \(p\ge2\). The centered \(\bar \xi_i\) up to \(N\) have bound \(C\sqrt N\) and variance sum at most \(\sigma^2 N\); their removed mean drift in total variation is at most \(2\sigma^2\sqrt N\), since \(|{\bf E}\bar\xi_i|\le\sigma^2/\sqrt i\). Thus the maximal Bernstein inequality for independent bounded centered increments gives
\[
              {\bf P}(\max_{j\le N}|\bar S_j|>u\sqrt N)\le C e^{-c u}
                  \quad(u\ge0).
\]
For \(v\in[e^{-k-1},e^{-k}]\), \(R\ge1\), apply this to dyadic blocks beginning at \(R e^{2k}\): at \(j\in[H,2H]\) the drift \(vj\) divided by \(\sqrt{2H}\) is at least \(c\sqrt{H/e^{2k}}\). Integrating the resulting excess tail and summing the dyadic blocks gives
\[
 \left\|e^{-k}\sup_{j\ge\lceil R e^{2k}\rceil}(|\bar S_j|-vj)_+\right\|_p
             \le C_p\exp(-c_p\sqrt R).                                   \tag{4}
\]
All estimates remain true with floors or ceilings at endpoints at the cost of constants. In particular \(\|X_k^\pm\|_p\le C_p\), using the initial segment to \(e^{2k}\) and (4).

Set \(J_m=\lfloor(\log m)/2\rfloor\). Then
\[
                      A_m^\pm(S)=\sum_{0\le k<J_m}X_k^\pm+O_{\mathbb P}(1).
                                                                            \tag{5}
\]
Indeed slopes \(v\ge1\) contribute at most \(M^\pm(1)\) times the integral of the weight, and slopes below \(e^{-J_m}\) in the finite horizon contribute at most \(e^{-J_m}\max_{j\le m}|\bar S_j|\). The weight differs from one on band \(k\) by \(O(e^{-2k})\), yielding bounded total mean error there. Finally replacing \(M_m^\pm\) by \(M^\pm\) in these bands costs a bounded total mean by (4) and \(\sqrt m/e^k\ge e^{J_m-k}\). Together with the a.s. finite path replacement these prove (5).

## 3. Bivariate block CLT and the original centering

Write \(X_k=(X_k^-,X_k^+)\). For an integer \(K\ge1\), restrict the maximizing time to \([\ell,u]\), \(\ell=\lfloor e^{2k-K}\rfloor,\ u=\lfloor e^{2k+K}\rfloor\); replace \(\bar S_j\) by \(\bar S_j-\bar S_\ell\) there, keep the same drift \(vj\), and take the maximum also with zero. Call the resulting two-variable band integral \(X_k(K)\). The early-prefix error is bounded by \(2e^{-k}\max_{j\le\ell}|\bar S_j|\), and the late error by (4), so \(\|X_k-X_k(K)\|_p\le C_p e^{-c_p K}\). At a fixed \(K\) the variables have dependence range at most \(K+2\) by their increment windows. More importantly the differences \(X_k(K+1)-X_k(K)\) have that same type of range and exponentially small \(L^2\) norm. Center and telescope in \(K\) to obtain the uniform normalized error
\[
 \frac1{\sqrt N}\left\|\sum_{k<N}
  \big[(X_k-X_k(K))-{\bf E}(X_k-X_k(K))\big]\right\|_2
           \le C\sum_{q\ge K}\sqrt{q+3}\,e^{-c q}.                         \tag{6}
\]
For each difference use the \(O(q)\) potentially nonzero covariances per index, then the triangle inequality over \(q\).

For fixed \(K\), translated finite tuples of the \(X_k(K)\)'s converge as \(k\to\infty\) to the same windowed functionals of a common \(\sigma B\) on the nonnegative half-line, in the Brownian logarithmic scale. This follows by Donsker and continuity of the maximum on compact time windows: rescale chronological time and space by \(e^{2k}\) and \(e^k\), respectively; the temporal truncation has a.s. finite total path effect and disappears. The limiting Brownian log-band process, defined also for negative band indices, is stationary under Brownian scaling. Fourth-moment bounds give convergence of the relevant means and lag covariances. Thus for each fixed \(K\) the variance of the centered sum divided by \(N\) tends to the sum of its Brownian windowed lag covariances. The finite-range CLT follows, for each scalar linear combination, by independent blocks of length \(\lfloor N^{1/4}\rfloor\) separated by \(K+2\) discarded indices. The small blocks have variance \(o(N)\); the large-block fourth-moment Lyapunov sum divided by \(N^2\) is \(O(N^{-1/4})\) even using the triangle inequality inside each block. A zero limiting variance is covered by Chebyshev.

The same prefix/window approximation in Brownian \(L^2\) applies (by the Brownian maximal Gaussian bound instead of Bernstein). Its full stationary-band lag covariances are absolutely summable by using \(K=\lfloor |j|/2\rfloor\) to decouple bands at distance \(|j|\) for large \(|j|\). The finite-window covariance sums tend to the full \(\Sigma_\sigma=\sum_{j\in\mathbb Z}\operatorname{Cov}(\mathsf X_0,\mathsf X_j)\), with \(\mathsf X\) the full Brownian bands; the error at the \(O(K)\) overlapping indices is \(O(K e^{-cK})\), and the omitted tail tends to zero. Now (6) proves the centered joint CLT for the whole sum with covariance \(\Sigma_\sigma\).

Brownian symmetry makes \(\Sigma_\sigma\) invariant under interchanging coordinates. Both independent ends in (2) contribute half this covariance, since \(J_m/\log n\to1/2\). Both coordinates have the same deterministic intermediate centering \(d_n=\sum_{k<J_m}{\bf E}(X_k^-+X_k^+)\), with horizontal baseline \(n\). Equations (2)–(6) prove the displayed bivariate CLT at \(d_n\). The published marginal Theorem 1.1 at \(b_n\) implies \(d_n-b_n=o(\sqrt{\log n})\) and \((\Sigma_\sigma)_{11}=(\Sigma_\sigma)_{22}=3\sigma^4/4\): deterministic normalized shifts are tight, and any subsequential shift must transform one centered normal law to the same centered marginal, forcing zero shift and equality of variances. This step does not use any uniform integrability of the original walk's length.

## 4. The off-diagonal constant

Brownian scaling in chronological time gives \(\Sigma_\sigma=\sigma^4\Sigma_1\). With standard \(B\), put \(M_\pm(v)=\sup_{s\ge0}(\pm B_s-vs)\) and \(Z_\pm(r)=e^{-r}M_\pm(e^{-r})\); this is a stationary pair in \(r\), and the bands are its integrals over unit intervals. The same window estimate, uniform also in a fractional shift, gives absolute integrability of its lag covariance. Hence the off-diagonal covariance is
\[
       \int_{\mathbb R}\operatorname{Cov}(Z_+(0),Z_-(r))\,dr
           =\int_0^\infty\operatorname{Cov}(M_+(1),M_-(v))\,dv.            \tag{7}
\]

Use [Doob's two-line wedge formula, as printed in Ycart–Drouilhet, eq. (3)](https://arxiv.org/pdf/1612.05764#page=3), with lower boundary \(-y-vs\), upper boundary \(x+s\). The covariance at \(v\) is the double integral over \(x,y>0\) of the joint wedge probability minus the product of the two marginal cdfs. The first pair of Doob exponentials removes the two marginal exponential tails. After the \(x,y\) integrals, the two positive \(k=1\) wedge terms minus the product exponential give
\((1/4)(1/(v+2)-1/(v+1/2))\), of integral \(-(\log2)/2\). For \(k\ge2\) the two negative wedge terms, integrated in \(x,y\), are
\[
 -\frac{1}{4k(k-1)[k+(k-1)v]^2}
 -\frac{1}{4k(k-1)[k-1+kv]^2}.
\]
Each gives \(-1/[4k^2(k-1)^2]\) on integration in \(v>0\). The two positive terms after \(x,y\) integration have denominators \(4k^2[k-1+kv][k+(k+1)v]\) and \(4k^2[k+1+kv][k+(k-1)v]\). Each integrates to \(\log(k^2/(k^2-1))/(4k^2)\), by partial fractions. The absolute triple integrals for \(k\ge2\) are summable; the \(k=1\) grouping above is made after integration in \(x,y\) at each fixed \(v\), before integration in \(v\). This proves the series in (1), and completes the joint finite-variance theorem.
