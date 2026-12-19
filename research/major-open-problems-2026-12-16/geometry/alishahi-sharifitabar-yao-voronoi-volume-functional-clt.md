# Gaussian fluctuations of the typical high-dimensional Poisson–Voronoi cell

Let \(\Pi_d\) be a homogeneous Poisson process of intensity \(\lambda>0\) in \(\mathbb R^d\), where a nucleus at 0 is added independently. For a fixed integer \(k\ge1\), let \(C_{d,\le k}\) be the region in which 0 is among the first \(k\) nearest nuclei. For \(u\in[0,\infty]\) define
\[
 V_{d,k}(u)=\lambda\,|C_{d,\le k}\cap B(0,(u/(\lambda v_d))^{1/d})|,\qquad
 M_k(u)=\int_0^u e^{-s}\sum_{j=0}^{k-1}\frac{s^j}{j!}\,ds ,
\]
where \(v_d\) is unit-ball volume and \(u=\infty\) means the whole space. Put
\[
 b_d=\left[\frac{3\sqrt6}{4\sqrt\pi}\,d^{-1/2}
                        \left(\frac4{3\sqrt3}\right)^d\right]^{1/2},
 \qquad
 L_k(u)=\int_0^u \frac{e^{-s}s^{k-1/2}}{(k-1)!}\,ds.
\]
Then \(\mathbb E V_{d,k}(u)=M_k(u)\) exactly, and, jointly for every fixed finite list of \(k\)'s in the uniform topology on the compactified interval \([0,\infty]\),
\[
 \left(\frac{V_{d,k}(\cdot)-M_k(\cdot)}{b_d}\right)_k
      \ \Longrightarrow\ \bigl(Z L_k(\cdot)\bigr)_k,\quad Z\sim N(0,1).
 \tag{1}
\]
The covariance functions converge uniformly to the products \(L_k(u)L_\ell(v)\) at this scale. Taking differences includes the exactly \(k\)th-nearest regions, and the result holds for any choice of intensities in each dimension by scaling. In particular for the volume \(V_d\) of the ordinary typical cell,
\[
 \lambda^2\operatorname{Var} V_d \sim
 \frac{3\sqrt{6\pi}}{16} d^{-1/2}\left(\frac4{3\sqrt3}\right)^d,
 \qquad
 \frac{V_d-1/\lambda}{\sqrt{\operatorname{Var}V_d}}\Longrightarrow N(0,1).
 \tag{2}
\]
For each fixed \(k\) and \(0<u\le\infty\), the Gaussian approximation standardized by its own mean and variance has exponentially small Kolmogorov error in \(d\).

[Alishahi–Sharifitabar (2008)](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/volume-degeneracy-of-the-typical-cell-and-the-chord-length-distribution-for-poissonvoronoi-tessellations-in-high-dimensions/105375C626BD96DBC1BF71A546AF97D3) prove the sharp order of the scalar variance and the deterministic radial volume profile for \(k=1\); [Yao (2010), Theorem 3 and §4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D5676CA94ED143119383F9D29C95FD9D/S0001867800004109a.pdf/on-variances-of-partial-volumes-of-the-typical-cell-of-a-poisson-voronoi-tessellation-and-large-dimensional-volume-degeneracy.pdf#page=8) treats volume degeneracy of the \(k\)th regions. [Yao (2014)](https://doi.org/10.1016/j.spl.2014.05.014) relates the sharp variance order \(d^{-1/2}(4/(3\sqrt3))^d\) to two-ensemble nearest-neighbor rates. The contribution here is the first-projection asymptotic, exact covariance profile and dimension-growing Gaussian fluctuation, not the known exponential order. This concerns one typical cell, not a bulk CLT as the observation window expands at fixed dimension, nor a Poisson–Delaunay simplex.

### 1. Radial slices and the linear Poisson projection

Scale to \(\lambda=1\), and use normalized directional measure on \(S^{d-1}\). For \(s>0\), write \(r_s=(s/v_d)^{1/d}\), \(B_s(\theta)=B(r_s\theta,r_s)\), and let \(A_{d,k}(s)\) be the directional average of \(\mathbf1\{\Pi_d(B_s(\theta))\le k-1\}\). Then \(V_{d,k}(u)=\int_0^u A_{d,k}(s)\,ds\) by the radial-volume change of variable. Put \(p_k(s)=e^{-s}s^{k-1}/(k-1)!\). If \(G_d(t)\) is the upper-tail function of the first coordinate of a uniform sphere point (zero for \(t\ge1\)), the directional proportion of the balls \(B_s(\theta)\) containing \(z\) equals
\[
 h_{d,s}(z)=G_d\!\left(\frac{|z|v_d^{1/d}}{2s^{1/d}}\right).
\]
Write \(I_d(h)=\int h(z)(\Pi_d(dz)-dz)\), and \(J_d=\int h_{d,1}^2\), so that \(\int h_{d,s}^2=sJ_d\) exactly by scaling. By the Poisson one-point formula, the centered directional average has projection \(-p_k(s)I_d(h_{d,s})\): adding a point at \(z\) changes each covered direction by \(-\mathbf1\{\Pi_d(B_s(\theta))=k-1\}\). Equivalently the covariance of the directional average with \(I_d(h_{d,s})\) is \(-p_k(s)sJ_d\), which suffices for the error variance identity below.

For two such balls let \(w\) be their intersection volume. Their counts have fixed \(\mathrm{Pois}(s)\) marginals, and joint law \((A+B,A+C)\) with independent means \(w,s-w,s-w\). For any bounded test \(a\), differentiating the expectation of \(a(A+B)a(A+C)\) in \(w\) gives the expectation of \(\Delta a(A+B)\Delta a(A+C)\). This follows by the Poisson mean derivative, since increasing the common process adds to both counts while decreasing both private processes subtracts their one-coordinate differences. Differentiating twice gives the product of \(\Delta^2 a\). For \(a(j)=\mathbf1_{\{j\le k-1\}}\), the derivative at zero is \(p_k(s)^2\); the absolute second derivative at any \(w\in[0,s]\) is at most \(C_k(1+s)^{k-1}e^{-s}\), since \(|\Delta^2a|\le1\) vanishes outside \(\{0,\ldots,k-1\}\) and either marginal is still \(\mathrm{Pois}(s)\). Thus the covariance of the direction indicators differs from \(p_k(s)^2 w\) by at most \(C_k(1+s)^{k-1}e^{-s}w^2\). Averaging \(w\) over the two independent directions gives \(sJ_d\), by Fubini with \(h_{d,s}^2\). Combining with the covariance calculation, the remainder
\[
 E_{d,k}(s)=A_{d,k}(s)-\mathbb E A_{d,k}(s)+p_k(s)I_d(h_{d,s})
\]
has variance at most \(C_k (1+s)^{k-1} e^{-s}\mathbb E_{\theta,\phi} w^2\).

If \(\theta\cdot\phi\le4/5\), the overlap comprises two equal-radius caps cut at an offset at least \(r_s/\sqrt{10}\) from their centers (use the bisector hyperplane of the centers). Each has exponentially small relative volume: the first coordinate of a uniform ball point has density proportional to \((1-t^2)^{(d-1)/2}\). Thus on this angular region \(w^2\le C s e^{-c d}w\). The complementary angular probability is at most \(C(3/5)^d\) by the spherical cap bound at \(4/5\), and there \(w\le s\). Consequently
\[
 \|E_{d,k}(s)\|_2^2\le C_k (1+s)^{k-1}e^{-s}s^2
       [e^{-c d}J_d+(3/5)^d]. \tag{3}
\]
The exact asymptotic for \(J_d\) below has exponential base strictly larger than \(3/5\); thus integrating the square root in \(s\) gives
\[
 \left\|\int_0^\infty |E_{d,k}(s)|\,ds\right\|_2
 \le C_k e^{-c' d}\sqrt{J_d}. \tag{4}
\]
There is no independent-direction approximation in this step.

### 2. A single cap saddle for the linear projection

For compact \(q\)-subintervals of \((0,1)\), spherical slice integration gives, uniformly,
\[
 G_d(q)=\frac{(1-q^2)^{(d-1)/2}}{q\sqrt{2\pi d}}\,(1+O(d^{-1})).
 \tag{5}
\]
Indeed the density constant is \(\Gamma(d/2)/[\sqrt\pi\Gamma((d-1)/2)]\); integrate \((1-t^2)^{(d-3)/2}\) by parts using \(-[(1-t^2)^{(d-1)/2}]'=(d-1)t(1-t^2)^{(d-3)/2}\). This also gives its leading factor as an upper bound up to the density Stirling factor for all \(0<q<1\). In radial variable \(q=|z|v_d^{1/d}/2\) one has \(dz=d\,2^d q^{d-1}dq\) after integrating out angles. For fixed \(p=2,3\) the exponent in \(\int h_{d,1}^p\) is
\(\Phi_p(q)=\log(2q)+\frac p2\log(1-q^2)\), uniquely maximized at \(q_p=(p+1)^{-1/2}\). Small \(q\le q_0\) cost at most \((2q_0)^d\), using \(G_d\le1\) and choosing \(q_0\) small. On \(q\ge q_0\) the integration-by-parts upper bound has exponential factor \(e^{(d-1)\Phi_p(q)}\) and only the bounded factor \(q^{-p}\) and polynomial \(d\)-factor. Thus outside any fixed neighborhood of \(q_p\) the contribution is exponentially negligible. In particular
\[
 J_d\sim \frac{3\sqrt6}{4\sqrt\pi}\,d^{-1/2}\left(\frac4{3\sqrt3}\right)^d,\qquad
 \frac{\int h_{d,1}^3\,dz}{J_d^{3/2}}\le C e^{-c d}.
 \tag{6}
\]
For the constant, \(\Phi_2''(q_2)=-9\) and the amplitude in (5) after radial integration is \(1/[2\pi q^3(1-q^2)]\). For the second estimate, the \(p=3\) exponential base \((3/4)^{3/2}\) is strictly smaller than \([4/(3\sqrt3)]^{3/2}\).

For every fixed \(s>0\), on compact \(q\)-intervals in \((0,1)\), the ratio \(G_d(qs^{-1/d})/G_d(q)\) tends uniformly to \(s^{q^2/(1-q^2)}\), by (5) and the first-order logarithmic expansion. In the probability weighting \(h_{d,1}^2\,dz/J_d\), \(q\to q_2\), so that ratio tends to \(\sqrt{s}\). In comparing squared norms, both kernels have negligible mass off any fixed neighborhood of \(q_2\), since for \(h_{d,s}\) the change of radial variable is \(qs^{-1/d}\to q\) and the total squared norm rescales exactly by \(s\). Hence
\[
 \frac{\|h_{d,s}-\sqrt{s}\,h_{d,1}\|_{L^2(dz)}}{\sqrt{J_d}}\to0,
 \qquad
 \frac{\|h_{d,s}-\sqrt{s}\,h_{d,1}\|_{L^2(dz)}}{\sqrt{J_d}}\le2\sqrt s. \tag{7}
\]
This comparison explains the rank-one limit despite the different radii and values of \(k\).

### 3. Uniform process and sharp scale

Set \(Z_d=-I_d(h_{d,1})/\sqrt{J_d}\). It has variance one and tends to \(N(0,1)\) by the compensated Poisson characteristic function: (6) makes the cubic remainder in its log characteristic function tend to zero. By (7), the \(L^2\) isometry for the compensated integral, and dominated convergence with integrable \(2p_k(s)\sqrt s\),
\[
 \left\|\int_0^\infty
 \left|\frac{-p_k(s)I_d(h_{d,s})}{\sqrt{J_d}}-p_k(s)\sqrt s\, Z_d\right|ds
 \right\|_2\to0 .
\]
Combining with (4) and integrating over \([0,u]\) proves uniform \(L^2\) approximation of the whole normalized process by \(Z_d L_k(u)\), also in a finite product over \(k\). The sample paths are continuous at \(\infty\) as well, since the total volumes have finite expectation \(k\). This proves (1), uniform convergence of covariances, and (2) using \(L_1(\infty)=\Gamma(3/2)\).

For the marginal error at fixed \(k,0<u\le\infty\), keep the exact integrated projection with kernel \(g_d=\int_0^u p_k(s)h_{d,s}\,ds\), whose squared norm is asymptotic to \(L_k(u)^2J_d>0\). Its third-integral ratio to this variance to the \(3/2\) power is exponentially small by (6) and \(\|h_{d,s}\|_3=s^{1/3}\|h_{d,1}\|_3\) with Minkowski's inequality. For a variance-one compensated integral whose third-integral bound is \(\delta\), the log characteristic function is \(-t^2/2+O(\delta |t|^3)\); Esseen smoothing up to \(c/\delta\) bounds Kolmogorov error by \(C\delta\). Indeed on that range the characteristic function difference is at most \(C\delta |t|^3e^{-t^2/4}\), and the smoothing remainder is \(O(\delta)\). By (4), the remaining error after normalization has exponentially small \(L^2\) norm, so Chebyshev and a Gaussian interval bound transfer an exponential rate, choosing an exponentially small smoothing width. The residual is orthogonal to the integrated projection by the one-point formula (or use Cauchy–Schwarz), so replacing its variance by the true variance changes it only by an exponentially small relative amount. No aim of this result is a fixed-dimensional closed-form volume distribution.
