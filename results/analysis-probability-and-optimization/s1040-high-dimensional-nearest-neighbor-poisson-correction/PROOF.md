# The sharp Poisson correction for incoming nearest neighbours in high dimension

19 December 2026. Research manuscript; independent check requested. Euclidean homogeneous **one-process** model.

Insert the origin into a Poisson process of intensity one in \(\mathbb R^d\), and retain points whose nearest neighbour is the origin. Record each retained point by its radial volume \(s=\kappa_d|x|^d\) and its unit direction \(u=x/|x|\), where \(\kappa_d\) is the Euclidean unit-ball volume. Write \(\Xi_d\) for this process and \(N_d\) for its count. The comparison process \(\Pi_d\) is Poisson on this same mark space with intensity
\[
                       \mu_d(ds,du)=e^{-s}\,ds\,\sigma_{d-1}(du)
\]
of total mass one; \(\sigma_{d-1}\) is the uniform probability on the sphere. For two marks \(\mathbf x=(s,u),\mathbf y=(t,v)\), put
\[
 B_d(\mathbf x,\mathbf y)=
   {\bf1}\left\{u\cdot v\ge\tfrac12
                        \big(\min(s,t)/\max(s,t)\big)^{1/d}\right\},
 \quad a_d(s)=\int B_d(\mathbf x,\mathbf y)\,d\mu_d(\mathbf y),\quad
 b_d=\int a_d(s)\,d\mu_d(\mathbf x).
\]
Call a pair counted by \(B_d\) incompatible. Define on finite configurations the compensated pair count
\[
 H_d(\eta)=\sum_{\{\mathbf x,\mathbf y\}\subset\eta} B_d(\mathbf x,\mathbf y)
           -\sum_{(s,u)\in\eta} a_d(s)+\tfrac12 b_d .
\tag{1}
\]
The following is a first-order signed approximation in total variation norm:
\[
 {\cal L}(\Xi_d)=(1-H_d){\cal L}(\Pi_d)+o_{\rm var}(b_d).
\tag{2}
\]
Here the norm is the \(L^1\) mass of a signed measure; the usual probability total variation distance is half of this norm. The scale and the two unweighted distance constants are
\[
 \begin{split}
 b_d&\sim c_*\frac{4}{\sqrt{6\pi d}}\left(\frac{\sqrt3}{2}\right)^d,
 \qquad
 c_*=2\int_0^1\frac{x^{-1/3}}{(1+x)^2}\,dx,\\
 d_{\rm TV}({\cal L}(\Xi_d),{\cal L}(\Pi_d))
      &\sim \tfrac12(1+e^{-1})\,b_d,\qquad
 d_{\rm TV}({\cal L}(N_d),\operatorname{Po}(1))
      \sim \frac{3}{4e}\,b_d .
 \end{split}
\tag{3}
\]
More precisely, for \(\pi_j=e^{-1}/j!\) the count probabilities are
\[
             \mathbb P(N_d=j)
       =\pi_j-\tfrac12 b_d\,\pi_j(j^2-3j+1)+o_{\ell^1}(b_d).
\tag{4}
\]
The radial marginal also has a fixed limiting signed correction, specified in §3 below.

**Exact prior and scope.** [Roberts (1969)](https://doi.org/10.1093/biomet/56.2.401) posed the fixed-dimensional incoming-count evaluation. [Newman–Rinott–Tversky (1983), Theorem 5](https://doi.org/10.2307/1427321) proved its uncorrected high-dimensional Poisson limit; [Newman–Rinott (1985)](https://doi.org/10.2307/1427088) extends the qualitative limit to a wider metric class. [Yao (2014), equations (1)–(3) and Theorem 1](https://staff.stat.sinica.edu.tw/yao/file/1-s2.0-S0167715214001904-main.pdf#page=2) distinguishes this one-process model from an independent probe process in the Voronoi cell; his sharp rate is for the latter **two-process** model, at the faster overlap scale \(d^{-1/2}(4/(3\sqrt3))^d\). In the one-process model mutual incompatibility dominates the overlap term. The result here is the signed approximation of the process and the sharp count rate in the Euclidean high-dimensional model, not evaluation of the old planar probabilities or a claim for arbitrary metrics.

## 1. Factorial densities with a uniform first correction

Lebesgue measure is \(ds\,d\sigma_{d-1}\) in these marks. A single proposed point \(x\) is retained precisely when its ball \(D_x=B(x,|x|)\) contains no other Poisson point. This gives the exact first intensity \(\mu_d\) and \(E N_d=1\). For any \(k\) distinct specified points, retention is possible only when their pairwise distances exceed the larger of the two radii, equivalent to all pairs having \(B_d=0\). Mecke then gives the factorial density relative to \(\mu_d^k\):
\[
 m_k(\mathbf x_1,\ldots,\mathbf x_k)
   ={\bf1}_{\rm admissible}\exp\left(\sum_i s_i-\left|\bigcup_i D_i\right|\right).
\tag{5}
\]

First bound the overlap term. Increasing both radii to the larger one about their original rays only enlarges the tangent balls (all are tangent at zero). For two balls \(B(r u,r)\), \(B(r v,r)\) of the same radius, membership in both implies \(|z|^2<r(u+v)\cdot z\), so their intersection lies in the midpoint ball with center \(r(u+v)/2\) and radius \(|r(u+v)/2|\). Hence for \(q=u\cdot v\)
\[
                 |D_i\cap D_j|\le \max(s_i,s_j)((1+q)/2)^{d/2}.
\tag{6}
\]
On admissible configurations \(q\le1/2\), so the total pair overlap is at most \((k-1)(3/4)^{d/2}\sum_i s_i\). Put \(z_{k,d}=1-(k-1)(3/4)^{d/2}\); uniformly for \(k\le d\), it is positive for large \(d\) and \(z_{k,d}^{-k-1}=1+o(1)\). Integrating the union void, the difference between (5) and the admissibility indicator has \(L^1(\mu_d^k)\) norm at most
\[
 \int \sum_{i<j}|D_i\cap D_j|\,e^{-z_{k,d}\sum_i s_i}
                         \prod_i ds_i\,d\sigma_{d-1}(u_i).
\]
Indeed \(e^{-|\cup|}-e^{-\sum s}\le(\sum s-|\cup|)e^{-|\cup|}\). In this last upper bound we have dropped admissibility after bounding the exponential using it. For independent uniform directions the density of \(q\) is \(c_d(1-q^2)^{(d-3)/2}\), \(c_d=O(\sqrt d)\). Pairing it with (6) uses
\[
                 \sup_{-1\le q\le1}(1-q^2)(1+q)/2=16/27 .
\]
The additional power of \((1+q)/2\) beyond exponent \((d-3)/2\) is at most one. After the \(s_i\) integrations (or common scaling by \(z_{k,d}\)), the overlap error is therefore \(O(k^2\sqrt d(16/27)^{d/2})\), uniformly for \(k\le d\). The same union lower bound gives \(\int m_k\,d\mu_d^k\le z_{k,d}^{-k}\), in particular \(O(1)\) when \(k=d\).

Let \(P_d(q)\) be the spherical upper tail of the directional dot product, and \(p_d=P_d(1/2)\). The elementary cap estimates we need are
\[
 \begin{split}
 p_d&\sim \frac{4}{\sqrt{6\pi d}}\left(\frac{\sqrt3}{2}\right)^d,\\
 \frac{P_d(\frac12e^{-u/d})}{p_d}&\longrightarrow e^{u/3}
                &&(u\ge0\text{ fixed}),\\
 P_d(\tfrac12e^{-u/d})&\le C p_d e^{u/3} &&(u\ge0).
 \end{split}
\tag{7}
\]
To see these, integrate the density by parts using the derivative of \((1-q^2)^{(d-1)/2}\). On any compact subinterval of \(q\in(0,1)\) this gives \(P_d(q)=c_d(1-q^2)^{(d-1)/2}/[(d-1)q]\) times \(1+O(1/d)\), and the main expression alone is an upper bound. The Gamma ratio \(c_d\sim\sqrt{d/(2\pi)}\) gives the first line. At \(q=\frac12e^{-u/d}\), the log ratio of powers tends to \(u/3\), and it is always at most \(u/3\) because the derivative of \(\log(1-\tfrac14e^{-2u/d})\) in \(u\) is at most \(2/(3d)\). When \(q\ge1/4\) the prefactor ratio is bounded. When \(q<1/4\), \(u>d\log 2\), and the first line shows \(p_d e^{u/3}\ge1\) eventually, enough for the remaining tail bound.

By (7), \(a_d(s)\le C p_d(s^{1/3}+s^{-1/3})\). Thus \(\int a_d^2\,d\mu_d=O(p_d^2)\); disjoint pair incompatibilities have probability \(b_d^2=O(p_d^2)\), and two with one common point have probability \(\int a_d^2\,d\mu_d\). The error in replacing admissibility by \(1-\sum_{i<j}B_d(\mathbf x_i,\mathbf x_j)\) is bounded pointwise by the sum of products of two distinct pair indicators (the two-term Bonferroni bound). We conclude
\[
 \left\|m_k-1+\sum_{i<j}B_d(\mathbf x_i,\mathbf x_j)\right\|_{L^1(\mu_d^k)}
  \le C\big(k^4p_d^2+k^2\sqrt d(16/27)^{d/2}\big)
  \qquad (k\le d).
\tag{8}
\]
Finally (7) and dominated convergence over the two independent exponential radial volumes give
\[
 b_d/p_d\ \longrightarrow\
 \iint\Big(\frac{\max(s,t)}{\min(s,t)}\Big)^{1/3}e^{-s-t}\,ds\,dt=c_*.
\]
Use \(t=xs\) on \(s>t\), and symmetry, for the integral in (3). The sharper dominance in (8) is strict because \(4/(3\sqrt3)<\sqrt3/2\).

## 2. Transfer to configuration probability

For \(\ell\) points the Janossy density is taken relative to \(\mu_d^\ell/\ell!\), with the configuration regarded as unlabelled. Inclusion–exclusion expresses it as the alternating sum of the integrals of \(m_{\ell+j}/j!\) over the \(j\) extra variables. For precision, truncate at \(\ell+j=d-1\). For each \(\ell<d\), the \(L^1\) remainder is bounded by the integrated next term \(\int m_d/[(d-\ell)!\ell!]\) in the configuration norm. This is the Bonferroni bound after counting the other points for each ordered \(\ell\)-tuple, and between even and odd truncations it holds for every nonnegative tuple test; thus the error has fixed sign and the stated bound after integration. Summing over \(\ell<d\) gives \(O(2^d/d!)\). The actual probability of count at least \(d\) is at most \(\int m_d/d!\).

Substitute \(1-\sum B_d\) for the factorial densities in the truncated sum. By (8) the summed error is bounded by its two dimension-dependent factors times a universal sum of the form \(\sum_k 2^k(1+k^4)/k!\). In the substituted sum we can restore the full infinite series at cost \(O(\sum_{k\ge d}2^k(1+k^2)/k!)\), using \(\int|1-\sum B_d|\le1+\binom k2 b_d\) for every \(k\). Compute that infinite series by separating pairs of original points, pairs with one extra point, and pairs of extra points. Their alternating weights are
\(\sum (-1)^j/j!=e^{-1}\), \(\sum (-1)^j j/j!=-e^{-1}\), and \(\sum (-1)^j\binom j2/j!=e^{-1}/2\), respectively. Thus the signed Janossy density obtained is exactly \(e^{-1}(1-H_d)\). Its own count tail in absolute \(L^1\) is bounded by \(\sum_{\ell\ge d}e^{-1}(1+C\ell^2)/\ell!\) by the same pair integral. All errors are \(o(b_d)\), proving (2).

Given count \(j\) under \(\Pi_d\), its positions are iid \(\mu_d\). Thus the conditional mean of \(H_d\) is \(b_d[\binom j2-j+1/2]\), which gives (4) by pushforward. The polynomial \(j^2-3j+1\) is negative exactly at integers \(j=1,2\), where it equals \(-1\), and has mean zero under \(\operatorname{Po}(1)\). Its expected absolute value is therefore \(3/e\). Halving the \(L^1\) signed correction gives the count TV constant in (3).

## 3. Radial kernel and full configuration TV constant

Set \(\nu(ds)=e^{-s}ds\), \(K(s,t)=(\max(s,t)/\min(s,t))^{1/3}\), and \(k(s)=\int K(s,t)d\nu(t)\). Writing \(\mathsf P_\nu\) for the Poisson law on positive radial volumes with intensity \(\nu\), the radial marginal of (2) is
\[
 \left(1-b_d H_{\rm rad}\right)\mathsf P_\nu+o_{\rm var}(b_d),\qquad
 H_{\rm rad}(\eta)=\frac{\sum_{\{s,t\}\subset\eta}K(s,t)-\sum_{s\in\eta}k(s)}{c_*}
                                      +\frac12 .
\tag{9}
\]
Indeed conditional on all radial marks, averaging \(B_d\) over independent directions gives \(P_d(\frac12(\min/\max)^{1/d})\); (7) proves convergence of this kernel divided by \(b_d\) in \(L^1(\nu^2)\) to \(K/c_*\). Integrating over Poisson configurations transfers this \(L^1\) convergence to the summed pair and row-mean terms.

For the full distance, under \(\Pi_d\) write \(A=\sum a_d(s)\), \(L=\sum B_d\) for the unordered pair count, and \(\delta=b_d/2=EL\). Then \(EA=b_d\). Also
\[
 E[A\,{\bf1}_{L>0}]\le E[AL]=O(b_d^2).
\]
To see the last equality split the Campbell sum into a mark disjoint from the indicated pair, giving \(b_d^2/2\), and one of its endpoints, giving \(\int a_d^2\,d\mu_d=O(p_d^2)=O(b_d^2)\). Also \(\delta\mathbb P(L>0)\le \delta^2\). On \(L=0\), \(|H_d|=|\delta-A|\); on \(L>0\), the discrepancy of \(|H_d|\) from \(L+|\delta-A|\) is at most \(2(\delta+A)\). Hence
\[
 E|H_d|=\tfrac12 b_d+E|\delta-A|+O(b_d^2).
\]
In the fixed radial Poisson law \(A/b_d\) converges in \(L^1\) to \(Q=\sum k(s)/c_*\), by (7) and Campbell. This variable has mean 1. We have \(k(s)\ge1\), and \(c_*<2\): setting \(x=y^3\) in its integral and integrating by parts gives \(c_*=1+2\int_0^1 y/(1+y^3)\,dy<2\). Thus \(Q>1/2\) on every nonempty configuration and is zero on the empty one, of probability \(e^{-1}\). It follows that \(E|1/2-Q|=1/2+e^{-1}\). Divide \(E|H_d|\) by 2 and use (2), obtaining the configuration TV constant in (3).
