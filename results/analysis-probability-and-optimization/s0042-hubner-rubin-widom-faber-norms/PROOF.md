# The \(1/n\) Widom-factor scale at polygonal corners

For the closure \(K\) of a bounded Jordan domain, put
\[
 c=\operatorname{cap}K,\qquad
 W_n(K)=c^{-n}\min_{\substack{P\ \mathrm{monic}\\\deg P=n}}\|P\|_K .
\]

**Theorem.** For every fixed nondegenerate convex polygon \(K\), there are constants \(0<a_K\le b_K<\infty\) such that, for all sufficiently large \(n\),
\[
                         \frac{a_K}{n}\le W_n(K)-1\le\frac{b_K}{n}. \tag{1}
\]
The same conclusion holds when the boundary consists of finitely many regular real-analytic arcs (each extending regularly through both endpoints), and all their joins are genuine corners of exterior angle \(\pi\kappa_j\) with \(1<\kappa_j<2\), with at least one join. Global convexity is not necessary in this extension. Separately, a single analytic corner with \(0<\kappa<2,\ \kappa\ne1\) implies the lower bound in (1), without any regularity hypothesis on the other parts of the Jordan boundary.

**Question and priority.** [Hübner–Rubin, §4.1.1, p.19](https://arxiv.org/pdf/2405.05067v3#page=19) report numerical evidence that \(W_n-1\) is proportional to \(1/n\) for regular polygons, separately from their conjecture about the limit and from eventual monotonicity. [Miña-Díaz–Rubin–Wennman, Theorem 1 and §2](https://arxiv.org/pdf/2509.22588#page=2) already prove \(W_n\to1\) for all finite piecewise Dini-smooth Jordan curves, including both cusp types, via weighted Faber polynomials. Their theorem is the prior answer to the limit question, not a rate theorem. Our upper bound quantifies the weighted Faber method by a degree-dependent outer taper; the lower bound is independent of that method. [Shcherbakova, Ural Math. J. 12 (2026), 138–151](https://umjuran.ru/index.php/umj/article/download/1163/pdf) gives exact degrees \(n\le m\) and symmetry reductions for a regular \(m\)-gon, not a fixed-\(m\) high-degree rate. Targeted searches did not locate (1). We do not prove existence of \(\lim n(W_n-1)\) or eventual monotonicity, nor an upper rate when there are reentrant corners, flat joins, or cusps.

## 1. A local lower bound from a single analytic corner

Let \(\Phi:\widehat{\mathbb C}\setminus K\to\{|w|>1\}\) be the external conformal map, normalized by \(\Phi(z)=z/c+O(1)\) at infinity, and write \(\Psi=\Phi^{-1}\). The maps have continuous boundary values by the Jordan hypothesis. At a transverse analytic corner \(v\) with exterior angle \(\pi\kappa\) and \(\omega=\Phi(v)\), the leading analytic-corner expansion is
\[
 \Phi(v+\zeta)=\omega\big(1+A\zeta^{1/\kappa}
                  +o(|\zeta|^{1/\kappa})\big),\qquad A\ne0 . \tag{2}
\]
The estimate is uniform up to the two exterior boundary arcs, and a branch is chosen on the exterior angle; on any fixed ray strictly inside the limiting exterior angle, \(\Re(A\zeta^{1/\kappa})>0\). These are the leading terms in [Lehman, Theorems 1–2 and final derivative observation](https://msp.org/pjm/1957/7-3/pjm-v7-n3-p12-p.pdf#page=3), after straightening the target circle by a Möbius chart. In a straight-sided corner they follow directly by the power straightening and Schwarz reflection. In either case the leading analytic coefficient sends the limiting open angle into the exterior half-plane of the tangent circle, since it is conformal on the straightened open half-plane. In particular \(\log|\Phi(v+\zeta)|\le C|\zeta|^{1/\kappa}\) for all sufficiently close exterior points.

Write \(\epsilon_n=W_n-1\), let \(T_n\) be an extremal monic polynomial, and set
\[
 H_n(w)=\frac{T_n(\Psi(w))}{c^n w^n}.
\]
It is analytic on \(|w|>1\) including infinity, with \(H_n(\infty)=1\) and \(|H_n|\le 1+\epsilon_n\) by the maximum principle. This also proves \(\epsilon_n\ge0\). Apply the Carathéodory estimate to \(1+\epsilon_n-H_n(1/\zeta)\) on the disk, with nonnegative real part and value \(\epsilon_n\) at zero. It gives
\[
 |H_n(w)-1|\le \frac{2\epsilon_n}{1-|w|^{-1}}. \tag{3}
\]
If \(\epsilon_n=0\) the same follows by the maximum principle.

Suppose along a subsequence \(n\epsilon_n\to0\). Define the entire polynomials
\[
 U_n(z)=\omega^{-n}c^{-n}T_n(v+n^{-\kappa}z).
\]
On each fixed compact disk these are uniformly bounded: in \(K\) use the defining norm bound, and outside use \(|T_n|/c^n\le (1+\epsilon_n)|\Phi|^n\) and the uniform local bound following (2). Take a locally uniform entire limit along a further subsequence. For each fixed \(z\) in the open limiting exterior angle, \(v+n^{-\kappa}z\) is exterior for large \(n\), (2) gives \(n(\Phi(v+n^{-\kappa}z)/\omega-1)\to A z^{1/\kappa}\) with positive real part, and (3) makes \(H_n\) tend to \(1\) at this point. Therefore the limit is \(e^{A z^{1/\kappa}}\) on the exterior angle. When \(1/\kappa\) is not an integer this is impossible for a holomorphic germ at zero: on any interior ray the first nonconstant term would have noninteger order. When \(1/\kappa=k\) is an integer at least two, the entire limit would be \(e^{Az^k}\) everywhere. It has modulus greater than \(1\) on an open part of the complementary angle: the \(k\) positive angular lobes of \(\Re(Az^k)\) include one besides the lobe of the exterior angle of width \(\pi/k\). But every fixed ray strictly in the complementary angle is eventually inside \(K\) at the rescaled points and hence the limit has modulus at most \(1\) there. This is again impossible. Thus \(\liminf_n n\epsilon_n>0\).

## 2. A boundary Faber remainder estimate

Assume now the upper-bound hypotheses. Put \(\gamma(t)=\Psi(e^{it})\), traversed counterclockwise, and write \(t_i\) for the phase of its \(i\)th vertex \(v_i\), \(1\le i\le J\). All angles satisfy \(1<\kappa_i<2\). By [Lehman's direct expansion and derivative observation](https://msp.org/pjm/1957/7-3/pjm-v7-n3-p12-p.pdf#page=13), on either side of \(t_i\), at phase distance \(u>0\) sufficiently small,
\[
 |\gamma(t)-v_i|\asymp u^{\kappa_i},\qquad
 |\gamma^{(l)}(t)|\le C u^{\kappa_i-l}\quad(l=1,2,3). \tag{4}
\]
These estimates also follow directly by reflection for straight sides. Away from the vertices the map extends regularly across the circle.

Let \(F_m\) be the polynomial part of \(\Phi^m\) at infinity, so it has leading coefficient \(c^{-m}\). For \(z=\gamma(t_z)\) not a vertex one has
\[
 F_m(z)=e^{imt_z}+\frac1\pi\int_{\mathbb T}e^{imt} k_z(t)\,dt,\qquad
 k_z(t)=\Im\frac{\gamma'(t)}{\gamma(t)-z}, \quad m\ge1. \tag{5}
\]
Here the apparent diagonal singularity in the imaginary part on the same smooth arc is removable. For completeness, for \(z\) in the domain, the Cauchy formula for the polynomial part on \(\Psi(r\mathbb T)\) gives \(r^m/\pi\) times the angular integral with \(\gamma\) replaced by \(\Psi(re^{it})\). Indeed \(\partial_t\log(\Psi(re^{it})-z)\) has only nonpositive Fourier modes, so its conjugate does not contribute to any of these integrals. Let \(r\downarrow1\); (4) and the sector form of the same expansions give bounded first derivatives up to the boundary, permitting passage to the integral. Near a regular boundary point write the arc as \(f(\rho)\), where \(f\) is regular holomorphic and real \(\rho\) increases with \(t\). If \(z=f(\rho_z+i\varepsilon)\), then in a small chart
\[
 \frac{f'(\rho)}{f(\rho)-f(\rho_z+i\varepsilon)}
       =\frac{1}{\rho-\rho_z-i\varepsilon}+R(\rho,\rho_z+i\varepsilon)
\]
with \(R\) holomorphic in the two variables. The first imaginary part tends to the point mass of size \(\pi\) in arclength parameter; away from the chart use dominated convergence. This gives (5) with the stated normalization, even in a nonconvex domain.

Let \(s_i=d_{\mathbb T}(t_z,t_i)\), with angular distance in \([0,\pi]\). The following two estimates hold with constants depending on the fixed domain:
\[
 \begin{split}
 \int_{\mathbb T}|k_z(t)|\,dt &\le C,\\
 |F_m(z)-e^{imt_z}| &\le C\sum_{i=1}^J(1+m s_i)^{-\kappa_i}. \tag{6}
 \end{split}
\]
Also when \(s_i\le h/2\) and \(0<h\) is small enough,
\[
 \left|\int_{d_{\mathbb T}(t,t_i)>h}e^{imt}k_z(t)\,dt\right|
                  \le \frac C{m h}. \tag{7}
\]
We give the local estimates establishing all three. Use a fixed smooth partition of phase into small vertex charts and interiors of analytic arcs. Away from every vertex, \(k_z\) and its first two derivatives are bounded uniformly in \(z\): off the diagonal there is a uniform distance bound, while on a common arc use the holomorphic remainder \(R\) in (5), since the imaginary part of \(1/(\rho-\rho_z)\) vanishes. The same argument on a common half of the \(i\)th vertex chart gives \(|k_z^{(l)}(t)|\le C u^{\kappa_i-1-l}\) for \(l\le2\), including when \(z\) approaches the vertex. To see the derivative powers, real arclength \(\rho=\rho(t)\) on that analytic branch has \(\rho^{(r)}=O(u^{\kappa_i-r})\) for \(r\le3\), by composing (4) with the analytic inverse of the arc, and \(k_z=\rho'\Im R(\rho,\rho_z)\).

If \(z\) is on the other half of the vertex chart, the two distinct outgoing tangents give
\[
 |\gamma(t)-z|\ge c_0(u^{\kappa_i}+s_i^{\kappa_i}) .
\]
Differentiating \(\gamma'/(\gamma-z)\) up to twice using (4) thus bounds \(|k_z^{(l)}(t)|\) by \(C u^{\kappa_i-1-l}/(u^{\kappa_i}+s_i^{\kappa_i})\) for \(l\le2\). In fact each derivative on the reciprocal costs at most a factor \(C/u\), because the denominator also bounds \(u^{\kappa_i}\). If \(z\) is outside an enlarged vertex chart the denominator is bounded from below. In all cases we obtain on a vertex half-chart
\[
                    |k_z^{(l)}(t)|\le C s_i^{-\kappa_i} u^{\kappa_i-1-l},
                              \qquad 0\le l\le2. \tag{8}
\]
For total variation, only the opposite half-chart needs an additional argument. For \(u<s_i\), bound its integral by that of \(C u^{\kappa_i-1}/s_i^{\kappa_i}\). For \(u\ge s_i\), subtract \(\gamma'/(\gamma-v_i)\): the imaginary part of the latter is \(O(u^{\kappa_i-1})\) by the common-arc argument, while the difference is bounded by \(C s_i^{\kappa_i}u^{-\kappa_i-1}\). Both integrals are uniformly bounded. This proves the first line of (6).

To get the second line of (6), insert a smooth cutoff at \(u\asymp1/m\) in each vertex half-chart. The part \(u\le2/m\) costs \(C (ms_i)^{-\kappa_i}\) by (8). Integrate by parts twice on the other part. Since \(\kappa_i<2\), the integral of the second derivative of the cut-off density is \(O(s_i^{-\kappa_i}m^{2-\kappa_i})\); this includes the two derivatives of the cutoff on \([1/m,2/m]\). The smooth phase charts cost \(O(m^{-2})\). With the uniform \(L^1\) bound for each integral on the fixed partition, each vertex contribution is at most \(C\min(1,(ms_i)^{-\kappa_i})\), which is at most \(C'(1+ms_i)^{-\kappa_i}\). Absorb the smooth part into that sum. Finally, for (7) the other charts have total first derivative bounded uniformly because \(z\) stays near \(v_i\); at other vertices \(\kappa_j>1\) makes that derivative integrable by (8) with \(s_j\) separated from zero. In the two halves of the \(i\)th chart with \(u\ge h\), we have the bounds \(C/u\) on \(|k_z|\) and \(C/u^2\) on \(|k_z'|\), by the common- or opposite-arc estimates above. One integration by parts on the retained arcs, including the endpoint terms at \(u=h\), proves (7).

## 3. Outer tapers with loss \(O(1/N)\)

For \(1<\kappa<2\) and integer \(N\ge4\), let \(D_k(t)=\sum_{r=0}^{k-1}e^{irt}\) and put
\[
 A_{N,\kappa}(t)=
 \frac{\sum_{k=1}^N k^{\kappa-1}|D_k(t)/k|^2}{\sum_{k=1}^N k^{\kappa-1}} .
\]
This trigonometric polynomial lies in \([0,1]\), equals \(1\) at \(0\), and is strictly less than \(1\) at every other phase (use \(k=2\)). Uniformly in phase \(t\), writing \(u=d_{\mathbb T}(t,0)\), it satisfies
\[
 A_{N,\kappa}(t)\asymp (1+Nu)^{-\kappa},\qquad
 1-A_{N,\kappa}(t)\ge c_\kappa\min((Nu)^2,1). \tag{9}
\]
The upper bound follows from \(|D_k/k|\le\min(1,C/(ku))\) and splitting the weighted sum at \(k\asymp1/u\). For the lower bound use \(k\le c/u\), since their terms have aligned real parts bounded below after rotation. When \(u\) is bounded away from zero the \(k=1\) term suffices. For the second estimate, when \(Nu\) is bounded and small, use the terms \(k\asymp N\) and the identity \(1-|D_k/k|^2=k^{-2}\sum_{p,q=0}^{k-1}(1-\cos((p-q)t))\), which bounds that difference below by \(c k^2u^2\) if \(ku\) is small and \(k\ge2\). For \(Nu\) between any fixed small positive constant and any fixed large \(B\), use \(k\asymp cN/B\) instead. When \(Nu>B\), the first upper bound gives \(A_{N,\kappa}\le1/2\) for \(B\) large. These estimates hold for all sufficiently large \(N\), which is enough here.

It follows that \(\int_{\mathbb T}-\log(1-A_{N,\kappa})\,dt=O_\kappa(N^{-1})\): within \(u\le B/N\) integrate the second bound of (9) after rescaling, and outside use \(2A_{N,\kappa}\) and \(\kappa>1\). Fejér–Riesz factorization gives a polynomial \(q_i\) of degree at most \(N-1\), with no zeros in the open disk and \(q_i(0)>0\), such that
\[
 |q_i(e^{-it})|^2=1-A_{N,\kappa_i}(t-t_i).
\]
Its boundary zeros do not obstruct Jensen's identity (each factor \(1-w/\alpha\) with \(|\alpha|\ge1\) has zero average logarithm). The log-integral bound implies \(q_i(0)^{-1}=1+O(N^{-1})\). In particular \(q_i(e^{-it_i})=0\).

Set \(p(w)=\prod_i q_i(w)/q_i(0)=\sum_k p_k w^k\). Then \(p_0=1,\ \deg p\le JN\), and
\[
 \begin{split}
 |p(e^{-it})| &\le 1+C/N-c_1\sum_i(1+N d_{\mathbb T}(t,t_i))^{-\kappa_i},\\
 \sum_k|p_k| &\le C_1 . \tag{10}
 \end{split}
\]
For the first line, \(\prod_i\sqrt{1-A_i}\le1-\max_i A_i/2\le1-\sum_i A_i/(2J)\); use (9) and the normalizations. For the second, Parseval and the sup bound imply \(\sum_{k\ge1}|p_k|^2=\|p\|_2^2-1\le C/N\), with normalized circle measure; use degree \(JN\) and Cauchy–Schwarz. Also \(|p(e^{-it})|\le C_1 JN\,d_{\mathbb T}(t,t_i)\) near any \(t_i\), since \(p(e^{-it_i})=0\) and the angular derivative is bounded by \(JN\sum_k|p_k|\).

## 4. The trial polynomials, including the corner-scale regions

Choose a small fixed \(\delta>0\), take \(N=\lfloor\delta n\rfloor\) and require \(J\delta<1/4\). Then
\[
 P_n(z)=\sum_{k=0}^{\deg p}p_k F_{n-k}(z)
\]
has leading coefficient \(c^{-n}\) and all the active Faber indices are at least \(3n/4\). If \(z=\gamma(t_z)\) and every \(s_i=d_{\mathbb T}(t_z,t_i)\ge L/n\), (6) and (10) give
\[
 \begin{split}
 |P_n(z)|
 &\le |p(e^{-it_z})|+C_2\sum_i(1+ns_i)^{-\kappa_i}\\
 &\le 1+C/N .
 \end{split}
\]
For the last inequality use \((1+Ns_i)/(1+ns_i)\le\delta+(1+L)^{-1}\). Choose first \(L\) large, then \(\delta\) small, so that \(C_2(\delta+(1+L)^{-1})^{\min_i\kappa_i}\le c_1\); all constants in (6) and (10) are independent of \(N,\delta\).

For a nonvertex \(z\) with \(s_i<L/n\), fix \(\eta>0\) small and let \(h=\eta/N\). Shrink \(\delta\), if needed, so that \(s_i\le h/2\). In the weighted formula (5) the boundary term and the integral over \(d_{\mathbb T}(t,t_i)\le h\) are together bounded in modulus by \(C\eta\), using the zero and derivative bound from (10) and the uniform angular variation in (6). In the complementary integral expand \(p(e^{-it})\) and apply (7) to \(m=n-k\); the bound is \(C/(nh)\le C\delta/\eta\) by the coefficient bound. Fix \(\eta\) small, then \(\delta\) smaller, so that \(C\eta+C\delta/\eta<1\). This proves the desired upper bound in the corner-scale regions as well. At a vertex use continuity of \(P_n\) on the closed domain. The maximum principle now gives \(\|P_n\|_K\le1+C/N\), so the monic trial \(c^nP_n\) proves \(W_n(K)\le1+O_K(1/n)\), as required.
