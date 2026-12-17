# An explicit scalar comparison and cube bounds for the vertex cutoff

For the uniformly sampled unit cube, all 24 ideal half-edge processes are identically distributed (12 edges, with three halves incident at each vertex). Let \(\lambda_{\rm half}(-\theta)\) denote the pressure of one half per unit log time as in [the full lower-rate theorem](random-polytope-wall-surface-mean-full-lower.md). The pressure of the actual cube is
\[
                  8\max\{-1,\tfrac32\lambda_{\rm half}(-\theta)\}.
\]
The common cutoff \(\theta_c\) solves \(\lambda_{\rm half}(-\theta_c)=-2/3\). The following is an explicit enclosure, not an exact solution of the coupled-angle cutoff:
\[
 \frac{2/3}{\,2-\sqrt2\log(1+\sqrt2)\,}
 \ \le\ \theta_c\ \le\
 \frac{7/3}{\,2-\sqrt2\log(1+\sqrt2)\,};
 \qquad 0.88470\ldots\le\theta_c\le3.09646\ldots.             \tag{A}
\]
Also the typical mean coefficient for \(n(V_2(K)-V_2(Q_n))/\log n\) is \(12(2-\sqrt2\log(1+\sqrt2))=9.04259\ldots\). We give the scalar comparison derivation explicitly; it uses the classical quadrant hull process, and no separate scalar priority claim is made.

## 1. Scalar quadrant area and its negative pressure

Let \(h(x)\) be the lower, nonincreasing convex boundary of the closed upper-right convex hull of a unit-intensity Poisson process on \(\mathbb R_{\ge0}^2\). Put \(A_T=\int_1^{e^T} h(x)\,dx\). Then
\[
 \mathbb E[h(u)]=\frac{2}{3u},\qquad
 \lim_{T\to\infty}T^{-1}\log\mathbb E e^{-\theta A_T}
     =-p(\theta),\quad
     p(\theta)=\frac{3-\sqrt{1+8/(1+\theta)}}2,\quad \theta>0. \tag{B}
\]

Here is the scalar mean calculation. The a.s. unique lower facet spanning \(x=u\) corresponds to a negative-slope line \(z=\ell-a x\) through \(x_1<u<x_2\), with \(\ell>a x_2\) and its open subtriangle vacant. It is a facet with two support points because the relaxed programme has finite positive optimum at \(u\) and an optimal strictly negative slope; its contact region is bounded, no three Poisson points are collinear, and a point exactly at a fixed \(u\) has probability zero. The change of variables from the two heights to \(\ell,a\) has Jacobian \(x_2-x_1\); the emptiness factor is \(\exp(-\ell^2/(2a))\). Campbell–Mecke, writing \(b=\ell/a\), gives
\[
 \begin{split}
 \mathbb E h(u)
 &=\int_{b\ge u}\int_{0}^{u}\int_{u}^{b}
       (b-u)(x_2-x_1)\!\int_0^\infty a^2 e^{-ab^2/2}\,da\,dx_2\,dx_1\,db\\
 &=8u\int_u^\infty (b-u)^2 b^{-5}\,db=\frac{2}{3u}.
 \end{split}
\]

For the pressure it is convenient to integrate the **horizontal** width of the same missing set between heights \(e^{-T}\) and 1. This has the law of \(A_T\) by swapping coordinates and applying reciprocal x- and z-dilations of product one. Sweep the lower supporting lines \(x+a z=\mathrm{constant}\) in increasing \(a\); a pivot at a vertex \((X_i,Y_i)\) of the current slope \(a_i\) exposes new rightward triangles below \(Y_i\) of incremental area \(\Delta a\,Y_i^2/2\). The new contact's height is between 0 and \(Y_i\) with density proportional to \(Y_i-Y_{i+1}\) in this incremental area. Thus
\[
 E_i=\tfrac12(a_{i+1}-a_i)Y_i^2,\quad R_i=Y_{i+1}/Y_i
\]
are independent, with \(E_i\sim{\rm Exp}(1)\) and \(R_i\) density \(2(1-r)\) on \(0<r<1\), iid at successive pivots. For clarity regarding independence: all regions exposed earlier in the part below the current height lie to the left of the current support line, since earlier slope parameters are smaller and earlier heights larger. The new triangles to its right therefore contain a fresh Poisson process. One may initialize with the unique facet crossing height 1 via the preceding two-point/Palm representation after swapping axes: conditional on the endpoints and its empty open triangle, the Poisson process outside that triangle is independent, and all subsequent swept regions are fresh. This avoids conditioning on unspecified future hull data.

Write \(B_i=a_iY_i^2/2\), \(W_i=X_iY_i\), \(C_i=B_i+W_i\). Since \(X_{i+1}-X_i=a_{i+1}(Y_i-Y_{i+1})\), the area between the two vertices integrating vertical height over the horizontal coordinate is \(E_i+B_i-B_{i+1}\). Subtract \(W_{i+1}-W_i\) to obtain the area integrating horizontal width over the height coordinate:
\[
                        E_i+C_i-C_{i+1}.
\]
Indeed \(d(xz)=z\,dx+x\,dz\) gives that difference. The recurrences \(B_{i+1}=R_i^2(B_i+E_i)\) and \(W_{i+1}=R_i W_i+2 R_i(1-R_i)(B_i+E_i)\) imply
\[
            C_{i+1}\le L_i'(C_i+E_i),\qquad L_i'=2R_i-R_i^2<1. \tag{C}
\]

Let \(Y_0=h_0<1\) be the lower endpoint of the facet crossing 1, and \(A_{\mathrm{init}}\) the finite partial area above it up to height 1. We need \(\mathbb E h_0^{-p}<\infty\) for \(p<1\). Swap axes in the facet formula above: \(h_0\) is its left coordinate \(x_1\in(0,1)\). After integrating over slope, its density is bounded by
\(\int_1^\infty 4b^{-4}\int_1^b(x_2-x_1)\,dx_2\,db=O(1)\)
uniformly \(0<x_1<1\). This proves the claimed negative moment. The Palm initialization separates all subsequent increments from the initial data.

Write \(L_i=-\log R_i\), \(\ell=T+\log h_0\), and \(N=\min\{k\ge1:\sum_{i<k}L_i>\ell\}\) when \(\ell>0\). Let \(p=p(\theta)\in(0,1)\), the solution of
\[
 \mathbb E[e^{-\theta E}R^{-p}]=\frac{2}{(1+\theta)(1-p)(2-p)}=1.
\]
Use the iid increment law \(Q\) with likelihood \(e^{-\theta E}R^{-p}\); under it \(E\sim{\rm Exp}(1+\theta)\) independently of \(R\), and \(L=-\log R\) has an exponential tail of rate \(1-p\). Change measure termwise at \(N=k\): the weight \(e^{-\theta\sum_{i<N}E_i}\) under the original law becomes \(e^{-p\sum_{i<N}L_i}\) under \(Q\).

For the upper bound on the negative moment, count only the segments fully between heights 1 and \(e^{-T}\); these are at least the increments \(0,\ldots,N-2\). By (C) their total area is at least \(\sum_{i<N-1}E_i-\widetilde C_{N-1}\), where \(\widetilde C_0=0\) and \(\widetilde C_{i+1}=L_i'(\widetilde C_i+E_i)\); the actual initial \(C_0\) telescopes with at most itself in the terminal bound. Extending the stopped change of measure to \(N\) incurs \(e^{\theta E_{N-1}}\), of conditional mean \(1+\theta\) under \(Q\) given all \(R_i\)'s and the earlier \(E\)'s. Then the negative moment conditional on the initial field is at most
\[
 (1+\theta)e^{-p\ell}\,\mathbb E_Q e^{\theta\widetilde C_{N-1}}
                 \le C_\theta (1+\ell)e^{-p\ell}.             \tag{D}
\]
For the last inequality, choose \(\theta<t<1+\theta\). The moments \(\mathbb E_Q e^{t\widetilde C_i}\) are uniformly bounded: condition in (C) on \(L_i'\le c<1\) or \(>c\); with \(c\) close enough to 1 the latter probability times \(\mathbb E_Q e^{tE}\) is \(q<1\). If the preceding moment is \(X\), this bounds the next by \(q X+C X^c\), by Jensen on the contracted term. Then Hölder sums \(\mathbb E_Q[e^{\theta\widetilde C_i};N=i+1]\) using the uniform moment and exponential decay of \(\Pr_Q(N>i)\) for \(i>C(1+\ell)\): the latter follows by Chernoff with \(\mathbb E_Q e^{-c' L}<1\). This proves (D). If \(\ell\le0\), the negative moment is at most one, bounded by \(e^{-pT}h_0^{-p}\). Averaging (D) and using the initial negative moment gives \(e^{-pT+o(T)}\) as an upper bound.

For the other direction include also the full final segment and the initial partial part. The area is at most \(\sum_{i<N}E_i+C_0+A_\mathrm{init}\), by the telescoping identity and nonnegativity. Restrict initial data to a positive-probability event with \(h_0\) bounded below and \(C_0+A_\mathrm{init}\) bounded above. Under \(Q\), with probability tending to one, \(N\le C(T+1)\) and the largest of the first \(C(T+1)\) increments \(L_i\) is \(O(\log(T+2))\), by the same count tail and the exponential \(L_i\) tail. Therefore the stopped weight is at least \(e^{-p\ell-O(\log(T+2))}\) on this event, giving the matching pressure lower bound. This proves (B). The sweep description is the classical Poisson left-lower hull process of [Cabo–Groeneboom](https://doi.org/10.1007/BF01204952) and [Groeneboom](https://arxiv.org/abs/1111.2504), with the preceding tilted stopping argument providing the scalar comparison used here.

## 2. Cube geometry and crossing enclosure

On a cube edge take the two transverse rays to be perpendicular coordinate directions. An unoriented Haar projection plane with normal \(N\) has the line of eligible edge normals uniformly distributed modulo \(\pi\) in the transverse plane, independently of \(|N_x|\), for the edge axial direction \(x\). Visible directions then have \(d_1=\cos\phi,d_2=\sin\phi\), \(0<\phi<\pi/2\), with measure \(d\phi/\pi\). The projection length factor is \(J=\sqrt{1-N_x^2}\), of mean \(\pi/4\). Cubical \(c_{3,2}=2\) by the Kubota constant. Thus the ideal half is \(\frac12\int_0^{\pi/2}\int_0^T H_\phi(e^s)\,ds\,d\phi\).

Each wall has density \(1/6\). At fixed angle, pooling the two rescaled heights \(d_i z\) gives a scalar Poisson quadrant of intensity \(\sigma(\phi)=(\sec\phi+\csc\phi)/6\), so its area block has the law of \(A_T/\sigma(\phi)\). Let
\[
  W=\frac12\int_0^{\pi/2}\sigma(\phi)^{-1}d\phi .
\]
Then the mean log-time half coefficient is \(m_{\rm half}=2W/3=2-\sqrt2\log(1+\sqrt2)\), evaluating \(2\int_0^{\pi/2} \sin\phi\cos\phi/(\sin\phi+\cos\phi)\,d\phi\). Jensen first gives \(\lambda_{\rm half}(-\theta)\ge-\theta m_{\rm half}\), giving the left side of (A). For the other side normalize the angular weights \(\sigma(\phi)^{-1}d\phi/(2W)\) to a probability measure and apply Jensen to the negative exponential **within** the angular integral. The standardized scalar blocks have the same marginal law \(A_T\); no independence in angle is assumed. Thus \(\lambda_{\rm half}(-\theta)\le -p(\theta W)\). At \(p=2/3\) the identity in (B) gives \(\theta W=7/2\). This yields the right side of (A) and the stated numerical values. \(\square\)

**More exact sweep attribution.** The iid exponential mark and independent iid relative-height ratios used in §1 are explicit in [Groeneboom, *Convex hulls of uniform samples from a convex polygon*](https://arxiv.org/abs/1109.3118), Theorem 2.1, Corollary 1, and equation (2.2); the jump kernel is traced there to Groeneboom (1988), equation (2.22). The stopped negative-tilt calculation is the auxiliary deduction in this note, not the discovery of those marks or their independence.
