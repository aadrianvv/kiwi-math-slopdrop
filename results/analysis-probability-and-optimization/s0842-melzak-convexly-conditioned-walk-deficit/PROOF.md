# The isoperimetric deficit of a convexly conditioned planar walk

Research draft, not externally peer reviewed. There is a distinction between the old angular-sorting probability and the fluctuation result below.

**Scope and prior.** [Melzak, *Problems connected with convexity* (1965), Problem (29), p. 570](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/div-class-title-problems-connected-with-convexity-div.pdf#page=6) asks for the probability that a walk of \(n\) unit steps in random directions is part of the boundary of a closed convex polygon. For independent uniform directions this is \(2/n!\), \(n\ge2\); it is the distinguished-closing-edge corollary of the older angular-sorting criterion, not a new closure of (29). See the geometric criterion in [Cantarella–Needham–Shonkwiler–Stewart, Proposition 15](https://arxiv.org/pdf/1702.01027#page=12) and their closed-polygon fraction in [Theorem 19](https://arxiv.org/pdf/1702.01027#page=15); their special polygon-space probability measure is not used here. Angular sorting also occurs in [Davydov–Vershik (1998)](https://www.numdam.org/item/AIHPB_1998__34_1_73_0/). [Marckert–Renault (2014), (2.7), Corollary 3.7 and §4.1](https://www.numdam.org/item/10.1051/ps/2014008.pdf) give the classical Fourier area formula; their Theorems 2.8 and 4.2 concern a walk sorted at a deterministic angular cut, without insertion of the sample-dependent closing edge. They give a Gaussian path fluctuation result in the unit-length case and a deterministic limit shape. The result here is the next-scale joint perimeter and isoperimetric-deficit law of the actual convexly conditioned walk, with a tilted Brownian exit representation. Targeted searches for that law and for the exit representation found no exact prior; this is not a priority certification. This event is stronger than having all walk vertices in convex position, which is the distinct event in [Panzo](https://arxiv.org/abs/2409.07927).

**Theorem.** Let \(X_j=L_jU_j\) be i.i.d. planar steps in complex notation, where \(U_j\) is uniform on the unit circle and independent of \(L_j>0\), and let \(m_2=\mathbb E L_1^2<\infty\). For each \(n\ge2\), condition the walk to be a boundary arc of some closed convex polygon. Let \(P_n,A_n\) be its own convex hull's perimeter and area, and \(C_n=\sum_{j=1}^n L_j\) its path length. Then under these conditional laws
\[
 \left(\frac{P_n-C_n}{\sqrt{n m_2}},\frac{P_n^2/(4\pi)-A_n}{n m_2}\right)
 \ \Rightarrow\ (R,D),\qquad
 D=\frac1{2\pi}\sum_{k\ge2}\frac{|Z_k+R|^2}{k^2-1}.
\]
Here \(R^2\) is exponential of rate one, \(Z_k\) are independent circular complex standard Gaussians, \(\mathbb E|Z_k|^2=1\), and the collection is independent of \(R\). The expected scaled deficit tends to \(3/(4\pi)\). In the unit-step case \(C_n=n\). More generally, adjoining \((C_n-n\mathbb E L_1)/\sqrt{n m_2}\) gives an independent Gaussian in the limit with variance \(\operatorname{Var}(L_1)/m_2\), allowing variance zero.

Let \(\tau\) be the first exit time of standard five-dimensional Brownian motion, started at zero, from the unit ball. The marginal law of \(D\) is that of \((\pi/4)\tau\) under the tilted probability with density \((3/\pi^2)e^{\pi^2\tau/2}\) relative to the Brownian law.

## 1. Exact law of the unordered edges after conditioning

Write \(S=\sum_j X_j\). Almost surely all \(X_j\) and \(-S\) are nonzero and no pair is parallel, including antiparallel. For \(-S\) and \(X_j\), fix the lengths and every direction except \(U_\ell\) for some \(\ell\ne j\); the exceptional directions lie in the intersection of a circle and a line. The corresponding claims for two walk edges or for a vanishing subinterval sum are obtained by the same one-direction conditioning.

On this event any ordering which is part of a convex boundary follows a single orientation: reversal along that boundary would retrace a side and force two parallel walk edges. It cannot go a full lap because that would either return to the start, or use its starting side again. Joining the two endpoints by a chord closes a convex boundary arc into a convex polygon: the chord divides the original convex polygon into two convex parts, one bounded by the arc and this chord. Conversely a convex closure by this chord makes the path a boundary arc. Thus no auxiliary choice of a completing polygon affects the event.

For completeness, any nonzero, pairwise nonparallel list of vectors summing to zero gives a convex closed polygon when cyclically sorted by angle. For each directed edge of that sorted cycle, start at its terminal vertex and measure signed height relative to its line, with left side positive. The subsequent increments in height are strictly positive first and then strictly negative, with total zero and no other zero increment. Both classes must occur. Thus all other vertices have strictly positive height, and that edge is an exposed hull side. This holds for every edge, so the cycle is the convex hull boundary. Necessity of one of the two cyclic orders follows from the monotone directed edge angles along the oriented boundary of a strictly convex polygon. Cutting the angle-sorted cycle immediately after the distinguished edge \(-S\) therefore allows exactly two of the \(n!\) orderings of \(X_1,\ldots,X_n\).

The conditional distribution of the ordering given the unordered sample is uniform, by exchangeability and distinct angles. Therefore the boundary-arc probability is \(2/n!\) for every unordered sample on the full-probability event. Conditioning consequently preserves the joint law of every symmetric sample statistic. In particular \(P_n=C_n+|S|\); the area depends only on the unordered sample as well, since reversing the order of the \(n\) steps sends each vertex \(v\) to \(S-v\) after relabeling the vertices.

## 2. The joint fluctuation law

For a polygon, let \(\mu\) be its surface-area measure, assigning the length of each side to its exterior normal direction. Write \(\mu_k=\int e^{ik\theta}\,d\mu(\theta)\), and let \(h\) be the support function. On normal intervals between sides \(h\) has the form \(v\cdot(\cos\theta,\sin\theta)\) for a vertex \(v\); its derivative jumps by the corresponding side length at a side normal. Thus \(h+h''=\mu\) distributionally. The area equals \(\frac12\int h\,d\mu\), by the divergence theorem. In the convention \(h(\theta)=\sum_k\widehat h(k)e^{ik\theta}\), each \(k\ne\pm1\) gives \(\widehat h(k)=\mu_{-k}/[2\pi(1-k^2)]\). The series is absolutely uniformly convergent since \(|\mu_k|\le\mu_0=P\); the first harmonics are irrelevant because \(\mu_{\pm1}=0\). Hence
\[
 \frac{P^2}{4\pi}-A=\frac1{2\pi}\sum_{k\ge2}\frac{|\mu_k|^2}{k^2-1}.
 \tag{1}
\]
Using tangent instead of normal angles on the counterclockwise closure multiplies each mode by a deterministic unit phase and leaves (1) invariant. Its tangent-mode numerator is
\[
 T_{k,n}+|S|\,U_*^k,\qquad T_{k,n}=\sum_{j=1}^n L_j U_j^k,\quad
 S=T_{1,n},\quad U_*=-S/|S|.
 \tag{2}
\]
All the variables on the right, and the perimeter, can now be sampled without conditioning by §1.

For any finite list of positive \(k\), the multivariate CLT gives jointly \(T_{k,n}/\sqrt{n m_2}\Rightarrow Z_k\). The uniform angle makes distinct positive Fourier modes orthogonal in both real coordinates, with each complex variance one and pseudo-variance zero. The centered length coordinate is orthogonal to them by the same averaging, which proves the additional Gaussian statement for each finite list. In the limit of (2), divide each \(k\)th coordinate by \((-Z_1/|Z_1|)^k\); conditional on \(Z_1\) the resulting higher-mode Gaussians still have their original independent circular laws. This gives the common shift \(R=|Z_1|\) and independence from the length fluctuation. The rotation is harmless at \(Z_1=0\), a null event.

To remove the Fourier cutoff, for every positive \(k\),
\[
 \mathbb E|T_{k,n}|^2=\mathbb E|S|^2=n m_2,\qquad
 \mathbb E|T_{k,n}+|S|U_*^k|^2\le4n m_2.
\]
Thus the expected tail in (1), after scaling, is uniformly \(O(K^{-1})\) for modes \(k>K\). The limiting series is nonnegative and has summable expectations, so it is finite a.s. This proves joint convergence by truncation. It proves convergence of expectations as well: for each fixed \(k\), the squared moduli of \(T_{k,n}/\sqrt{n m_2}\) converge in law and have the same mean one as their limit, hence are uniformly integrable. The bound by twice the sum of the analogous \(k\)th and first squared moduli gives uniform integrability of the squared moduli in (2); the tail bound then handles the full deficit without a fourth moment on \(L_1\). Finally, \(\mathbb E|Z_k+R|^2=2\) and \(\sum_{k\ge2}(k^2-1)^{-1}=3/4\), giving the claimed mean.

## 3. Laplace transform and a Brownian exit law

Set \(s=t/(2\pi)\) for \(t\ge0\), and
\[
 G(s)=\prod_{k\ge2}\left(1+\frac{s}{k^2-1}\right).
\]
Completing the square in the standard circular Gaussian density gives \(\mathbb E e^{-v|Z+r|^2}=(1+v)^{-1}\exp(-v r^2/(1+v))\). Applying this identity conditional on \(R\) and then integrating \(R^2\) yields, for \(u\ge0\),
\[
 \mathbb E e^{-uR^2-tD}=\big[(1+u)G(s)+sG'(s)\big]^{-1}.
 \tag{3}
\]
All products and differentiated logarithms converge locally uniformly on \(s\ge0\). In particular \(\mathbb E e^{-tD}=1/(sG(s))'\). Put \(a^2=1-s\); use either square root, and the imaginary one for \(s>1\). Euler's sine product and \(\prod_{k\ge2}(1-1/k^2)=1/2\) give
\[
 sG(s)=\frac{2\sin(\pi a)}{\pi a},\qquad
 \mathbb E e^{-tD}=\frac{\pi a^3}{\sin(\pi a)-\pi a\cos(\pi a)} .
 \tag{4}
\]
The right side is understood by continuity, with value \(3/\pi^2\) at \(a=0\).

To identify (4), for the Brownian exit let \(M(q)=\mathbb E e^{-q\tau}\). The radial equation for \(u(r)\), \(\frac12(u''+4u'/r)=q u\), regular at zero with \(u(1)=1\), gives
\[
 M(q)=\frac{x^3}{3(x\cosh x-\sinh x)},\qquad x^2=2q .
 \tag{5}
\]
Here is a direct justification of its range for negative \(q\). For \(q=-z^2/2\) the radial solution is \(u(r)=(\sin(zr)-zr\cos(zr))/[r^3(\sin z-z\cos z)]\), extended at zero. The numerator as a function of \(zr\) is positive on \((0,\pi]\) by its derivative \(zr\sin(zr)\), and stays positive slightly beyond \(\pi\). Choose a fixed \(z_*>\pi\) in that interval. The regular solution for \(z_*\) is bounded above and bounded below by a positive constant on the closed ball. The stopped Itô martingale up to \(\tau\wedge v\) implies \(\mathbb E[e^{z_*^2\tau/2};\tau\le v]\le u(0)\), giving that exponential moment as \(v\to\infty\). For every \(q\ge-\pi^2/2\) the contribution before exit at time \(v\) in the corresponding stopped identity is bounded by a constant times \(e^{-(z_*^2-\pi^2)v/2}\mathbb E e^{z_*^2\tau/2}\), so the radial solution equals the exit transform. The same identity at \(q=0\) is obtained by continuity. This proves (5) on the needed interval, not just by formal analytic continuation.

Now \(M(-\pi^2/2)=\pi^2/3\). Substitution of \(q=(\pi/4)t-\pi^2/2\) in (5) gives \(x^2=-(\pi a)^2\), so
\[
 \frac{M((\pi/4)t-\pi^2/2)}{M(-\pi^2/2)}
 =\frac{\pi a^3}{\sin(\pi a)-\pi a\cos(\pi a)} .
\]
Uniqueness of the Laplace transform proves the stated law. This identifies the marginal deficit only; in the joint law (3), the chord statistic \(R\) is not independent of the deficit.
