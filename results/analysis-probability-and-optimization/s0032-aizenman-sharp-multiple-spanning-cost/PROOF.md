# The sharp Aizenman multiple-spanning rate for triangular percolation

*Research draft. Independently checked; no external peer review.*

Consider critical \(1/2\) site percolation on the triangular lattice of mesh \(\eta\), restricted with free boundary to \([0,a]\times[0,1]\). A spanning cluster is a distinct connected blue component in the rectangle meeting the two vertical boundary-cell arcs; connections outside the rectangle are not allowed. Write \(K_\eta(a,k)\) for the probability of at least \(k\) such clusters. For every fixed \(a>0\) and integer \(k\ge1\), the limit \(K(a,k)=\lim_{\eta\downarrow0}K_\eta(a,k)\) exists, and
\[
 \boxed{\quad\lim_{k\to\infty}\frac{-\log K(a,k)}{k^2}=\frac{2\pi a}{3}.\quad} \tag{1}
\]
The two limits are in this order; no general square-lattice bond universality or simultaneous \(\eta,k\) assertion is made.

[Aizenman, arXiv:cond-mat/9609240v4, §3 and (3.13)](https://arxiv.org/pdf/cond-mat/9609240#page=16) proved two-sided quadratic-order bounds and asked for the exact common asymptotic coefficient, explicitly taking the continuum limit first. This gives the sharp constant for the conformally established triangular site model, by combining two results that control *different* strip directions. [Cardy 1997/98](https://arxiv.org/pdf/cond-mat/9705137#page=2) considered the **longitudinal** rate at a fixed cluster count, giving the leading large-count prediction \(2\pi/3\). That fixed-count rate is already an immediate arm-exponent consequence of Smirnov–Werner; it alone cannot give the high-count upper bound at fixed aspect. The new input here is an exact **transverse** strip large-deviation rate from boundary passage renewal. [Shchur–Rostunov 2002](https://arxiv.org/abs/cond-mat/0207605) numerically studied the Aizenman scaling. The proof uses no conformal-field-theory prediction.

## 1. Distinct clusters, prescribed colors, and the half-annulus law

For a discrete topological quadrilateral, let \(A,C\) be the two crossing sides. The events “at least \(k\) distinct blue crossings” (distinct connected components) and “\(2k-1\) vertex-disjoint ordered crossings with colors \(B,Y,B,\ldots,Y,B\)” are equal. One direction is separation by each yellow crossing. For the other, order simple representatives of \(k\) distinct blue crossings from one noncrossing side to the other. In each region between two consecutive blue representatives there is a yellow \(A\)-to-\(C\) crossing: otherwise the triangular site primal/matching dual crossing alternative gives a blue connector between those two representatives. The representatives are blue and disjoint, so the yellow paths lie separately in the intervening regions. This works in the standard hexagonal quadrilateral convention where sides are assigned to boundary arcs and connectivities use only its free random cells. Equivalently, resolve microscopic corners by adjacent exterior boundary intervals; no exterior cells are used to connect interior clusters.

For independent fair colors, [Smirnov–Werner 2001, §3 Remark 2](https://arxiv.org/pdf/math/0109120#page=4) is the exact color-switching equality for any prescribed ordered sequence of disjoint crossings of a topological rectangle. Therefore, if \(D_\eta(Q)\) is the maximum number of *vertex-disjoint yellow crossings* between these same sides,
\[
 \mathbb P(C_\eta(Q)\ge k)=\mathbb P(D_\eta(Q)\ge 2k-1),\qquad
 C_\eta(Q)\overset{\rm law}=\left\lfloor\frac{D_\eta(Q)+1}{2}\right\rfloor. \tag{2}
\]
The right side counts disjoint paths that are allowed to belong to the same yellow cluster. Treating those as distinct yellow clusters instead would give a false formula.

We use the fixed-number alternating-crossing scaling limit for simply connected quadrilaterals, in the smooth-sided cases rectangle and half-annulus. This is the exploration characterization and limit in [Smirnov–Werner §3.1, (7)](https://arxiv.org/pdf/math/0109120#page=6), with rigorous marked Jordan-domain exploration convergence as in [Camia–Newman](https://arxiv.org/abs/math/0604487). To recall the shape transfer in this input: start the exploration at a corner on the first crossing arc and stop on the opposite noncrossing arc, with the opposite corner as target. The alternating-crossing test is the specified finite number of successive traversals between crossing arcs before that stop. This is the same planar test on a rectangle as in the half-annulus. The near-hit and non-merger estimates in the proof of (7) are the boundary three-arm and interior six-arm estimates; the boundary-hit version is also in Camia–Newman Lemmas 6.2–6.4 and 7.1–7.2. One first keeps visits a positive distance from the finitely many corners, uses the stopped exploration convergence, and removes the cutoff using the fixed-point boundary arm estimates. More explicitly, an endpoint within a shrinking neighborhood of a marked corner supplies an arm from that neighborhood to fixed macroscopic distance, whose probability tends to zero uniformly as the mesh becomes fine. The initial corner is counted only as the initial hit, and a touch at the target corner is a stopping-arc hit rather than a completed traversal. Both quadrilaterals are piecewise smooth with right-angle corners, and the exponential map between them is regular up to the arcs and corners. Thus the limit for each prescribed fixed pattern is the same in their conformal images. This is not a new inference about path counts merely from weak convergence of an unparameterized trace, nor a uniform statement for a growing number of crossings at fixed mesh.

Let \(C_H\) denote the continuum-law limit for blue clusters crossing \([-H,0]\times[0,1]\) from bottom to top, transverse to its long axis for \(H>1\). Its existence follows from the fixed-\(k\) tests above (and tightness, for instance by BK applied to disjoint blue paths and the fixed-aspect Cardy crossing limit strictly below one). The map \(z\mapsto e^{\pi z}\) sends this quad to the half-annulus with radii \(r=e^{-\pi H}\) and 1, the bottom and top crossing arcs mapping to the two real segments. In that half-annulus, [Jiang–Yao 2019, arXiv:1612.01803, Propositions 3 and 6](https://arxiv.org/pdf/1612.01803#page=5) identify the maximum number of disjoint yellow paths joining the real segments with the radial critical passage time \(T^+\), whose scaling limit is their \(N(r)\). In Proposition 3 the equality with the path count is deterministic, and the alternative formula with interface half-loops uses an exterior monochromatic boundary and equality **in distribution**. Only the free path count is used in (2). In particular
\[
 C_H\overset{\rm law}=\left\lfloor\frac{N(e^{-\pi H})+1}{2}\right\rfloor . \tag{3}
\]
This is a fixed-\(H\) distributional identity, not a simultaneous coupling of the rectangular counts for all \(H\).

## 2. Exact transverse rate, mean, variance and normal law

In Jiang–Yao Theorem 2, the successive decrements \(Z_i\) of the logarithmic conformal radius of the reflected domains are strictly positive i.i.d. Their transform and moments are
\[
 M(s)=\mathbb E e^{sZ_i}=\frac{\sqrt3}{2\cos\!\big(\pi\sqrt{1/36+2s/3}\big)}
 \quad(s<1/3),\quad
 m=\frac{2\pi}{\sqrt3},\quad
 v=\frac{16\pi^2}{3}-8\sqrt3\,\pi .
\]
The formula is real by the hyperbolic-cosine continuation when the radicand is negative. Put \(S_j=\sum_{i=1}^jZ_i\), and \(\mathcal R(t)=\max\{j:S_j\le t\}\). The initial reflected domain is the unit disk, so the conformal radius after \(j\) cuts is \(e^{-S_j}\). The inradius is between one fourth of this and this, by the Koebe bound. The definition of \(N(r)\), as the number of cuts before the reflected domain ceases to contain the inner disk, gives the pathwise sandwich
\[
 \mathcal R(t-\log 4)\le N(e^{-t})\le\mathcal R(t). \tag{4}
\]
An endpoint convention changes neither the estimates nor the limits, or one can increase the offset slightly. The constant log-time error must not be used as a negligible *relative* error at a fixed aspect; below it is used only when \(H\to\infty\).

Let \(I(x)=\sup_{s<1/3}\{sx-\log M(s)\}\). For each \(u>u_*=\pi/(2m)=\sqrt3/4\), (3) and (4) sandwich the upper tail by the two probabilities that \(S_{2\lceil uH\rceil-1}\) is at most \(\pi H\) and \(\pi H-\log4\), respectively. Cramér's theorem at the same limiting slope \(\pi/(2u)\) then gives
\[
 \lim_{H\to\infty} -H^{-1}\log\mathbb P(C_H\ge uH)
   =J(u):=2u\,I\!\left(\frac{\pi}{2u}\right). \tag{5}
\]
The analogous lower-tail calculation uses \(S_{2\lfloor uH\rfloor+1}>\pi H+O(1)\) for \(0<u<u_*\). Since \(\inf\operatorname{supp}Z_i=0\) and its support is unbounded (respectively the large negative-\(s\) transform and the pole at \(s=1/3\)), \(I\) is finite on \((0,\infty)\); the tilted mean identifies a unique maximizer for every such slope. Thus \(J\) is strictly decreasing to its zero on \((0,u_*]\) and strictly increasing on \([u_*,\infty)\). The continuous endpoint is \(J(0)=\pi/3\): \(I(x)/x\to1/3\) as \(x\to\infty\), by bounding it above by \(x/3\) for \(x\ge m\) and below using any fixed \(0<s<1/3\). Interval subtraction of the two tail estimates and this endpoint give the full speed-\(H\) LDP on \([0,\infty)\). Exponential tightness follows from the upper tail or from the uniform Chernoff bound below.

For large \(q>0\),
\[
 \log M(-q)=-\pi\sqrt{2q/3}+O(1).
\]
Optimizing the transform gives \(I(x)=\pi^2/(6x)+O(1)\) as \(x\downarrow0\): if \(c=\pi\sqrt{2/3}\), the supremum of \(-qx+c\sqrt q\) is \(c^2/(4x)\), and restricting \(q\) to exceed a fixed large cutoff does not change it for small \(x\). Bounded \(q\) and nonnegative \(s\) cannot increase that asymptotic. Consequently
\[
                         \lim_{u\to\infty}J(u)/u^2=2\pi/3 .                  \tag{6}
\]
For completeness, (3)–(4) and Markov's inequality with \(q\) a sufficiently small fixed multiple of \(u^2\) give \(\mathbb P(C_H\ge uH)\le C e^{-c_0u^2H}\) uniformly in large \(u\) and \(H\ge1\). This allows the Laplace principle for all linear tests. If the unique \(q=q(s)>-1/3\) solves \(M(-q)=e^{-s/2}\), the exact limiting cumulant generating function is
\[
 \lim_{H\to\infty}H^{-1}\log\mathbb E e^{sC_H}=\pi q(s)
 \qquad(s\in\mathbb R).
\]
Indeed \(I(\pi/(2u))\ge-q\pi/(2u)+s/2\), with equality when \(\pi/(2u)=(\log M)'(-q)\); use the supremum of \(su-J(u)\).

The classical inversion of the i.i.d. sum CLT, (4), and (3) give \((C_H-u_*H)/\sqrt H\Rightarrow\mathcal N(0,\sigma_*^2)\), where
\[
 \sigma_*^2=\frac{\pi v}{4m^3}
             =\frac{\sqrt3}{2}-\frac9{4\pi}.
\]
The variance divided by \(H\) tends to the same constant by Jiang–Yao Proposition 5 and the \(O(1)\) rounding in (3) (Cauchy–Schwarz bounds the covariance correction by \(O(\sqrt H)\)). Their Proposition 5 also gives \(\mathbb E C_H/H\to\sqrt3/4\); that mean slope was already known from the [Hongler–Smirnov expected crossing-cluster formula](https://arxiv.org/abs/0909.4490). This CLT concerns the continuum scaling limit and does not replace lattice centering in arbitrary joint mesh/height limits.

## 3. Fixed aspect: the difficult upper probability bound

Fix \(u>u_*\), and for large \(k\) divide \([0,a]\times[0,1]\) into
\[
                     m_k=\lfloor ak/u\rfloor
\]
vertical strips of equal width \(a/m_k\). At the mesh level assign each shared boundary row to just one strip, so the site variables in the strips are independent. If the whole rectangle has \(k\) distinct blue crossers, every strip has at least \(k\): a path in each global cluster has a left-to-right subcrossing of the strip, and an in-strip connection between two such paths would already connect the global clusters. The in-strip sides are the corresponding boundary rows up to a single mesh. Taking mesh \(\eta\downarrow0\) for each fixed \(k,m_k\) yields
\[
 K(a,k)\le \mathbb P(C_{m_k/a}\ge k)^{m_k}.                                   \tag{7}
\]
Now \(H_k=m_k/a\to\infty\) and \(k/H_k\to u\), so (5), using nearby fixed density thresholds if necessary, gives
\[
 \liminf_{k\to\infty} -k^{-2}\log K(a,k)\ge a\,J(u)/u^2 .
\]
Send \(u\to\infty\) and use (6). The partition mechanism is Aizenman's (3.5); the new exact transverse rate supplies its sharp coefficient. Applying a constant conformal-radius error directly to the original square would not give this coefficient.

## 4. Fixed aspect: matching probability from longitudinal strips

Fix an integer \(j\ge1\). This time partition into \(b_k=\lceil k/j\rceil\) **horizontal** bands, each of aspect \(a b_k\) in the crossing direction. In every band require \(2j+1\) ordered, disjoint long crossings in the pattern \(Y,B,Y,\ldots,B,Y\). It supplies \(j\) blue clusters, with a yellow separator between any two blue paths, also across consecutive bands. The yellow paths are left-to-right crosscuts of the entire rectangle, even though constrained to a single band, so the blue clusters stay distinct when all restrictions are removed. Independent band interiors, with boundary rows assigned to one band, give the product lower bound after taking the mesh limit for fixed \(k,j\).

The map \(\exp(\pi z)\) from a height-one longitudinal rectangle to the half-annulus now maps its long-direction crossings to **radial** arms. Smirnov–Werner Theorem 3 and (3), (6), together with color switching and the same fixed-pattern transfer, give logarithmic cost
\[
                      \frac{\pi(2j+1)(2j+2)}6\,a b_k+o(b_k)
\]
for the band event as \(k\to\infty\) at fixed \(j\). Thus
\[
 \limsup_{k\to\infty}-k^{-2}\log K(a,k)
      \le \frac{\pi a(2j+1)(2j+2)}{6j^2}.
\]
Let \(j\to\infty\); this and (7) prove (1).

In particular the square gives \(2\pi/3\) in Aizenman's (3.13), taking a minus sign to make the coefficient positive. To compare the three regimes in that paper, for fixed \(k\) in a free longitudinal strip the same arm input applied to \(2k-1\) instead of \(2j+1\) has exact rate \(\pi(2k-1)(2k)/6\) per unit aspect. For \(k\ge2\) in a full annulus the analogous planar equivalence is \(2k\) **cyclically alternating** radial arms, giving exponent \(((2k)^2-1)/12\) by [Smirnov–Werner Theorem 4](https://arxiv.org/pdf/math/0109120#page=8); annular separation uses a yellow radial path in each sector between consecutive blue crossers. The cylinder conversion multiplies this last exponent by \(2\pi\). Those fixed-count exponents are prior immediate arm-law consequences; both coefficients agree to order \(2\pi k^2/3\), as predicted by Cardy. The sharp fixed-aspect high-count law and the exact transverse rate are the separate conclusions proved here.
