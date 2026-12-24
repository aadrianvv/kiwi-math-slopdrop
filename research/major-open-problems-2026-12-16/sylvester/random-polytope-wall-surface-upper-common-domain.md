# Exact positive pressure throughout the common wall-density domain

Let \(K\subset\mathbb R^3\) and its boundary law have the hypotheses of [the exact near-mean upper-rate paper](random-polytope-wall-surface-mean-rate.md). Put \(g_*=\min_H\min_{x\in H}g_H(x)>0\), \(M=\log n\), and \(X_n=n(V_2(K)-V_2(Q_n))\). Retain the ideal two-wall stationary block \(S_T\) defined there, its pressure \(\Lambda(\theta)=\lim(2T)^{-1}\log\mathbb E e^{\theta S_T}\), and its upper-tail rate \(I_+(x)\). Then
\[
       \lim_{n\to\infty}M^{-1}\log\mathbb E e^{\theta X_n}
             =\Lambda(\theta)\qquad(0<\theta<2g_*)           \tag{41}
\]
in both sampling models. Consequently, for every \(x>m\) at which \(I_+\) has a supporting slope \(\theta\in(0,2g_*)\), the actual upper-tail exponent exists and equals \(I_+(x)\). In particular (41) covers the entire **open** bounded-pressure domain \(0<\theta<2/\mathcal H^2(\partial K)\) of the uniform **Poisson** model, by the [positive-domain theorem](random-polytope-wall-surface-upper-moment-domain.md). In the uniform fixed-size model its pressure is still bounded for some \(\theta>2/\mathcal H^2(\partial K)\), so (41) is not an assertion of the entire fixed-size domain. No equality is asserted at the uniform Poisson critical argument.

Two geometric refinements remove the small-parameter restriction of the earlier proof. The actual exterior term pays **half** its old wall mass after counting both endpoints of a missing projection fiber, rather than a rough one-end bound. The ideal block also pays at most half the two scalar wall losses, by a transverse perimeter calculation.

## 1. Scalar ideal wall moments and the transverse perimeter bound

For the quadrant Poisson process of intensity \(g\,dx\,dz\), let \(h(x)\) be the lower nonincreasing boundary of its closed upper-right convex hull. Equivalently \(h(u)\) is the infimum of average \(z\) over finite convex combinations with average \(x\le u\). Requiring equality has the same value: a far-right point of bounded height repairs any positive slack with vanishing weight. We need only the elementary bound
\[
  \log\mathbb E\exp\!\left[t\int_1^{e^T}h(x)\,dx\right]
                      \le C_{t,g}(T+1),\qquad 0<t<g.       \tag{42}
\]
Here is a vacancy proof. The region \(1<x<e^T,\ 0<z<h(x)\) is empty and, after shifting the horizontal origin, is a two-dimensional downset. The event \(h(1)>Cs\) has probability at most \(e^{-gCs}\), by considering the rectangle \(0<x\le1,\ 0<z\le Cs\) whose points alone would give a feasible relaxed cost. On its complement, if area exceeds \(s\ge1\), apply the multiplicative inner grid of [the surface vacancy theorem](random-polytope-wall-surface-tails.md) inside the rectangle of sides \(L_1\le e^T,L_2=Cs\), with minimum coordinate lengths proportional to \(1/(1+L_2)\) and \(1/(1+L_1)\). These discard only \(O(1)\) area; if a side is itself shorter than its minimum, the entire rectangle area is \(O(1)\) and can be absorbed in that error. The inner vacant area is at least \((1-\eta)s-O(1)\). There are \(O_\eta(T+\log(2+s)+1)\) levels per coordinate, hence at most exponentially that many staircase descriptions. Thus the tail is bounded by
\[
 e^{-gCs}+\exp\{C_\eta(T+\log(2+s)+1)-g(1-\eta)s\}.
\]
Take \(C>1\) and \(g(1-\eta)>t\), and integrate the exponential tail. This proves (42) uniformly on bounded positive parameter subintervals below \(g\).

For a fixed ideal half-edge \(j\), let \(r_1,r_2\) be its two unit transverse rays and \(W=\operatorname{cone}(r_1,r_2)\). At fixed axial coordinate \(u\), form the closed convex set \(C_u\subset W\) from all attainable transverse convex combinations with mean axial coordinate exactly \(u\), by taking the closure after adding \(W\). For any outward normal \(\nu\) in the polar arc \(W^\circ\cap S^1\), adding \(W\) does not change the support in direction \(\nu\). The same equality-versus-relaxation repair, on either wall, shows that the angular score of the ideal two-wall model is \(-u h_{C_u}(\nu)\), with \(h_{C_u}\) the support function. If \(h_i(u)\) is the scalar boundary of wall \(i\) alone, \(C_u\) contains \(\operatorname{conv}\{h_1(u)r_1,h_2(u)r_2\}+W\), using closure to include the endpoints even if an infimum was not attained.

Truncate \(W\) by writing transverse vectors \(a_1r_1+a_2r_2\) and imposing \(a_1+a_2\le L\), for \(L>\max h_i(u)\). The outer segment \(a_1+a_2=L\) is contained in \(C_u\). For normals outside the polar arc, a support maximum of the triangle lies at an outer vertex, so the support loss is zero. For normals in the polar arc, radially drawing any exterior point of \(C_u\) down to the outer segment can only increase its scalar product with \(\nu\), so the truncation has not changed the relevant support of \(C_u\). The two-dimensional Cauchy perimeter formula on these bounded sets now gives
\[
  \int_{W^\circ\cap S^1} -h_{C_u}(\nu)\,d\nu
       \le h_1(u)+h_2(u).                                  \tag{43}
\]
Indeed the truncated sets share the outer segment, and share both old rays from at worst \(h_i(u)r_i\) to \(Lr_i\); the new boundary length can only lower the perimeter loss. This argument works for every nondegenerate wedge, not just orthogonal rays.

For a fixed axial edge direction, the line of eligible normals from a Haar projection plane is uniform modulo \(\pi\) in the transverse plane and independent of the axial projection length \(J\), whose mean is \(\pi/4\). The eligible visible orientation is exactly the polar arc. The \(V_2\) Kubota constant is 2. Hence the angular weight for the ideal half is \(d\nu/2\) over that arc. Using (43) and converting \(u=e^s\),
\[
       S_T\le \frac12\sum_j\sum_{i=1}^2\int_1^{e^T}h_{j,i}(u)\,du .
                                                               \tag{44}
\]
On the right all the scalar wall inputs are independent (there is only this inequality for the original shared-angle scores). By (42), \(\log\mathbb E e^{\theta S_T}=O_\theta(T+1)\) for every \(\theta<2g_*\). The same uniform bound holds after discarding angles. In particular the stationary ideal pressure exists by the association/superadditivity proof of the preceding paper and is finite and continuous on the whole indicated open interval.

## 2. Exterior radial loss and both boundary-fiber endpoints

Keep the geometry, deterministic log grid, common retained planes of margin \(\beta>0\), and adaptive seam selection of §§2–3 of the preceding paper. In particular \(u_0=n^{-1/2}M\). The two actual bracket guards give \(H_n(E,u)\le C_\beta L_0 M\) for \(u\ge u_0\) on their good event, and the total guard-sum condition used to choose the seams has probability \(1-e^{-K M}\) for any desired fixed \(K\), by taking \(L_0\) large. The Hausdorff and interior-ball exceptions are superexponential on this scale. For a fixed cut vector \((A_j,B_j)\) among the choices in that paper, use the same disjoint core rectangles. We improve only the exterior envelope, leaving all seam and core comparisons intact.

Consider a retained plane \(E\) and a point in the missing radial segment associated to a visible edge \(F\) at axial position \(u\). Write the projected point as \((1-t)\pi_E(v+u e_F)\) with \(0\le t\le\delta_n(E,u)\). For **every** preimage \(P\in K\) of this point its support slack in the exposing direction is \(t h_K(\nu)\), hence \(|z(P)|\le C_\beta t\), by the transverse wedge margin. Comparing the projection along the axial direction, \(J\ge\beta\) gives \(|x(P)-u|\le C_\beta t\). On the good event, for \(u\ge u_0\),
\[
      t\le C_\beta L_0 M/(n u),\qquad |x(P)-u|=o(u),
                           \qquad |z(P)|\le C_\beta L_0 M/(n u).   \tag{45}
\]
For \(u<u_0\), the good Hausdorff event gives \(t=O(u_0)\), so all preimages are in \(B(v,C_\beta u_0)\).

The non-seam exterior \(u_0\le u\le A_j/R\), \(R B_j\le u\le L_F/2\) is therefore covered, **in every boundary preimage**, by wall rectangles in that half's two incident walls of the following sizes and axial ranges:
* left: axial coordinates between \(u_0/2\) and \(2 A_j/R\), normal depth \(C_\beta L_0 M/(n u_0)\);
* right: axial coordinates between \(R B_j/2\) and \(3L_F/4\), normal depth \(C_\beta L_0 M/(n R B_j)\).
For large \(n\), (45) places these endpoint preimages on the two incident walls. Near \(v\), a nonincident wall through \(v\) has \(|x|\le C|z|\), incompatible with (45); away from both vertices only the incident walls meet a sufficiently thin tube. Each entire rectangle stays in the corresponding incident wall and its narrow axial wedge, since its minimum axial location is large compared to the transverse depth and its maximum is uniformly below the opposite endpoint. Use also the affine vertex boxes of the preceding paper covering the balls \(B(v,C_\beta u_0)\). All listed boxes lie outside all core rectangles for the fixed cut vector: near a common vertex the narrow edge wedges are disjoint, the far endpoints of exterior rectangles stay away from other vertices, and at its own edge the axial ranges are outside \([A_j,B_j]\) for large \(R\). Vertex boxes are smaller than any core location. The exterior boxes can overlap each other without harm.

For each listed box take the hull of its **own** wall observations only, and let \(W_H\subset H\) be the union over boxes in wall \(H\) of box area missing from its corresponding local hull. Every actual missing boundary preimage lying in a box belongs to \(W_H\), because the local hull is contained in the actual hull. Put \(U_{\rm out}=\mu(\bigcup_H W_H)\). It depends only on observations outside all the core rectangles. At almost every missing projected point as above the fiber is a nontrivial line segment in \(K\): the interior of a full-dimensional convex body projects onto the interior of its projection. Both endpoints are distinct boundary points absent from the sample hull, and both are now in the listed boxes, hence in the appropriate \(W_H\). Outside a projected null set these endpoints lie on two different nondegenerate walls (edges project to null sets; a wall parallel to the fiber has zero projected area). Therefore the missing projected region is counted at least twice in \(\sum_H \operatorname{area}(\pi_E W_H)\). Integrating over the retained planes and then enlarging to all planes for the upper bound gives
\[
  \text{normalized exterior loss}
     \le \frac{2n}{2}\sum_H\int \operatorname{area}(\pi_E W_H)\,dE
     =\frac n2\sum_H\operatorname{area}(W_H)
     \le\frac{n}{2g_*} U_{\rm out}.                           \tag{46}
\]
Here 2 is the \(V_2\) Kubota constant and the mean planar Jacobian on a fixed wall is \(\mathbb E|N_E\cdot\nu_H|=1/2\). The equality is valid for each fixed configuration and measurable wall set. Merely counting one fiber endpoint would lose the critical factor two.

The local vacancy grid gives the sharp-slope moment bound for (46). In a wall box of side lengths \(L_1,L_2\), the missing set is a union of empty affine half-space caps, each group with fixed signs of its coefficients a downset after reflecting coordinates within the box. Use a fixed fine multiplicative mesh with minimum side lengths proportional to \(1/(nL_2)\), \(1/(nL_1)\), discarding \(O(1/n)\) area; if the box itself is smaller, simply discard it within this budget. The dimensions above give \(n L_1 L_2\le C_{\beta,R,L_0} n^{2\delta}M^C\) for each exterior rectangle, and \(O_\beta(M^2)\) for vertex boxes. Thus there are \(O_\eta(\delta M)+O_{\eta,\beta,R,L_0}(\log M+1)\) levels per coordinate and the logarithmic staircase count has the same bound. The union of inner boxes has mass at least \((1-\eta)U_{\rm out}-C/n\): applying the fixed fine mesh to each missing sign group and summing its relative error is enough, because the number of groups and wall boxes is fixed, even if they overlap. Since all the inner boxes are vacant, the Poisson bound is
\[
  \Pr(n U_{\rm out}>s)
      \le \exp\{C_\eta\delta M+O_{\eta,\beta,R,L_0}(\log M+1)
                                -(1-\eta)s\}.
\]
Take \(\eta\) small at any \(\theta<2g_*\) and integrate after scaling by \(1/(2g_*)\). It follows that
\[
 \log\mathbb E e^{\theta nU_{\rm out}/(2g_*)}
                \le C_\theta\delta M+
                           O_{\theta,\beta,R,L_0}(\log M+1). \tag{47}
\]
The coefficient of \(\delta M\) does not depend on \(\delta\) or the cut vector. This is a moment of an independent exterior envelope, not an independence assertion for true radial contributions.

## 3. Completing the comparison and its scope

For the Poisson model, the global deterministic bound \(X_n\le nU_n/(2g_*)\) holds in every dimension of the hull: in full dimension subtract the common old-wall area from both surfaces; in dimension two the intrinsic \(V_2(Q_n)\) is the full planar area and hence at least the common wall area; in lower dimension the common wall area is zero. The same full-surface vacancy grid gives \(\log\mathbb E e^{t X_n}=O_t(M)\) for every \(t<2g_*\). Thus for a desired \(\theta<2g_*\), choose \(t>\theta\) in this interval and use Hölder to discard the exponentially rare bad events, choosing the desired error rate \(K\) as large as needed. There is no need to change the pointwise good-seam argument of the preceding paper.

Use (47) as the exterior moment in place of its small-parameter guard moment (11). The core comparison (12) is unchanged and its ideal exponent can now be any perturbed \(\theta(1+C\gamma)/(1-\epsilon)<2g_*\), by (44). The sum over cut vectors still costs \(o(M)\). Send the density, multiplicative and cut slacks to zero in the same order. For the omitted planes, the original estimate \(0\le X_n-X_{n,\beta}\le C\omega_\beta nU_n\) and Hölder work at every \(\theta<2g_*\): keep \(p>1\) with \(p\theta<2g_*\), then decrease \(\beta\) so the conjugate-exponent term is inside the global small positive moment bound, then let \(p\downarrow1\). This proves the upper half of (41).

For the lower half, use the deterministic-cut useful-left vacancy comparison (14) of the earlier paper. All discarded ideal exceptional sets cost negligibly in the positive moment by Hölder with (44) at a slightly larger parameter \(<2g_*\), after choosing its bounding height cutoff \(C_0M\) sufficiently high. The true superexponential radial exception is likewise negligible in the coupled ideal moment. This proves equality in Poisson size. The same independent Poisson count sandwich as before transfers the fixed-size pressure at every \(\theta\) in this common interval: both Poisson parameters needed for the perturbations and the higher Hölder parameter for count failure can stay within it.

The lower bound \(\liminf M^{-1}\log\Pr(X_n>xM)\ge-I_+(x)\) for all fixed \(x>m\) already follows from the earlier deterministic-cut comparison; it did not require a matching moment beyond its interval. The ideal Laplace identity holds throughout this interval by the same finite-grid tail integration, using (44) at a slightly larger parameter below $2g_*$ to control the far tail. Equation (41) and Chernoff at any supporting slope in $(0,2g_*)$ give the converse on the stated range. Under uniform sampling the earlier positive-domain result implies divergence on the Poisson logarithmic scale for every \(\theta>2g_*\), so the Poisson result really covers both open sides of its pressure domain.

**Remaining gate.** In fixed size the global moment can remain bounded above \(2g_*\), even on the unit cube. Inequality (46) only uses the two preimages and pays all old exterior wall area at coefficient \(1/(2g_*)\); beyond that it is not sharp enough to transfer the exact exterior pressure. The deterministic small-loss tangent/flux constants concern the total replaced surface, while (46) integrates a subset of radial locations. Applying those tangent constants to the exterior by assertion would assume precisely a missing local replacement-area accounting or an equivalent independent exterior comparison. No such claim is made. For the same reason the open bounded-pressure-domain result by itself does not identify upper-tail thresholds whose supporting ideal slopes lie at or above \(2g_*\). \(\square\)
