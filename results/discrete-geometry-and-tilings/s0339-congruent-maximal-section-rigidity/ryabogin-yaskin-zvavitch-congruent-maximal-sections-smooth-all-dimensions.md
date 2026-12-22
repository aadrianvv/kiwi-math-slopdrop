# Congruent maximal hyperplane sections of positively curved bodies in every dimension

This is a smooth all-dimensional companion to the [rough odd-dimensional theorem](ryabogin-yaskin-zvavitch-congruent-maximal-sections-odd-dimensions.md), for [Ryabogin–Yaskin–Zvavitch, §4, Question 5](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=5) (2012 online / 2013 proceedings). It does not impose a common intersection point on the maximizing planes. No claim is made for nonsmooth bodies in general even dimension.

**Theorem.** For every \(d\ge3\), a \(C^2_+\) convex body in \(\mathbb R^d\) with all maximal-volume hyperplane sections congruent is a Euclidean ball. Here \(C^2_+\) means \(C^2\) boundary with positive principal curvatures.

The rough result covers \(d=3\); below write \(m=d-1\ge3\). Recall from the companion that constant maximal volumes \(A\) imply unique maximizing heights \(t(u)\), continuous sections \(S_u\subset H(u,t(u))\), and \(S_{-u}=S_u\). This last property makes the continuous congruent family \(u+(S_u-c(u))\), where \(c(u)\) is its centroid, a **complete turning** in the sense of [Montejano, §3.1, pp. 859–861](https://ems.press/content/book-chapter-files/28269?nt=1#page=4). By his complete-turning obstruction, the common template and hence every \(S_u\) are centrally symmetric about their centroids. This topological implication is a prior result; the new assertion below is that the centroids cannot move. For clarity, the complete-turning obstruction uses a template point \(x\) with \(-x\) outside the centered template if symmetry fails. A congruence frame on a closed hemisphere gives a tangent field \(v\) from \(x\); on the equator \(v(u)\ne-v(-u)\) as the centered shapes agree. Interpolating on a collar to the normalized sum \(v(u)+v(-u)\), then reflecting, would give an even unit tangent field on the sphere. Its degree is both 1 by the tangent homotopy to the identity and 0 modulo 2 by factoring through the double covering of real projective space, a contradiction.

## 1. Differentiability of the maxima and of the congruence charts

For fixed \(u\), let \(S(u,t)=K\cap(tu+u^\perp)\). At a maximizing \(t\) this plane meets the interior (a support plane of the strictly convex body has section volume zero). In a neighborhood of this pair \((u,t)\), choose smoothly varying orthogonal frames and an interior point of the slices, obtained by projecting one fixed strict interior point of the maximizing slice onto nearby planes. The section radial functions in these frames are \(C^2\) in all local variables: intersect each radial line from that interior point with a local \(C^2\) defining function for \(\partial K\). Transversality holds uniformly because the centers remain a positive distance from the relative boundaries and their translates lie in the interior of \(K\). Thus the volume \(A(u,t)\) and sectional centroid are \(C^2\) in \((u,t)\) there by radial integration.

The height maximum is nondegenerate. In transverse coordinates the support function of \(S(u,t)\) in unit direction \(\theta\in u^\perp\) is
\[
 b(\theta,t)=\min_{\beta\in\mathbb R} \bigl(h_K(\theta+\beta u)-\beta t\bigr).
\]
Indeed the support of \(K\) at the minimizing tilted normal is attained at a point of height \(t\); the minimum exists by \(t\) strictly between the two support levels. The curvature condition gives \(h_K\in C^2\) off zero with positive homogeneous Hessian transverse to each ray. Consequently the second \(\beta\)-derivative is positive, the minimizer is \(C^1\), and \(b_{tt}=-1/\partial_{\beta\beta}h_K(\theta+\beta u)<0\) with a uniform negative bound for the compact set of directions and nearby heights. For small \(s\) one has the support inequality
\[
 \tfrac12\bigl(S(u,t+s)_{\perp}+S(u,t-s)_{\perp}\bigr)+c s^2 B^m
                   \subset S(u,t)_{\perp},\qquad c>0,
\]
where the subscript just means translating into \(u^\perp\). Brunn–Minkowski implies the second derivative of \(A(u,t)^{1/m}\) at the maximum is strictly negative. Since \(A_t=0\) there, also \(A_{tt}<0\). The implicit function theorem now makes \(t(u)\) and the maximizing centroid \(c(u)\) continuously differentiable.

The local congruence frames of the centered sections can be taken \(C^1\), not merely continuous. Work in smooth orthonormal local frames for \(u^\perp\), so the support functions of the centered sections vary \(C^1\) at each direction, by the formula for \(b\). As in the companion, restrict to a single \(SO(m)\)-orbit (the reflected orbit either coincides or is separate) with closed stabilizer \(G\). The differential of \(R\mapsto h_B(R^{-1}\cdot)\) has kernel exactly the Lie algebra of \(G\), since a rotation generator annihilating the support at every direction has a one-parameter group preserving it. Finitely many direction evaluations therefore give an injective differential on the tangent space of \(SO(m)/G\) at the chosen template frame. Select a square full-rank set of coordinates and use the inverse function theorem locally on this quotient, together with a smooth local section of \(SO(m)\to SO(m)/G\). The selected evaluations of the actual section are \(C^1\), so the resulting congruence isometry varying over \(u\) is \(C^1\).

## 2. First variation and the antipodal rank argument

Fix \(u\) and write points of \(\partial S_u\) as \(c(u)+w\), with \(w\in \partial B_u\subset u^\perp\) and \(B_u=S_u-c(u)\). Let \(\nu(w)\) be the unit outer normal in \(u^\perp\). The outer normal of \(K\) at this point is a positive multiple of \(\nu(w)+q(w)u\), with continuous \(q\), since the slicing plane meets the interior and is thus transverse at the boundary. Since \(B_u\) is centrally symmetric, \(\nu(-w)=-\nu(w)\); since it is strictly convex, each spherical unit normal occurs at exactly one boundary point.

For \(v\in u^\perp\), put \(C v=P_{u^\perp}Dc(u)[v]\) and define \(p\in u^\perp\) by \(p\cdot v=u\cdot Dc(u)[v]\). Differentiating a fixed template point in the \(C^1\) congruence frame yields boundary velocity
\[
        C v+\Omega_v w + u\,(p\cdot v-w\cdot v),
\]
where \(\Omega_v\) is skew-symmetric on \(u^\perp\). The normal component \(-u(w\cdot v)\) comes from differentiating \(w\cdot u=0\) in the moving frame. This velocity is tangent to \(\partial K\), so
\[
 \nu(w)\cdot(Cv+\Omega_vw)+q(w)(p\cdot v-w\cdot v)=0 .                \tag{1}
\]
Stationarity of the slice volume in the height gives \(\int_{\partial B_u}q\,dS=0\): in the moving plane translated by \(a u\), the normal speed projected back into \(u^\perp\) is \(-q\), by differentiating its boundary constraint. Integrating (1), the integrals of \(\nu\cdot Cv\) and \(\nu\cdot\Omega_vw\) vanish by the divergence theorem. Thus also \(\int q(w)w\,dS=0\).

Subtract (1) at \(w\) and at \(-w\) and write \(q_e(w)=(q(w)+q(-w))/2\), \(q_o(w)=(q(w)-q(-w))/2\). This gives
\[
                   C^\top\nu(w)=q_e(w)w-q_o(w)p.                   \tag{2}
\]
Let \(P\) be the orthogonal projection in \(u^\perp\) onto \(p^\perp\) when \(p\ne0\), and the identity when \(p=0\). Then \(P C^\top\nu(w)=q_e(w)Pw\). If the image of \(P C^\top\) is proper in \(\operatorname{im}P\), the points \(w\) with \(Pw\) outside that image form a dense subset of the boundary: the exceptional points lie in a proper linear subspace, and the centered body has a positive radial function. Thus \(q_e=0\) everywhere. If \(P C^\top\) instead has full rank in \(\operatorname{im}P\), its kernel has dimension zero or one. A zero of \(q_e\) must then have \(\nu(w)\) on at most one antipodal pair of directions, giving at most two possible zeros. The boundary of an \(m\)-body is an \((m-1)\)-sphere, so for \(m\ge3\) the complement of at most two points is connected. The continuous \(q_e\) has fixed nonzero sign there, contradicting \(\int q_e\,dS=\int q\,dS=0\). Thus always \(q_e=0\).

By antipodal symmetry of surface measure, \(\int q_o(w)w\,dS=\int q(w)w\,dS=0\). Integrate (2) tensored with \(w\) and use \(\int_{\partial B_u}\nu(w)\otimes w\,dS=A I\) from the divergence theorem. We obtain \(C=0\) at every \(u\).

## 3. Concurrency and conclusion

We now know \(Dc(u)[v]=(p\cdot v)u\) for every \(v\in T_u S^m\). In local coordinates \(z_i\), write \(\partial_i c=p_i u\). Equality of distributional mixed derivatives and projection onto \(u^\perp\) give
\[
                  p_i\,\partial_j u-p_j\,\partial_i u=0.
\]
This projection is valid for \(c\in C^1\) and continuous \(p_i\), since multiplication by the smooth projection annihilates the distributional derivatives of \(p_i\) times \(u\). Distinct coordinate tangent vectors are linearly independent; hence each \(p_i=0\). The centroid is constant, and every maximal section passes through that common point. [Schneider's central congruent-section theorem](https://doi.org/10.1112/blms/12.1.52) finishes. Alternatively, the common point of the maxima gives central symmetry by [Makai–Martini–Ódor](https://doi.org/10.1112/S0025579300015680), and the constant central volumes give the ball by even Funk injectivity.
