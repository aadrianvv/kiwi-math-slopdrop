# Maximal sections of individual constant widths force a smooth three-dimensional body to be a ball

Research draft, 19 Dec 2026.

**Theorem.** Let \(K\subset\mathbb R^3\) have \(C^2\) boundary with both principal curvatures positive. If for every unit normal a maximal-area section has constant planar width, then \(K\) is a Euclidean ball. Initially the width may depend on the section normal, and the sections need not be congruent or symmetric. If the widths are assumed equal across planes, the conclusion holds for arbitrary convex \(K\subset\mathbb R^d\), \(d\ge3\), with no regularity.

The first assertion answers [Ryabogin–Yaskin–Zvavitch, §4 Question 6](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=5) in the \(C^2_+\) class. The original does not require smoothness, and its unrestricted varying-width case is not settled here. [Montejano (1991)](https://doi.org/10.1007/BF00181407) treats sections through a given fixed point (and more general sectional dimensions), not shifted maximizing sections. The two-point maximal transversal below is part of [Makai–Vrećica–Živaljević, remark following Theorem 5](https://www.renyi.hu/~makai/vrzi.pdf#page=5).

## 1. First variation of width and of section area

Set \(V=u^\perp\). Let \(t(u)\) be the maximizing height in direction \(u\). Strict convexity gives uniqueness and the maximizing plane crosses \(\operatorname{int}K\). The height is \(C^1\): transverse slice areas \(A(u,t)\) are \(C^2\) by local radial parametrization at a smoothly moving interior reference point. At fixed \(u\), the projected slice support in unit direction \(\nu\in V\) is
\[
 b(\nu,t)=\min_\beta\bigl(h_K(\nu+\beta u)-\beta t\bigr).
\]
Its second \(t\)-derivative is \(-1/\partial_{\beta\beta}h_K(\nu+\beta u)<0\) at the minimizing \(\beta\): \(C^2_+\) makes the Hessian of the homogeneous support function positive off its radial kernel. The minimizer exists for transverse heights and satisfies \(h_\beta=t\), giving the formula by implicit differentiation. In a neighborhood of the maximum at fixed \(u\) the second derivative is bounded above by a negative constant, uniformly in \(\nu\). Taking the midpoint inequality for \(b\) into the slice, the projected slice at \(t\) contains the Minkowski average of the projected slices at \(t\pm s\) plus a disk of radius \(c s^2\) for some \(c>0\). Brunn–Minkowski implies \((A^{1/2})_{tt}<0\) there, and at its stationary point \(A_{tt}<0\). The implicit function theorem for \(A_t=0\) now gives the claimed \(C^1\) height. The projected maximizing sections themselves are \(C^2_+\) planar curves because their curvature is the ambient normal curvature along the common tangent divided by the positive length of the projected normal.

Fix \(u\) and an oriented frame of \(V\). Write \(\nu(\theta)=(\cos\theta,\sin\theta)\) in that frame and \(\tau=\nu'\). Denote by \(b(\theta)\) the support of the maximal section projected to \(V\) (the actual section is lifted by \(t(u)u\)). Its constant width \(W=W(u)\) means \(b=W/2+g\) with \(g(\theta+\pi)=-g(\theta)\). The support points of the projected slice at \(\nu\) and \(-\nu\), respectively, are
\[
 w_+=g\nu+g'\tau+(W/2)\nu,\qquad
 w_-=g\nu+g'\tau-(W/2)\nu .
\]
Let \(q(\theta)\) be the normal slope: the ambient outward normal at \(x_+=t(u)u+w_+\) is a positive multiple of \(\nu+q(\theta)u\). At \(x_-=t(u)u+w_-\) it is a positive multiple of \(-\nu+q(\theta+\pi)u\). Transversality ensures the slopes are continuous and finite. Write \(q_e,q_o\) for their even and odd parts under the shift by \(\pi\).

For a tangent variation \(v\in V\) of \(u\), transport \(\nu\) in orthonormal frames with no infinitesimal in-plane rotation (or along the geodesic in this direction). The support point paths are \(C^1\) locally, by the support minimizer above and \(h_K\in C^2\). Differentiating \(\langle u,x_\pm\rangle=t(u)\) gives their vertical velocities \(p\cdot v-w_\pm\cdot v\), where \(p=\nabla t(u)\). Tangency to \(\partial K\) gives the signed horizontal support velocities
\[
 \pm\nu\cdot D_v x_\pm=q(\theta_\pm)(w_\pm-p)\cdot v,\qquad
 \theta_+=\theta,\quad \theta_-=\theta+\pi .
\]
The derivative of the sum of the two opposite projected support values is precisely the sum of these signed velocities: derivatives from the frame change and the projection cancel for the two opposite directions. Since that sum equals \(W(u)\) in each frame, this also proves \(W\in C^1\). With \(f=g-p\cdot\nu\) the vector identity becomes
\[
 \nabla W=2q_e(f\nu+f'\tau)+W q_o\nu . \tag{1}
\]
In particular, putting \(H=\nabla W\cdot\nu\) gives
\[
 H=2q_e f+W q_o,\qquad H'=2q_e f'. \tag{2}
\]
These are pointwise in \(\theta\); \(H'\) in the second identity means differentiating \(\nabla W\cdot\nu\), not differentiating \(q_e\).

The section radius of curvature is \(r=b+b''=W/2+D\), where \(D=f+f''=g+g''\), since \(p\cdot\nu\) is a first harmonic. At opposite points the radii sum to \(W\), so positivity gives \(|D|<W/2\). Parallel height motion has projected boundary normal speed \(-q\), by the same normal tangency calculation with \(u\) fixed. At the maximum its area derivative is zero, so
\[
 0=\int_0^{2\pi} q(\theta)r(\theta)\,d\theta
   = \int_0^{2\pi} \bigl[(W/2)q_e+q_oD\bigr]\,d\theta .
\]
Since \(H\) is a first harmonic, \(\int HD=\int (H+H'')f=0\). Substitute (2) to obtain the height-stationarity identity
\[
    0=\int_0^{2\pi} q_e\bigl(W^2/4-fD\bigr)\,d\theta . \tag{3}
\]

## 2. A signed integral forces the widths to agree

Suppose \(\nabla W\ne0\) at the fixed \(u\). Rotate the frame so \(H(\theta)=A\cos\theta\) with \(A>0\). By (2), \(q_e\) is nonzero whenever \(\sin\theta\ne0\); it is continuous and \(\pi\)-periodic, so its strict signs on the two open semicircles coincide.

We first show \(f'(0)=f'(\pi)=0\), which is necessary for the endpoint calculation. On \(0<\theta<\pi\), \(f'\) is nonzero and of constant sign by \(2q_e f'=-A\sin\theta\). On \(\pi<\theta<2\pi\), oddness of \(f'\) under a shift by \(\pi\) gives the opposite sign. Its continuity forces the two endpoint values to vanish.

For \(0<\theta<\pi\), set \(L(\theta)=f(\theta)+\cot\theta\,f'(\theta)\). The derivative identity
\[
 (\sin\theta\, f+\cos\theta\,f')'=\cos\theta\,D
\]
has zero endpoint values at \(0,\pi\). For \(0<\theta\le\pi/2\), integrate from \(0\) and use \(\int_0^\theta|\cos s|\,ds=\sin\theta\). For \(\pi/2\le\theta<\pi\), integrate from \(\pi\) and use \(\int_\theta^\pi|\cos s|\,ds=\sin\theta\). Thus \(|L(\theta)|<W/2\) throughout the open semicircle, since \(\max|D|<W/2\). By parity the bound holds on the other semicircle as well. In addition
\[
 q_eL = q_e f - (A/2)\cos\theta .
\]
As \(\int_0^{2\pi}\cos\theta\,D\,d\theta=0\), replacing \(f\) by \(L\) in (3) does not change it (isolated endpoints can be ignored). But \(W^2/4-LD>0\), so the strict constant sign of \(q_e\) off two points contradicts (3). Therefore \(\nabla W=0\) everywhere on the sphere and \(W\) is a single common width.

## 3. Common width suffices without regularity

This last step works in \(d\ge3\). Suppose in each direction \(u\) some maximizing hyperplane section has the same planar or higher-dimensional constant width \(W>0\), measured in the section plane. All maximizing sections in one direction are translates by equality in Brunn–Minkowski, so they all have that width. Every pair of points of \(K\) is contained in some maximizing hyperplane (the indicated Makai–Vrećica–Živaljević theorem with balls centered at the two points). Thus \(\operatorname{diam}K\le W\), since a section of constant width \(W\) has diameter \(W\). For every \(v\in S^{d-1}\), a maximizing section in any plane perpendicular to \(u\perp v\) witnesses width at least \(W\) in direction \(v\). Consequently \(K\) has constant width \(W\). For each \(u\) its maximizing section has the same support widths as the orthogonal projection of \(K\) to \(u^\perp\); the projected section is contained in that projection, so both opposite support inequalities must be equalities separately. Hence the projected section is the whole projection.

In particular the unique support point \(x(v)\) of \(K\) at unit normal \(v\) lies in every chosen maximizing plane perpendicular to \(u\perp v\). Uniqueness follows already from constant width: \(K+(-K)=W B^d\), whose singleton support face is the Minkowski sum of the corresponding support faces. Equivalently \(x(v)=\nabla h_K(v)\) for the homogeneous support function. For any \(v_1,v_2\), testing all \(u\perp\operatorname{span}(v_1,v_2)\) now gives
\[
 x(v_1)-x(v_2)\in\operatorname{span}(v_1,v_2),
\]
since both points lie in the same chosen plane with each such normal \(u\).

Take an orthonormal basis \(e_1,\ldots,e_d\). For each coordinate \(j\), the \(e_j\)-coordinate of \(x(e_i)\), for \(i\ne j\), is independent of \(i\) by this span property; denote it by \(c_j\). Hence \(x(e_i)-c\in\mathbb Re_i\). For any unit \(v\) choose \(e_i,e_j\) such that \(v,e_i,e_j\) are linearly independent. Then \(x(v)-c\) lies in both \(\operatorname{span}(v,e_i)\) and \(\operatorname{span}(v,e_j)\), thus is parallel to \(v\). The spherical gradient of \(h_K(v)-c\cdot v\) vanishes everywhere. This function is constant, and the width fixes the constant as \(W/2\). Therefore \(K=c+(W/2)B^d\).
