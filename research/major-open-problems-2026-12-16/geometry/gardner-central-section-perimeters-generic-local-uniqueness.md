# Local determination by central-section perimeters near a ball and generically

Research draft, 18 December 2026. This is a local result for two origin-symmetric bodies, not an answer to the global uniqueness question.

Gardner's *Geometric Tomography*, Problem 7.5 (1995, p. 258; Problem 7.6 in the 2006 edition, p. 289), asks whether two origin-symmetric convex bodies in $\mathbb R^3$ with equal perimeters in corresponding central plane sections must coincide. The question in all section dimensions and at the perimeter index is the part $i=k-1$ of [Rusu's 2008 dissertation, Conjecture 1, p. 3](https://people.math.sc.edu/howard/Theses/rusu.pdf#page=11). [Rusu's Theorem 7, pp. 4–5](https://people.math.sc.edu/howard/Theses/rusu.pdf#page=13) proves rigidity of analytic one-parameter deformations through a ball. [Yaskin's 2010 paper](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf) handles origin-symmetric convex polytopes for central hyperplanes, which also gives all central k-section data for polytopes by restricting both bodies to each (k+1)-plane, and cites the separate result for revolution bodies in dimension three. [Gardner's September 2026 update, p. 12](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12) confirms these partial scopes and the continuing global question. The result below compares arbitrary pairs in an actual $C^2$ neighborhood, needs no analytic path joining them, and applies near a $C^2$-open dense set of positively curved bodies.

**Theorem.** Let $d\ge3$ and $2\le k\le d-1$, with $m=k-1$ and $s=m/2$. For a positive $C^2$ radial function $r$ on $\mathbb S^{d-1}$ of a star body $K_r$, write $\mathcal P(r)(S)$ for the $(k-1)$-dimensional area of the boundary of $K_r\cap S$ inside $S$, divided by the area of the unit $(k-1)$-sphere, for $S\in\operatorname{Gr}(d,k)$. For each constant $r_*>0$, there is a $C^2$ neighborhood of $r_*$ and $C<\infty$ such that for any even $r_1,r_2$ in this neighborhood,
\[
 \|r_1-r_2\|_{L^2(\mathbb S^{d-1})}
   \le C\|\mathcal P(r_1)-\mathcal P(r_2)\|_{H^s(\operatorname{Gr}(d,k))}.       \tag{1}
\]
The same conclusion holds around every member of a $C^2$-open dense subset of the origin-symmetric $C^2$ convex bodies with everywhere positive principal curvatures, topologized by their radial functions. In particular, the two bodies need not be individually known to be balls, analytic, or bodies of revolution. This does not exclude a remote body with the same data as a given body.

## 1. Linearization with only a second radial jet

All sphere and Grassmannian measures used for transforms are invariant probability measures. Put $V=S\cap\mathbb S^{d-1}$ and $D=(r^2+|\nabla_V r|^2)^{1/2}$, with all quantities evaluated on $V$. The induced area element of $x\mapsto r(x)x$ is $r^{m-1}D$ times the angular area element: its first fundamental form is $r^2 I+\nabla_Vr\otimes\nabla_Vr$. Thus $\mathcal P(r)(S)=\int_V r^{m-1}D$. For a $C^2$ variation $g$, differentiate and integrate the first tangential derivative of $g$ by parts on the closed sphere $V$. Writing $a=\nabla_Vr$, $B=\nabla_V^2r$, this gives
\[
 \frac{d}{dt}\mathcal P(r+tg)(S)\bigg|_{t=0}
   =T_r g(S)=\int_V w_r(S,x) g(x)\,dx,
 \qquad
 w_r=r^{m-1}\left[\frac{mr-\operatorname{tr}B}{D}
                +\frac{r|a|^2+B[a,a]}{D^3}\right].                         \tag{2}
\]
For example, the divergence term used is
\[
 \operatorname{div}_V(r^{m-1}a/D)
  =(m-1)r^{m-2}|a|^2/D+r^{m-1}\operatorname{tr}B/D
       -r^{m-1}(r|a|^2+B[a,a])/D^3.
\]
For $r\equiv R$, the weight is the constant $mR^{m-1}$. For a positively curved convex body the weight is everywhere positive. Indeed, the first variation of section surface area is the normal speed times the sum of the positive principal curvatures, integrated against the surface element. The outward normal of the radial section satisfies $n\cdot x=r/D$, so the weight in angular coordinates is that curvature sum times $r^m$. Every central section here has positive curvatures: its tangent second fundamental form is the restriction of the body form times the positive reciprocal of the norm of the projection of its outward normal onto $S$. This projection cannot vanish, because the normal has positive inner product with the radial point in $S$.

We use an extension of (2) in the plane variable with strong uniform regularity. Regard $S$ as its orthogonal projection matrix $M_S$ and write $P_x=I-xx^\top$. Extend the spherical Hessian $H=\nabla^2 r(x)$ by zero on the radial direction. On the incidence relation, $a=P_x M_S\nabla r(x)$, $\operatorname{tr}B=\operatorname{tr}(M_S H)$ and $B[a,a]=a^\top H a$, because $V$ is totally geodesic. Substituting these expressions in (2) with an arbitrary real matrix $M$ gives an extension $W_r(M,x)$ smooth in $M$; the denominator is bounded away from zero by $\inf r$. On any fixed box in $M$ and any bounded $C^2$ set with $r$ bounded below, all $M$ derivatives are uniformly bounded and Lipschitz in $r$ for the $C^2$ norm. No derivatives in $x$ beyond the second radial jet are required for these bounds.

## 2. The unweighted transform and the $C^2$ perturbation bound

Let $F g(S)=\int_Vg$ be unweighted. Use the Sobolev scales of the positive rotation Casimir on sphere and Grassmannian (equivalent to the usual Sobolev norms, since the generators span the tangent spaces). The action of rotations intertwines $F$, so sphere harmonics of degree $\ell$ are mapped into the Grassmannian eigenspace of eigenvalue $\ell(\ell+d-2)$. The squared singular value on degree $2j$ is
\[
 \lambda_{2j}=\frac{(1/2)_j((d-k)/2)_j}{((d-1)/2)_j(k/2)_j}
                  \asymp_{d,k}(1+j)^{-m}.                                \tag{3}
\]
Here $(a)_j$ is the rising factorial. To check the formula, sample $S$ uniformly among planes containing a given $x$, then $y$ uniformly in $V$. The random variable $x\cdot y$ has the law of the first coordinate $t$ on the unit sphere in $\mathbb R^k$, so $t^2$ is $\operatorname{Beta}(1/2,(k-1)/2)$. The eigenvalue of $F^*F$ is the expectation of $C_{2j}^{(d-2)/2}(t)/C_{2j}^{(d-2)/2}(1)$, by the zonal harmonic formula. With $\gamma=(d-2)/2$, the numerator is $(-1)^j(\gamma)_j/j!$ times $\vphantom{1}{}_2F_1(-j,j+\gamma;1/2;t^2)$. Averaging cancels the $(1/2)_a$ factors in this terminating sum, so Chu–Vandermonde gives $(-1)^j((d-k)/2)_j/(k/2)_j$ for the averaged hypergeometric factor. Divide by $C_{2j}^{\gamma}(1)=(\gamma)_j(\gamma+1/2)_j/((1/2)_j j!)$. The asymptotic in (3) follows from gamma ratios. Odd harmonics are annihilated.

Consequently for every real $b$, $F:H^b\to H^{b+s}$ is bounded with a two-sided norm comparison on the even subspace. In the special case $k=d-1$, the Grassmannian is also the projective sphere via plane normals; $F$ is onto $H^{b+s}$. Also $F^*:H^s(\operatorname{Gr}(d,k))\to H^{2s}(\mathbb S^{d-1})$ is bounded, by duality with $F:H^{-2s}\to H^{-s}$.

For any two radial functions $r,\tilde r$ in a fixed bounded positive $C^2$ neighborhood, we have
\[
                         \|T_r-T_{\tilde r}\|_{L^2\to H^s}
                                  \le C\|r-\tilde r\|_{C^2}.               \tag{4}
\]
To see this, multiply $W_r(M,x)$ by a smooth matrix-variable cutoff supported inside a box and equal to one on all projection matrices, then periodically extend. The Fourier representation in $M$ gives on the incidence relation
\[
  w_r(S,x)=\sum_{\nu\in\mathbb Z^{d^2}} b_\nu(S)a_{\nu,r}(x),
  \qquad b_\nu(S)=\exp(\mathrm{i}c\,\nu:M_S).
\]
Integration by parts only in $M$ gives, for every integer $N$,
\[
 \|a_{\nu,r}-a_{\nu,\tilde r}\|_\infty
        \le C_N (1+|\nu|)^{-N}\|r-\tilde r\|_{C^2}.
\]
The multiplier norm of $b_\nu$ on $H^s$ grows at most as a fixed power of $1+|\nu|$, by differentiation at integer orders and interpolation. Now apply the unweighted $L^2\to H^s$ bound to $F((a_{\nu,r}-a_{\nu,\tilde r})g)$, multiply by $b_\nu$ and sum at sufficiently large fixed $N$. The same argument sans difference bounds $T_r$ itself. When $r$ is smooth, the coefficients $a_{\nu,r}$ and all their derivatives in $x$ have arbitrarily fast decay in $\nu$. In this case the adjoint of the same series gives $T_r^*:H^s\to H^{2s}$, using the preceding bound for $F^*$ and smooth multiplication on $H^{2s}$. These series bounds hold also for analytic smooth families in a complex parameter, provided $r$ and the square-root denominator are uniformly bounded away from zero in a neighborhood of the real parameter path. For the adjoint use the bilinear transpose, which agrees with the adjoint at real weights.

Let $r_0$ be a point where $\|g\|_2\le C_0\|T_{r_0}g\|_{H^s}$ on even $g$. This is true at constants by (2)–(3). Along the convex combination $r_t=(1-t)r_1+t r_2$, the pointwise fundamental theorem and (2) identify the difference of the data with the integral of $T_{r_t}(r_2-r_1)$. The representation above gives continuity in $H^s$ and hence the same identity there. By (4), this differs from $T_{r_0}(r_2-r_1)$ in $H^s$ norm by at most $C\delta\|r_2-r_1\|_2$ if the pair is in a $C^2$ ball of radius $\delta$ about $r_0$. Choose $\delta$ to absorb this error. This proves (1) near every such point, including a ball.

## 3. Ellipticity of the weighted normal operator

For any real smooth even incidence weight $w(S,x)>0$, the corresponding transform $T$ has elliptic normal operator $N=T^*T$ of order $-m$ on the projective sphere. Here even incidence weight means $w(S,-x)=w(S,x)$; equivalently one may use the even part of the weight on even inputs.

Indeed, for $x,y$ not antipodal or equal, let $\theta$ be their spherical angle. Disintegrating first over $S\ni x$ and then over $y\in S\cap\mathbb S^{d-1}$, the angular density in $\theta$ is proportional to $(\sin\theta)^{k-2}$, compared with $(\sin\theta)^{d-2}$ for ambient spherical area. Conditional on $x,y$, $S$ is uniform among planes containing their span. This gives the exact kernel with respect to ambient area up to a positive normalization constant:
\[
 (\sin\theta)^{k-d}\!
    \int_{S\supset\operatorname{span}(x,y)} w(S,x)w(S,y)\,dS.                \tag{5}
\]
It is smooth off the projective diagonal (including pairs of orthogonal lines). In local spherical normal coordinates $y=\exp_x z$, $n=d-1$, its kernel including the volume density is $|z|^{m-n}A(x,\widehat z,|z|)$ with $A$ smooth to radial zero. This claim follows directly by writing $S=\mathbb R x\oplus U$ with $U$ an $m$-plane in $T_x\mathbb S^{d-1}$ containing $\widehat z$ and integrating over the remaining compact Grassmannian. Such kernels give a pseudodifferential operator of order $-m$, with principal symbol the Fourier transform in $z$ of the degree $m-n$ kernel frozen at radial zero. For clarity, use smooth dyadic annuli at scale $2^{-j}$ in $z$; the Fourier symbol and each $\xi$ derivative of order $b$ are bounded on each annulus by $C_N 2^{-j(m+b)}(1+2^{-j}|\xi|)^{-N}$ by integration by parts. Subtracting the leading radial value gains one power $2^{-j}$, proving the lower-order estimate. In ordinary fixed charts the tangent coordinate change only alters the leading kernel by its linear derivative and gives a remainder with the same extra power. Thus this argument also gives the ordinary local pseudodifferential description without a special theorem about weighted spherical transforms.

The leading frozen kernel is equivalently a constant times the average of flat $m$-dimensional Lebesgue measures on $U\subset T_x\mathbb S^{d-1}$, weighted by $w(\mathbb R x\oplus U,x)^2$. Its Fourier transform is the average of $(2\pi)^m\delta(\xi|_U)$ with the same weight. Away from $\xi=0$ this is a smooth positive function, homogeneous of degree $-m$: the constraint $\xi|_U=0$ is transverse, as one may independently tilt each basis direction of $U$ towards $\xi$. It equals a constant times $|\xi|^{-m}$ times the corresponding average over $U\subset\xi^\perp$. It is bounded below by a positive multiple of $|\xi|^{-m}$, since $w$ has a positive minimum. This proves ellipticity. The ordinary elliptic parametrix on the compact projective manifold therefore gives $N:L^2_{\rm even}\to H^m_{\rm even}$ Fredholm. In particular at every smooth $r$ where $N=T_r^*T_r$ is invertible, the smooth-weight adjoint bound of Section 2 implies
\[
 \|g\|_2\lesssim_r\|Ng\|_{H^m}\lesssim_r\|T_rg\|_{H^s}.
\]
The perturbation argument of Section 2 then applies in a full $C^2$ neighborhood of $r$.

## 4. Density of the local stability neighborhoods

Fix any smooth origin-symmetric positively curved body with radial function $r$. Interpolate its gauge with the Euclidean gauge, so that the radial function of the interpolated body is
\[
 r_t(x)=\big((1-t)/r(x)+t\big)^{-1},\qquad 0\le t\le1.
\]
It remains smooth, positive and even, with positive curvatures. To check the last point, the degree-one gauges have Hessian zero on the radial direction and positive definite on any complement to it. Their convex combination retains the same property; on the smooth level set $p_t=1$ it gives positive second fundamental form. At $t=1$ the body is the unit ball.

The family $N_t=T_{r_t}^*T_{r_t}:L^2_{\rm even}\to H^m_{\rm even}$ is real analytic by the Fourier matrix-variable series and its transpose in Section 2. More explicitly, the rational formula for $r_t$ and the square-root expression in (2) have a uniform holomorphic branch near the compact real segment in $t$ (use the complex-bilinear extension $a\cdot a$ of $|a|^2$), for $x$ and the cutoff's matrix variable ranging over the compact sets in question. Their derivative bounds at every fixed order give convergence of the holomorphic series in each operator norm used above. Multiply on the left by the fixed isomorphism $(I-\Delta)^{m/2}:H^m_{\rm even}\to L^2_{\rm even}$; the family is then holomorphic with values in bounded operators on one space. Each real member is Fredholm by Section 3. The Fredholm property is open, so it holds on a connected complex neighborhood of the real segment, and the index there is zero since $N_1$ is invertible by (3). Analytic Fredholm theory now shows that the noninvertible parameters in that neighborhood are discrete. Thus every smooth positively curved $r$ is arbitrarily close in $C^2$ to smooth profiles with the stability lower bound. Smooth even radial profiles are dense in the even $C^2$ topology, and strictly positive curvature is an open second-jet condition; approximating a given $C^2$ positively curved profile by its smoothed even profiles therefore suffices. The union of the stability neighborhoods obtained above, intersected with the indicated body class, is open and dense, proving the theorem.
