# Equichordal orthogonal shadows force a ball for every \(C^2\) support function

**Theorem.** Let \(K\subset\mathbb R^d\), \(d\ge3\), be a convex body with \(C^2\) support function and \(p\in\operatorname{int}K\). Suppose that in each two-dimensional orthogonal projection of \(K\), all chords through the image of this **same** point \(p\) have equal length. The length may depend on the projection. Then \(K\) is a ball centered at \(p\). No symmetry or initial strict curvature is assumed.

This proves the \(C^2\)-support case of [Aguilar–Arteaga, Ayala–Figueroa, Jerónimo–Castro and Morales–Amaya, Conjecture 4](https://arxiv.org/pdf/2308.02956v2#page=10), posed in [their 2023 first version](https://arxiv.org/abs/2308.02956v1) and retained in February 2026. Their Theorem 7 additionally assumes \(p\) equichordal in \(K\) and strict convexity, and obtains a body of revolution. Here neither of those extra hypotheses is required. Their Remark 3 concerns the simpler common chord-length case across all projections. This does not claim their conjecture for nonsmooth support functions or equichordal centers allowed to vary independently by plane.

## 1. Planar derivatives and opposite support gradients

Translate \(p\) to \(0\) and first take \(d=3\). Write \(h\) for the support of \(K\) on \(S^2\). The support of a plane shadow is the restriction to its great circle. Its radial function \(r(\theta)>0\) has \(r(\theta)+r(\theta+\pi)\) constant. In particular \(r\) is \(C^{1,1}\): \(1/r\) is the support of the polar of the shadow, hence semiconvex in angular coordinates, as a supremum of sinusoids with uniformly bounded second derivatives. Taking a positive reciprocal of this bounded Lipschitz function makes \(r\) semiconcave (by the midpoint inequality, or Taylor expansion of the reciprocal); the opposite-point sum then makes \(r\) semiconvex as well. A \(C^1\) positive radial parametrization has a unique normal, and the \(C^2\) support has a unique support point at every normal. If its normal angle is \(\phi\), its radial angle and length are
\[
  \theta=\phi+\arctan(h'/h),\qquad \mathcal R=\sqrt{h^2+(h')^2}.
\]
The inverse normal map \(\phi=\theta-\arctan(r'/r)\) is Lipschitz. Since the angle maps are inverses and \(\theta'=h(h+h'')/\mathcal R^2\ge0\), it follows that \(h+h''>0\). This proves strict positivity in every shadow, even though it was not assumed.

Let \(f(v)=h(v)\), \(g(v)=h(-v)\). For any orthonormal pair \(v,w\), extend \(h\) homogeneously. The two opposite radial lengths in their plane are \(R_+=\min_s h(v+s w)\) and \(R_-=\min_s h(-v+s w)\). This follows by testing support halfspaces whose inward radial denominator is positive and normalizing that denominator to one. The minima exist and are unique: the homogeneous supports go to infinity as \(|s|\to\infty\), and \(h+h''>0\) makes their second derivatives strictly positive on those affine lines. Write the minimizing parameters \(s_+,s_-\). Rotate \(v,w\) in their plane with \(v'=w\), \(w'=-v\). Differentiating the minima (strict positive second derivative, and derivative zero in the minimizing variable) gives \(R_+'=-s_+R_+\), \(R_-'=s_-R_-\). For example \(\nabla h(v+s_+w)\cdot w=0\) and \(\nabla h(v+s_+w)\cdot v=R_+\). Thus \(s_+R_+=s_-R_-\). The signs of \(s_+\) and \(s_-\) are the signs of \(-df_v(w)\) and \(dg_v(w)\), respectively. Consequently at every point either both spherical gradients vanish or they lie on opposite rays. Locally at a regular point of \(f\), one has \(g=G(f)\) for a \(C^2\) function \(G\) with \(G'<0\), by submersion coordinates.

For a zero support derivative at a given normal, write \(H>0,A,B\) for the support value, second derivative and third Taylor coefficient in derivative convention (coefficient of \(\phi^3\) is \(B/6\)). The value of the second radial derivative there is \(HA/(H+A)\), and the third, if its Taylor data exist, is \(H^3 B/(H+A)^3\). These identities follow by expanding \(\theta=\phi+\arctan(h'/h)\) and \(\mathcal R=\sqrt{h^2+(h')^2}\) with \(\phi=0\) at that normal. We only use Peano expansions with the corresponding expansion of \(h'\); no global third derivative will be needed.

## 2. A nonconstant support gives an annulus of latitude circles

At a regular point let \(T\) be a unit tangent to the level of \(f\) and put \(A=\nabla^2 f(T,T)\) (independent of its sign). Along the great circle tangent to this level, both support first derivatives vanish at the point, and the two second derivatives are \(A,G'A\). The radial sum identity is therefore
\[
  \frac{f A}{f+A}+\frac{g G'A}{g+G'A}=0.
\]
If \(A\ne0\), this gives \(A=-fg(1+G')/[G'(f+g)]\); in particular \(G'\ne-1\). On a regular patch where \(A\ne0\) the displayed expression makes \(A\) a \(C^1\) function of the level value \(f\).

The third Taylor coefficient along the same great circle exists already under \(C^2\). Set \(N=\nabla f/|\nabla f|\) near the point. In the moving frame \(T,N\), the normal component of the great-circle unit velocity at angle \(\phi\) is \((A/|\nabla f|)\phi+o(\phi)\), with values in the coefficient taken at the initial point. This follows by dividing the derivative of \(f\) along the great circle by \(|\nabla f|\). Along it \(f(\phi)-f(0)=O(\phi^2)\), so the level-tangent Hessian \(A(f(\phi))=A(f(0))+O(\phi^2)\). Expanding the quadratic Hessian in the moving frame now gives
\[
  B=\frac{2A}{|\nabla f|}\nabla^2 f(T,N)
\]
as the derivative at zero of the great-circle second derivative, hence its third Taylor coefficient in derivative convention. For \(g=G(f)\), the corresponding coefficient is \(G'B\), since the nonlinear remainder of \(G\) costs \(O(\phi^4)\). The third radial sum identity and the second one give
\[
 B\left[\left(\frac{f}{f+A}\right)^3+G'\left(\frac{g}{g+G'A}\right)^3\right]=0,
 \qquad
 \frac{f}{f+A}=-G'\frac{g}{g+G'A}.
\]
The bracket is nonzero because \(G'<0\) and \(G'\ne-1\). Thus \(\nabla^2 f(T,N)=0\).

It follows that \(|\nabla f|\) is constant along each local level curve, and \(\nabla_N N=0\). The level curve has constant nonzero geodesic curvature of magnitude \(|A|/|\nabla f|\), so is a small-circle arc. Indeed its position and conormal yield a constant axis vector via the spherical Frenet formula; if its signed curvature is \(k\) and conormal \(N\), this vector is \(k v+N\). The normal integral curves are great circles because \(\nabla_N N=0\). Since the speed \(|\nabla f|\) depends locally only on \(f\), neighboring level arcs are reached at the same normal distance and are parallel circles with the same axis. This shows that locally \(f\), and also \(g\), depend only on \(t=a\cdot v\) for one axis \(a\in S^2\).

If \(f\) is nonconstant, the open set \(U=\{v:\nabla f(v)\ne0,\ A(v)\ne0\}\) is nonempty. Otherwise choose two distinct regular values in the open range by Sard's theorem. Each nonempty regular level is a compact one-manifold with geodesic curvature zero and hence consists of whole great circles, which cannot occur for two disjoint levels. On any connected component of \(U\) the local axes agree as unoriented lines on overlaps: if two nonparallel axes worked on an open patch, their tangent projections would be collinear there by the nonzero gradient, placing the patch in a great circle. Orient the common axis so \(t>0\) throughout that component; \(t\) never vanishes there because \(A=-t\, df/dt\). Each latitude met by the component lies entirely in it: along a connected piece of that latitude \(|\nabla f|=|df/dt|\sqrt{1-t^2}\) and \(A=-t\,df/dt\) are locally constant and nonzero. Any endpoint of that piece still has nonzero gradient and tangent Hessian by continuity, so belongs to the same component. The component is therefore an annulus of full latitudes, \(t\in(t_0,t_1)\subset(0,1)\). On it write \(F(t)=f(v)\), \(J(t)=g(v)\).

## 3. An ODE transports the annulus to the equator

For every \(t\) in this interval, take the meridian of the projection plane tangent to the latitude at \(v\). On opposite nearby normal arcs its support profiles are \(F(t\cos\phi)\) and \(J(t\cos\phi)\), where the radial angle origins are \(v\) and \(-v\). The second radial sum identity gives, with primes now differentiating \(t\),
\[
 \lambda=\frac{F'}{1-tF'/F}=-\frac{J'}{1-tJ'/J}.
\]
The denominators are positive by §1, and \(\lambda\ne0\) on the component. We use the fourth radial Taylor coefficient at these two stationary normals. For support data \(H(1+\tfrac a2\phi^2+\tfrac b{24}\phi^4+o(\phi^4))\) and the corresponding first-derivative expansion, the fourth radial coefficient in derivative convention is \(H(b+6a^3+5a^4)/(1+a)^4\). Indeed \(\theta=(1+a)\phi+(b/6-a^2/2-a^3/3)\phi^3+o(\phi^3)\); substituting its inverse in \(\sqrt{h^2+(h')^2}\) gives the formula. For \(h(\phi)=F(t\cos\phi)\), these expansions need only \(F\in C^2\): \(a=-tF'/F\), \(b=(tF'+3t^2F'')/F\) since the change of argument is \(O(\phi^2)\), and the chain rule gives the derivative expansion through degree three.

Put \(x=t\lambda/F\), \(y=-t\lambda/J\). The second identity gives \(1-tF'/F=(1+x)^{-1}\), \(1-tJ'/J=(1+y)^{-1}\). Differentiating it gives \(F''=\lambda'/(1+x)^2-\lambda^2/[F(1+x)^3]\), \(J''=-\lambda'/(1+y)^2-\lambda^2/[J(1+y)^3]\). Substituting these into the two fourth coefficients simplifies their sum to
\[
 3t^2\lambda'\big[(1+x)^2-(1+y)^2\big]-6(Fx^3+Jy^3)=0 .
\]
For example the \(F\) contribution apart from \(3t^2\lambda'(1+x)^2\) is \(F(x-6x^3)\), and \(Fx+Jy=0\). Since \(t>0\) and \(\lambda\ne0\), cancellation yields the smooth system
\[
 F'=\frac{\lambda F}{F+t\lambda},\qquad
 J'=-\frac{\lambda J}{J-t\lambda},\qquad
 \lambda'=\frac{2\lambda^2(1/F-1/J)}
                    {2+t\lambda(1/F-1/J)}. \tag{1}
\]
The last denominator is \((1+x)+(1+y)>0\). At the lower endpoint \(t_0\ge0\), the profiles and derivatives extend continuously by restricting the original \(C^2\) support to a fixed meridian, so all denominators stay nonzero by §1. If \(\lambda(t_0)=0\), local uniqueness for (1) would make \(\lambda=0\) near that endpoint, a contradiction. If \(t_0>0\) and \(\lambda(t_0)\ne0\), the gradient and \(A=-tF'\) at the endpoint latitude remain nonzero, extending the component, also impossible. Therefore \(t_0=0\) and \(\lambda(0)\ne0\).

At the equator \(F(0)=J(0)\) because \(F\) is constant along the limiting whole latitude and \(J\) uses antipodal values. The union of the annulus near \(t=0\) and its antipode gives an equatorial belt with a single axial support profile \(S(t)=F(t)\) for \(t\ge0\) and \(S(t)=J(-t)\) for \(t\le0\). This profile is smooth near zero: system (1) extends across zero, and it is invariant under \(t\mapsto-t\), \(F\leftrightarrow J\), \(\lambda\mapsto\lambda\) (value at reflected argument). The reflected initial data agree and uniqueness yields precisely this continuation, with \(\lambda\) even.

## 4. Incompatible equatorial jets

Rescale by \(S(0)\), and reverse the axial orientation if necessary, so \(S(0)=1\) and \(\lambda(0)=S'(0)=\eta>0\). Equation (1) gives \(\lambda'(0)=0\), \(\lambda''(0)=-2\eta^3\), and \(\lambda(t)=\eta-\eta^3 t^2+O(t^4)\) by evenness. Inserting in \(S'=\lambda/(1+t\lambda/S)\) gives
\[
 S(t)=1+\eta t-\tfrac12\eta^2t^2+\tfrac13\eta^3t^3-\tfrac58\eta^4t^4+O(t^5). \tag{2}
\]
For a small tilt \(b>0\), choose a plane with \(|\operatorname{proj}_H a|=b\). Its whole normal circle lies in the belt and its support has the form \(h_b(\phi)=S(b\cos\phi)\). Reflecting in its projected axial line sends \(\theta\mapsto-\theta\), so the antipodal radial sum means \(r_b(\pi/2+s)+r_b(\pi/2-s)\) is constant. In particular \(r_b''(\pi/2)=0\).

At the normal of the radial point on the positive perpendicular axis, put \(t=b\cos\phi\). The first Cartesian coordinate of \(h_b(\phi)(\cos\phi,\sin\phi)+h_b'(\phi)(-\sin\phi,\cos\phi)\) vanishes there, giving
\[
         t(S-tS')+b^2S'=0.
\]
The implicit function theorem with parameter \(b^2\) gives \(t=-\eta b^2+o(b^2)\); these \(t\)'s cover a whole interval just below zero. In particular \(h_b'^2=(b^2-t^2)(S')^2=-tSS'\) and \(h_b''=(b^2-t^2)S''-tS'\) at that normal. In general \(r'(\theta)=\mathcal R h'/h\) and \(d\theta/d\phi=h(h+h'')/\mathcal R^2\). Differentiating gives \(r''=0\) exactly when \(h h''(h^2+2h'^2)=h'^4\). Thus \(S\) satisfies on the one-sided interval
\[
                S''=-\frac{(S')^2(S-tS')}{S(S-2tS')}. \tag{3}
\]
Using \(S=1+\eta t-\eta^2 t^2/2+\eta^3t^3/3+O(t^4)\), the right side is \(-\eta^2+2\eta^3 t-\tfrac72\eta^4t^2+O(t^3)\). It forces the fourth Taylor coefficient to be \(-7\eta^4/24\), in contradiction to (2) when \(\eta\ne0\).

This rules out the annulus, hence \(f=h\) is constant. In higher dimensions each three-dimensional orthogonal projection has \(C^2\) support and inherits the same projected-center property by projection onto its planes. The three-dimensional conclusion on every such subspace makes the original support constant (any two unit directions lie in some three-dimensional subspace), proving the theorem.