# Sharp real and complex subspace volume products on both sides of p=2

## Statement and scope

For each fixed n and each field \(\mathbb F=\mathbb R,\mathbb C\), there is \(\epsilon_n>0\) such that, if \(0<|p-2|<\epsilon_n\), the ball \(K\) of every n-dimensional linear isometric subspace of \(L_p(\mathbb F)\) satisfies
\[
 |K|\,|K^\circ|\ \ge\ |B_{p,\mathbb F}^n|\,|B_{q,\mathbb F}^n|,\qquad q=p/(p-1).
 \tag{1}
\]
Equality holds exactly for \(\mathbb F\)-linear images of \(B_{p,\mathbb F}^n\). In the complex case volumes and polarity use \(\mathbb C^n\) as \(\mathbb R^{2n}\) with the real part of its Hermitian pairing. This uses complex-linear embeddings; it is not a claim about arbitrary real subspaces of complex \(L_p\).

Here is a quantitative refinement uniform over the laws of directions and as \(p\to2\) at fixed dimension. Put the space in Lewis position, namely
\[
 F_{p,\mu}(x)=\|x\|_K^p=\int|\langle x,u\rangle|^p\,d\mu(u),\qquad \int uu^*\,d\mu(u)=I .
\]
Regard \(\mu\) as a measure of mass n on the unit directions modulo sign or phase. Write \(s=s(u,v)=|\langle u,v\rangle|\), and
\[
 D(\mu)=\iint s^2(1-s^2)\,d\mu(u)d\mu(v).
\]
Then the difference of the two products in (1), divided by the squared Euclidean ball volume, is
\[
 (p-2)^2\,\frac18\iint[H_{\mathbb F}(1)s^2-H_{\mathbb F}(s)]\,d\mu(u)d\mu(v)
       +O_n(|p-2|^3D(\mu)).
 \tag{2}
\]
The kernel \(H_{\mathbb F}\) is the explicit nonnegative Hermite series in §3. The quadratic-coefficient integral is comparable to \(D(\mu)\), itself comparable to squared 2-Wasserstein transport to the class of orthonormal crosses (use the distance \(\min_{|z|=1}|u-zv|\) on directions). Consequently the volume-product deficit is comparable to \((p-2)^2D(\mu)\), with positive constants independent of p sufficiently close to 2. At \(p=2\) every represented norm is Euclidean, so no rigidity of its representing measure is claimed.

**Priority and relation to the original question.** The actual [2010 AIM Problem 12](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=2) asks about real spaces for \(1<p<2\); Kiwi R192 gives that full interval by stable random determinants. The non-stable \(p>2\) extension at fixed dimension and the complex result are the new directions here, not a second answer to the same AIM range. [Lutwak–Yang–Zhang, Theorems 1–2 and (2.7)](https://math.nyu.edu/~yangd/papers/lp_subspaces.pdf#page=5) give opposite-direction sharp inequalities for the two separate volumes, and already use the isotropic determinant sampling law that appears below. [Campi–Gronchi, Theorems 4.3–4.4](https://www3.diism.unisi.it/~campi/files/lavori/Schneiderdef2.pdf#page=9) compare mixed functionals involving \(Z_1\) and \(Z_p\), not their quotient \(|Z_p||Z_p^\circ|\). [Karasev, Theorem 4.2](https://arxiv.org/pdf/1902.08971#page=9) proves the ordinary Mahler bound for the codimension-one case, not the sharp p-dependent bound. A targeted search for the near-2 product inequality found no direct match. No uniform-in-n interval or claim about the full \(p>2\) range appears here.

## 1. Lewis position and the squared defect

An arbitrary subspace has a directional measure by representing the coordinate map pointwise and absorbing the pth power of the vector's length into the measure. Conjugation of the vector, depending on pairing convention, does not change this construction. It has spanning support. To get Lewis position directly, minimize \(\int(u^*Au)^{p/2}\,d\mu(u)\) over positive self-adjoint A with \(\det_{\mathbb F} A=1\) (use the original, not yet isotropic, measure). A top eigenvector and the positive minimum of \(F_{p,\mu}\) on the sphere show coercivity of the top eigenvalue; the determinant bounds the bottom eigenvalue away from zero on sublevel sets. Differentiating gives \(\int (u^*Au)^{p/2-1}uu^*\,d\mu=cA^{-1}\). Apply \(A^{1/2}\) to the directions, putting their pth powers of length into the new mass, then rescale all directions before taking their lengths to make the covariance I. These are allowed linear changes, and polarity changes by the inverse transpose as a real map. Thus the product is unchanged.

Assume \(n\ge2\) from now on; \(n=1\) is immediate. The probability law
\[
 \frac{|\det_{\mathbb F}[v_1,\ldots,v_n]|^2}{n!}\prod_{i=1}^n d\mu(v_i)
 \tag{3}
\]
has one- and two-coordinate marginals \(d\mu/n\) and \((1-s^2)d\mu\,d\mu/[n(n-1)]\). Indeed, with the first k unit vectors held fixed, integrating the squared determinant over the other vectors yields \((n-k)!\) times the squared length of their k-wedge. To see it, project the remaining independent columns to an orthonormal complement of the first k-span and expand the remaining determinant against its conjugate, using covariance I on that complement; dependent fixed columns give zero on both sides.

With \(b(v)=\int s(u,v)^2(1-s(u,v)^2)d\mu(u)\), the expectation under (3) of \(\sum_i b(v_i)+\sum_{i\ne j}|\langle v_i,v_j\rangle|^2\) is \(2D(\mu)\). Choose a nonsingular realization with this sum at most \(2D(\mu)\). Its unitary/orthogonal polar factor, with columns \(e_i\), satisfies
\[
 \sum_i|v_i-e_i|^2\le\|[v_i]^*[v_i]-I\|_{\rm Frob}^2\le 2D(\mu)
\]
by \((a-1)^2\le(a^2-1)^2\) for each singular value \(a\ge0\). The function \(s\sqrt{1-s^2}=|\langle u,v\rangle|\|u\wedge v\|\) is 2-Lipschitz in either unit vector. Its square and this frame therefore give
\[
 \delta:=\int(1-\max_i|\langle u,e_i\rangle|^2)\,d\mu(u)
 \le\int\sum_i|\langle u,e_i\rangle|^2(1-|\langle u,e_i\rangle|^2)\,d\mu(u)
 \le C_n D(\mu).
 \tag{4}
\]
Assign directions to a nearest axis (ties by index), with cell masses \(m_i\). Isotropy implies
\[
 m_i-1=\int_{\mathrm{cell}\ i}(1-|\langle u,e_i\rangle|^2)d\mu
       -\int_{\mathrm{outside}\ i}|\langle u,e_i\rangle|^2d\mu .
\]
In particular \(\sum_i|m_i-1|\le2\delta\). Transporting within cells to the axes costs at most \(2\delta\) in squared distance, and rerouting the excess mass from some cells to the deficient axes costs \(O(\delta)\). Conversely take any coupling to a cross and take two copies of that coupling. The Lipschitz bound on \(s\sqrt{1-s^2}\), which vanishes for two cross axes, gives \(D(\mu)\le C_n\) times the coupling's squared cost. These arguments prove the stated comparability (with probability measures \(\mu/n\), or equivalently equal masses n). Independently, \(D=0\) forces any two support lines equal or orthogonal by positivity and continuity, and isotropy places mass one on each of n orthogonal lines.

## 2. The spherical second variation

Let \(d=\dim_{\mathbb R}\mathbb F\), \(m=dn\), and \(\kappa_m\) be the Euclidean unit m-ball volume. On the real sphere write \(\mathbb E_S\) for normalized area, and set
\[
 h_{p,\mu}=F_{p,\mu}^{1/p}=h_{K^\circ},\qquad
 \mathcal M(p,\mu)=|K^\circ||K|/\kappa_m^2,\qquad
 f_\mu(x)=\int|\langle x,u\rangle|^2\log|\langle x,u\rangle|\,d\mu(u).
\]
By isotropy \(F_{2,\mu}=1\) on the sphere and \(\partial_p h|_{p=2}=f_\mu/2\). For any variation \(h=1+t g+t^2 a+o(t^2)\), the expansion of the normalized volume product is
\[
 1-\frac{m t^2}{2}\big[\mathbb E_S|\nabla_S g|^2-2m\operatorname{Var}_S(g)\big]+o(t^2).
 \tag{5}
\]
Indeed the second variation of the support-side volume at 1 on the direction g is \(\int g(\Delta_Sg+(m-1)g)\,dS\), while the polar volume is \(\frac1m\int h^{-m}\,dS\). Multiply their expansions; the a terms cancel and the product of first variations gives the square of the mean. This gives (5) with no linear term. These differentiations for the present, possibly singular directional measure are justified in §4.

## 3. Gaussian lifting and a positive Hermite kernel

Let \(G\) be a standard Gaussian in the real Euclidean space \(\mathbb F^n\) (variance 1 in every real coordinate). Put \(F_\mu^G(G)=\int|\langle G,u\rangle|^2\log|\langle G,u\rangle|\,d\mu(u)\). Write \(G=R\theta\). Isotropy gives
\[
 F_\mu^G(G)=R^2 (f_\mu(\theta)-\mathbb E_S f_\mu)+R^2(\log R+\mathbb E_S f_\mu).
\]
The mean \(\mathbb E_S f_\mu\) depends only on n and the field, since \(\mu\) has mass n and the sphere is orthogonal/unitary invariant. The two displayed terms have zero cross term both in covariance and in the Gaussian Dirichlet form (average the angular term radially). Using \(\mathbb E R^2=m\), \(\mathbb E R^4=m(m+2)\), it follows that
\[
 \mathbb E|\nabla F_\mu^G|^2-2\operatorname{Var}F_\mu^G
 =m\big[\mathbb E_S|\nabla_S f_\mu|^2-2m\operatorname{Var}_S(f_\mu)\big]+C_{m,d},
 \tag{6}
\]
where the constant is independent of \(\mu\).

For \(z\in\mathbb R^d\), take \(f(z)=|z|^2\log|z|\), and write \(a_k\) for the squared L² norm of its orthogonal projection to total Hermite degree k for the standard Gaussian on \(\mathbb R^d\). Odd degrees vanish, the constant drops from covariance, and \(k=2\) drops from the difference (6). The Gaussian Hermite covariance and gradient identities give
\[
 \mathbb E|\nabla F_\mu^G|^2-2\operatorname{Var}F_\mu^G
 =\iint H_{\mathbb F}(s(u,v))\,d\mu(u)d\mu(v),\qquad
 H_{\mathbb F}(s)=\sum_{k\ge4,\ k\ {\rm even}}(k-2)a_k s^k .
 \tag{7}
\]
For clarity, \(\langle G,u\rangle,\langle G,v\rangle\) have, after multiplying one by a sign/phase, standard real d-dimensional Gaussian margins and cross covariance \(s I_d\). For each Hermite-chaos degree k, the conditional expectation from one margin to the other multiplies by \(s^k\), as follows by expanding the exponential Hermite generating function. For the gradient identity, the real ambient Ornstein–Uhlenbeck operator acts by k on degree k, including the pullback of a degree-k chaos by an orthogonal coordinate projection. Integration by parts gives the gradient pairing. The identities pass to the indicated function by Gaussian Sobolev approximation, because f and its first two weak derivatives are in Gaussian L² (the second has at most a logarithmic singularity at zero). In particular \(\sum k(k-1)a_k<\infty\).

The fourth chaos is nonzero. The radial polynomial
\[
 P_4(z)=|z|^4-2(d+2)|z|^2+d(d+2)
\]
lies in degree four and \(\mathbb E f P_4=2d\). For the latter, let \(M(b)=\mathbb E |z|^b\); \(M(b+2)=(b+d)M(b)\) shows \(\mathbb E|z|^bP_4(z)=M(b)b(b-2)\), then differentiate at b=2. Thus for \(0\le s\le1\),
\[
 2a_4\,s^2(1-s^2)\le H_{\mathbb F}(1)s^2-H_{\mathbb F}(s)\le C_d s^2(1-s^2);
\]
the upper bound uses \(1-s^{k-2}\le(k/2-1)(1-s^2)\). Isotropy yields \(\iint s^2=n\), and for a cross \(\nu\) the energy (7) is \(nH_{\mathbb F}(1)\). Subtracting (5) for \(\nu\) from (5) for \(\mu\), and using \(g=f_\mu/2\) and (6)–(7), proves exactly the quadratic coefficient in (2), including its sign and the factor \(1/8\).

## 4. The uniform relative cubic remainder

The needed estimate is
\[
 \big|\partial_p^3\mathcal M(p,\mu)-\partial_p^3\mathcal M(p,\nu)\big|
 \le C_n D(\mu)
 \tag{8}
\]
for the cross \(\nu\) obtained in §1 and p in a fixed small interval containing 2. An absolute bound on each derivative would not suffice. The following analytic details show (8) even as \(D\downarrow0\).

Fix \(r=8(m+1)\), and a closed interval \(J\) around 2 contained in \(p>2-1/(2r)\). For \(0\le j\le3\), the p-derivatives of the directional power are \(k_{p,j}(u,x)=|\langle u,x\rangle|^p(\log|\langle u,x\rangle|)^j\), with continuous zero value at a zero pairing. Their spatial derivatives of order at most 2 have an upper bound \(C\,[1+|\langle u,x\rangle|^{p-2}(1+|\log|\langle u,x\rangle||^3)]\) in the sense relevant for a.e. derivatives and the L^r norm. The same bound holds for differentiation twice in u without spatial derivatives or once each in x and u. All these L^r bounds on the sphere are uniform for \(p\in J\) and unit u: near zero the modulus of the projected coordinate has density bounded by \(C_{m,d}\,s^{d-1}\), except when the projection is all of the ambient space, in which case there is no zero band. The chosen exponent has \(r(p-2)>-1/2\). These same estimates give continuity in p, and first u differences into \(W^{1,r}(S^{m-1})\) bounded by \(C|u-v|\), using a shortest spherical arc and integrating the mixed derivative. The map \(u\mapsto k_{p,j}(u,\cdot)\) into L^r has a first differential with bounded quadratic Taylor remainder along arcs by the second derivative estimate. One rigorous weak-derivative justification is to replace \(|z|\) by \((|z|^2+\eta^2)^{1/2}\) in these scalar kernels, differentiate the regularized functions, and use the same integrable bound and convergence as \(\eta\downarrow0\). These assertions apply to both \(d=1\) and \(d=2\); no fourth spatial derivative or pointwise bound on a second derivative is used.

For \(\mu_t=\nu+t(\mu-\nu)\), \(0\le t\le1\), put \(F=F_{p,\mu_t}\), \(h=F^{1/p}\), and \(\dot F=\int k_{p,0}(u,\cdot)d(\mu-\nu)(u)\). Isotropy gives a uniform positive lower bound on F (use the power-mean inequality with mass n when \(p\ge2\), and \(|z|^p\ge |z|^2\) on \([0,1]\) when \(p\le2\)). For \(0\le j\le3\), the \(\partial_p^j F\) have bounded \(W^{2,r}\) norms and bounded value and first derivatives, hence the same is true of \(\partial_p^j h\). If \(B=\max_{j\le3}\|\partial_p^j\dot F\|_{W^{1,r}}\), the product and chain rules show \(\|\partial_p^j h_t\|_{W^{1,r}}\le C B\) and \(\|\partial_p^j h_{tt}\|_{L^{r/2}}\le C B^2\), uniformly in t and p: \(h_t=(1/p)F^{1/p-1}\dot F\), \(h_{tt}=(1/p)(1/p-1)F^{1/p-2}\dot F^2\). The identical elementary estimates for the polar-volume integrand \(h^{-m}\) need no spatial derivatives.

Set \(Q_h=D_S^2h+hI\), of size \(m-1\). The support-side volume is \(V(h)=\frac1m\int h\det Q_h\,dS\). Its first t derivative is \(\int h_t\det Q_h\), and its second is
\[
 V_{tt}=\int h_{tt}\det Q_h
       +\int h_t^2\operatorname{tr}(\operatorname{cof}Q_h)
       -\int (\operatorname{cof}Q_h)(\nabla_S h_t,\nabla_S h_t)\,dS .
 \tag{9}
\]
For smooth functions this is the support-volume variation and one integration by parts; the cofactor is divergence-free on the sphere since the tensor \(D_S^2h+hI\) is Codazzi. Equivalently, the first variation follows by twice integrating by parts the determinant derivative in the volume formula, using \(\operatorname{tr}((\operatorname{cof}Q_h)Q_h)=(m-1)\det Q_h\). For our functions approximate each directional measure by smooth rotational averages. Such averaging preserves isotropy and phases, yields smooth supports, and converges in \(W^{2,r}\) for h and its p-derivatives by the strong continuity of rotations on each fixed \(W^{2,r}\) kernel and a dominated integral; it works also with the signed measure \(\mu-\nu\) for the t derivatives. The identities and p derivatives through order 3 thus pass by Hölder. Alternatively the volume expression is polynomial in \(h,D_S^2h\), a continuous polynomial on \(W^{2,r}\) for this r. The cofactor/determinant degrees are at most \(m-1\), so the stated high r more than covers every product in (9) with up to three p derivatives, even with two \(W^{1,r}\) factors. It follows using also the polar volume formula that
\[
 \big|\partial_p^3\partial_t^2\mathcal M(p,\mu_t)\big|\le C B^2 .
 \tag{10}
\]
To bound B, replace each u on its cell by its signed/phased nearest axis and use the \(W^{1,r}\) directional Lipschitz estimate. The integrated distance is \(O_n(\sqrt{\delta})\) by Cauchy–Schwarz. The remaining axis mass error is \(O(\delta)\) by §1. Thus \(B^2\le C_n D(\mu)\), since \(\delta\) is bounded by n.

Finally, at \(t=0\), the first measure derivative of \(\partial_p^3\mathcal M\) has the form \(\int W_p(u)d(\mu-\nu)(u)\). This follows by the first variation and linearity in \(\dot F\): \(W_p(u)\) is a finite sum of integrals of \(k_{p,j}(u,x)\) against bounded-in-\(L^{r/(m-1)}\) densities independent of u, obtained from \(F_{p,\nu}\), the support determinant, and the polar integrand and their p derivatives. Consequently it has a uniform quadratic Taylor remainder in direction u, by the \(L^r\) directional second-derivative bound. It is invariant under coordinate signed/phase rotations and permutations, since the base measure \(\nu\) is the cross. Its first derivative on the sphere vanishes at each axis representative: reflections of the other coordinates kill transverse derivatives, and in the complex case phase invariance kills the remaining phase tangent. Its values are equal on all the axes. Thus
\[
 \left|\int W_p\,d(\mu-\nu)\right|
 =\left|\sum_i\int_{\mathrm{cell}\ i}(W_p(u)-W_p(e_i))d\mu(u)\right|
 \le C\delta .
\]
This plus (10) integrated along \(t\in[0,1]\) proves (8). No regularity of \(\mu\) or smallness relative to the p-window was used.

Apply Taylor in p to \(\mathcal M(p,\mu)-\mathcal M(p,\nu)\) about 2, using (8) on the whole intervening segment. The constant and first derivative are zero, and §3 gives the second coefficient, proving (2). Shrink the fixed window so that the remainder is at most half the quadratic lower bound. The cross gives exactly \(K=B_{p,\mathbb F}^n\), whose polar is \(B_{q,\mathbb F}^n\) by Hölder, with equality only if \(D(\mu)=0\) at \(p\ne2\). This proves (1), its rigidity, and the uniform comparison of the deficits.