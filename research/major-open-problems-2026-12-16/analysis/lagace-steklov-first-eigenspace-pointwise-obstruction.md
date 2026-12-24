# A simultaneous first Steklov-eigenfunction bound fails on surfaces

The [April 2020 Sharp Eigenvalue Estimates problem list, Open Problem 10, printed p.3](https://publish.illinois.edu/eigenvalues2020/files/2020/04/Open-problems.pdf#page=3), proposed by Jean Lagacé, asks for a point where every first positive Steklov eigenfunction of boundary \(L^2\)-norm one has absolute value below \(2^{-1/2}\), or some other constant. The question also mentions \(d^{-1/2}\) in dimension \(d\).

For a compact connected smooth Riemannian manifold with boundary, let \(E_1\) be the real eigenspace for the first **positive** Steklov eigenvalue, and write
\[
 B(M)=\min_{x\in M}\sup\{|u(x)|:u\in E_1,\ \|u\|_{L^2(dS/|\partial M|)}=1\}.
\]
This definition uses boundary probability measure, so it is invariant under a constant rescaling of the metric and matches the question’s \(L^2\)-norm on examples rescaled to \(|\partial M|=1\). All lower bounds below are on the closed manifold, so also hold at every interior point.

**Theorem.** For each odd prime \(p\) there are smooth compact connected orientable Riemannian surfaces \(M_p(L)\) with
\[
 \dim E_1(M_p(L))=p-1,\qquad
 B(M_p(L))=\sqrt{p/2-1}+O_p(L^{-1/2})\quad(L\longrightarrow\infty).
 \tag{1}
\]
Consequently no finite universal constant works on all smooth compact surfaces, even with unit boundary length. This conclusion also holds in any manifold dimension \(d\ge2\) with unit boundary volume. Among bounded smooth Euclidean domains in \(\mathbb R^d\), thin round shells already violate the proposed \(d^{-1/2}\): their \(B\) tends to \(\sqrt d\). On the other hand, every smooth planar domain has an interior point where the simultaneous bound is strictly below \(\sqrt3\) (normalized boundary measure); no unbounded planar conclusion is asserted.

The representation idea of using the affine group over \(\mathbb F_p\) for large first Steklov multiplicity is due to [Samuel Audet-Beaumont, *Constructing surfaces with first Steklov eigenvalue of arbitrarily large multiplicity*, Thm. 1.2 and §§3,5](https://arxiv.org/pdf/2412.07692#page=2), following Burger–Colbois for the Laplacian. That theorem does not give a lower bound on the norm of point evaluation across the surface. Here the complete graph with long cylinders and a uniform pointwise comparison determine that norm even in the middle of every neck.

## 1. A surface with exact simultaneous symmetry

Fix \(p\). Take a smooth planar room \(R\): a round disk with \(p-1\) identical small disjoint disks removed, centered on a concentric regular \((p-1)\)-gon. Give \(R\) a \(C_{p-1}\)-invariant metric equal to a flat product in small collars of all boundary components. This can be done by replacing the Euclidean metric in mutually disjoint polar collars by \(dt^2+r_{\rm port}^2\,d\theta^2\) near the indicated boundary (and its outer analogue), with a smooth positive interpolation. Denote its outer boundary length by \(b\) and its port circumference by \(a\). Choose a primitive root \(\omega\) of \(\mathbb F_p^*\), and label port \(j\) by \(\omega^j\), with parametrization \(\psi_{\omega^j}\) obtained by applying the \(2\pi j/(p-1)\) rotation to one fixed arclength parametrization \(\psi_1\). Thus multiplying port labels by any \(c\in\mathbb F_p^*\) is realized by a rotation which preserves the marked angular coordinate.

Use a copy \(R_x\) for each \(x\in\mathbb F_p\). For every unordered pair \(\{x,y\}\), join the port \(y-x\) of \(R_x\) to the port \(x-y\) of \(R_y\) by the length-\(L\) product cylinder of circumference \(a\). To be explicit, choose an order \(x<y\) for this attachment, identify \((0,\theta)\) with \(\psi_{y-x}(\theta)\) and \((L,\theta)\) with \(\psi_{x-y}(-\theta)\), choosing the port orientation so that both oriented gluings are compatible. The fixed product collars give a smooth metric. The only external boundary is the union of the \(p\) outer room circles, with total length \(pb\).

Every affine map \(x\mapsto cx+d\) acts isometrically, rotating the ports in each room by multiplication by \(c\). Extend to each cylinder by preserving both cylinder coordinates if the endpoint order is preserved, and by \((s,\theta)\mapsto(L-s,-\theta)\) if it is reversed. These formulas agree with both marked port charts and compose according to the endpoint permutations. In particular this is a genuine action of \(\mathrm{AGL}(1,p)\), 2-transitive on rooms, not merely graph symmetry.

## 2. The low eigenspace is exactly the standard representation

Write \(\|u\|_\partial\) for the norm with the boundary probability measure and \(c_x(u)=|R|^{-1}\int_{R_x}u\). Given arbitrary \(c\in\mathbb R^p\), take \(u=c_x\) on room \(x\) and linearly interpolate on every cylinder. These are valid \(H^1\) trials, with trace norm squared \(p^{-1}\sum c_x^2\) and Dirichlet energy
\[
 \frac{a}{L}\sum_{x<y}(c_x-c_y)^2\le \frac{ap}{L}\sum_x c_x^2 .
\]
The Steklov quotient is Dirichlet energy divided by \(pb\|u\|_\partial^2\). By the min–max principle, counting \(\sigma_0=0\), at least \(p\) eigenvalues are at most \(ap/(bL)\). Let \(V_L\) be the span of *all* eigenfunctions below or at that bound. The Poincaré and trace estimates on the fixed room give, for \(u\in V_L\),
\[
 \left\|u|_{\partial M}-Jc(u)\right\|_\partial
 \le C_p \|\nabla u\|_{L^2(M)}
 \le C'_p L^{-1/2}\|u\|_\partial ,
 \tag{2}
\]
where \(Jc\) equals \(c_x\) on the outer circle of \(R_x\). The last inequality holds for every vector in the low space by orthogonality of eigenfunctions in the boundary inner product and the energy identity. It follows that \(u\mapsto c(u)\) is injective for large \(L\). Hence \(\dim V_L=p\) and averages are an equivariant isomorphism onto the permutation representation.

The permutation representation is the constants plus an irreducible real \(\mathbf 1^\perp\): every equivariant matrix has constant diagonal and constant off-diagonal by 2-transitivity, so an invariant orthogonal projection on \(\mathbf 1^\perp\), extended by zero on constants, is scalar there. The nonconstant spectral subspace therefore consists of a single eigenspace of dimension \(p-1\), necessarily \(E_1\). Its averages run through \(\sum c_x=0\) (the trivial summation functional vanishes on this irreducible nontrivial representation). Uniformly there,
\[
 \|u\|_\partial=(1+O_p(L^{-1/2}))\bigl(p^{-1}\sum c_x^2\bigr)^{1/2}.
 \tag{3}
\]

## 3. Uniform comparison at the point of evaluation

For \(\|u\|_\partial=1\) in \(E_1\), its energy is \(O_p(L^{-1})\) and all \(c_x(u)\) are uniformly bounded by (3). Enlarge each fixed room by one unit of each adjacent cylinder. This enlarged room has fixed geometry for \(L\ge 2\). Poincaré with the prescribed average on its positive-area room subset yields
\[
 \|u-c_x(u)\|_{H^1(R_x^+)}=O_p(L^{-1/2}).
 \tag{4}
\]
This applies across each room-to-cylinder seam. Interior elliptic estimates on the enlarged room give the same sup bound away from its external Robin boundary and from the artificial outer ends of the one-unit extensions.

For clarity at the actual outer circle, put \(v=u-c_x(u)\) and use inward product coordinate \(t\); the boundary equation is \(\partial_t v=-\sigma_1(v+c_x)\) at \(t=0\). The function \(w=e^{\sigma_1 t}(v+c_x)-c_x\) has zero normal derivative there. In the collar it satisfies
\[
 \Delta w=2\sigma_1\partial_t w-\sigma_1^2(w+c_x).
\]
Reflect \(w\) evenly across \(t=0\); the equation now has the sign of \(t\) in the coefficient of the first derivative, and no surface mass because \(\partial_t w=0\). Its right-hand side is bounded in \(L^2\) by \(C_p(\sigma_1\|w\|_{H^1}+\sigma_1^2|c_x|)\). Thus ordinary interior \(H^2\) estimates on the reflected fixed collar and \(H^2\hookrightarrow C^0\) in dimension 2 bound \(\|v\|_\infty\) on a smaller collar by \(C_p(\|v\|_{H^1}+\sigma_1|c_x|)\). Together with (4), this proves the \(O_p(L^{-1/2})\) sup error over the **whole** original room, including both types of boundary circles. There is no elliptic-estimate constant on a length-\(L\) strip here.

On the cylinder joining \(x,y\), the affine function \((1-s/L)c_x+(s/L)c_y\) is harmonic. The maximum principle on the product cylinder bounds its difference from \(u\) by the error already obtained on both end circles. Uniformly on the entire surface and uniformly over the boundary-unit sphere of \(E_1\), evaluation is therefore \(c_x+O_p(L^{-1/2})\) in room \(x\), and \((1-s/L)c_x+(s/L)c_y+O_p(L^{-1/2})\) at any point of a cylinder.

By (3), taking **the norm of the evaluation functional**, with the point held fixed while taking the supremum over \(u\), differs by \(O_p(L^{-1/2})\) from taking the corresponding linear functional on \(\{c:\sum c_x=0\}\) with norm \((p^{-1}\sum c_x^2)^{1/2}\). In rooms this norm is \(\sqrt{p-1}\). For a cylinder at \(v=s/L\) it is
\[
 \sqrt{p((1-v)^2+v^2)-1},
\]
by projecting its coefficient vector off the constants. The min occurs at \(v=1/2\), and actual cylinder midpoints exist. Uniform error proves (1), not just an estimate on one fixed basis or one point.

For \(d>2\), take the product of a fixed-\(p\) member with a fixed connected closed \((d-2)\)-manifold \(N\). The Steklov form separates the Laplace modes of \(N\), with the constant mode giving the original surface problem. For every other mode the energy is at least \(\int_M(|\nabla u|^2+\nu_1|u|^2)\), where \(\nu_1>0\) is the first positive Laplace eigenvalue of \(N\); the fixed-room trace inequality on the outer circles gives a uniform positive Steklov lower bound on all these modes. For sufficiently large \(L\), the first positive eigenspace is therefore the surface eigenspace tensored with constants. Under normalized boundary measure it has exactly the same evaluation norms. Constant rescaling gives unit boundary volume in any dimension.

## 4. Euclidean shells and why the planar result is different

Let \(A_r=\{x:r<|x|<1\}\subset\mathbb R^d\), \(r\uparrow1\). For spherical harmonic degree \(\ell\), the Steklov quotient on a radial profile \(v\) separates as
\[
 \frac{\int_r^1[t^{d-1}(v')^2+\ell(\ell+d-2)t^{d-3}v^2]\,dt}
 {v(1)^2+r^{d-1}v(r)^2}.
\]
These are the ordinary separated shell modes; the displayed quotient follows directly by integrating in polar coordinates. The minimum for \(\ell=1\) is \(O_d(1-r)\) by the constant-profile trial. For every \(\ell\ge2\) the minimum is strictly larger, by applying the \(\ell=1\) quotient to an \(\ell\)-minimizer and observing its additional potential energy is positive. In degree zero the nonconstant boundary-mean-zero mode has quotient
\[
 \frac{1+r^{d-1}}{r^{d-1}\int_r^1 t^{1-d}\,dt}\asymp_d(1-r)^{-1};
\]
this follows by the sharp Cauchy–Schwarz estimate on the endpoint difference, attained by \(v'=Ct^{1-d}\). Thus \(\ell=1\) gives the first positive eigenvalue for \(r\) close to 1. Its minimizing radial profile is positive (absolute value and then the ODE/Robin uniqueness), and unique up to a scalar because one endpoint value with its Robin derivative determines the second-order solution. Normalize \(v(1)^2+r^{d-1}v(r)^2=1+r^{d-1}\). The energy is \(O_d(1-r)\), so Cauchy–Schwarz gives \(\sup_{s,t}|v(s)-v(t)|\le C_d(1-r)\); hence \(v=1+O_d(1-r)\) uniformly. The normalized \(E_1\) basis is \(\sqrt d\,v(|x|)x_j/|x|\), \(1\le j\le d\). This gives \(B(A_r)\to\sqrt d\), including after rescaling to unit boundary volume.

In contrast to surfaces of arbitrary genus, [Karpukhin–Kokarev–Polterovich, *Multiplicity bounds for Steklov eigenvalues on Riemannian surfaces*, Theorem 1.1 and Corollary 1.3(i)](https://eprints.whiterose.ac.uk/id/eprint/98586/7/AIF_2014__64_6_2481_0.pdf#page=5) bound the first multiplicity on orientable genus-zero surfaces by three (the disk case also follows from Theorem 1.1). For any boundary-probability orthonormal basis \((u_j)_{j=1}^m\), the squared evaluation norm \(F=\sum_j u_j^2\) has boundary average \(m\) and is subharmonic. If its boundary value is somewhere less than \(m\), an interior point nearby suffices. Otherwise the continuous boundary value is exactly \(m\) everywhere, and the strong maximum principle gives \(F<m\) in the interior; \(F\) cannot be constant, since \(\Delta F=2\sum_j|\nabla u_j|^2\) and all \(u_j\) are nonconstant. Thus \(B<\sqrt m\le\sqrt3\), in particular for every smooth bounded connected planar domain. No exact optimal planar constant or unrestricted Euclidean higher-dimensional constant is asserted.
