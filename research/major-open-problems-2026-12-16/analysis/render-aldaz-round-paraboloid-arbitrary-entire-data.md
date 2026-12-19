# Arbitrary entire Dirichlet data on a paraboloid of revolution

**Theorem.** For \(p\ge2\) and \(b>0\), set \(\Omega_b=\{(x,z)\in\mathbb R^p\times\mathbb R:z>(|x|^2/b^2-b^2)/2\}\). Any holomorphic entire datum \(F\) on \(\mathbb C^{p+1}\) admits an entire harmonic lifting \(H\) equal to \(F\) on \(\partial\Omega_b\), linear and compact-open continuous. Every classical Dirichlet solution on the whole \(\Omega_b\) extends to an entire harmonic function. The existence construction works for the complexified paraboloid as well. No claim is made for elliptic paraboloids with unequal curvatures.

[Render–Aldaz, Fischer decompositions for entire functions and the Dirichlet problem for parabolas, Theorem 4, arXiv p. 5](https://arxiv.org/pdf/2209.03134#page=5) prove the planar order-\(<1/2\) theorem preserving order. [Aldaz–Render, Results Math. 81 (2026), Theorem 2 and its following discussion](https://arxiv.org/pdf/2404.16735#page=2) give the order-\(<1/2\) result for general elliptic paraboloids and ask for removal of the order restriction in their broader setting. The present theorem addresses the rotational paraboloid subfamily without a growth restriction, not their order-preservation conclusion. The ordinary planar parabola is also a direct consequence of [the all-order slab theorem of Khavinson–Lundberg–Render](https://doi.org/10.4153/CMB-2016-018-x): the complex squaring map \(w\mapsto w^2/2\) sends the strip \(|\Im w|<b\) onto the corresponding parabolic domain, two-to-one away from the branch value in coordinates \(z+ix\). Pull back the data and average an entire harmonic strip lifting under \(w\mapsto-w\); its even holomorphic and antiholomorphic parts descend. Likewise, the pullback of a classical solution on the parabola interior is even and extends by that theorem. We do not count this planar reduction as a new result.

## 1. Parabolic coordinates and a global entire separated product

Off the real axis of revolution write \(x=\xi\eta\,\omega\), \(z=(\xi^2-\eta^2)/2\) with \(\xi,\eta>0\), \(\omega\in S^{p-1}\). The interior is \(\eta<b\); on the wall put \(y=\xi\omega\), so \((x,z)=(b y,(y\cdot y-b^2)/2)\). The radial squared metric coefficients are both \(\xi^2+\eta^2\), the two radial directions are orthogonal, and the sphere metric is multiplied by \(\xi^2\eta^2\). Thus
\[
 (\xi^2+\eta^2)\Delta
 =\partial_\xi^2+\frac{p-1}{\xi}\partial_\xi+
   \partial_\eta^2+\frac{p-1}{\eta}\partial_\eta+
   (\xi^{-2}+\eta^{-2})\Delta_S .                                  \tag{1}
\]
Let \(Y_{n,j}\) be real orthonormal degree-\(n\) spherical harmonics for sphere probability measure, identified with their solid harmonic polynomials, and put \(\nu=n+(p-2)/2\). Define the normalized even Bessel function by
\[
 B_\nu(w)=\sum_{m\ge0}\frac{(-w^2/4)^m}{m!(\nu+1)_m}.
\]
The product
\[
 Y_{n,j}(x) B_\nu(\zeta\sqrt{s})B_\nu(i\zeta\sqrt{t}),\qquad
 s-t=2z,\quad st=x\cdot x,                                          \tag{2}
\]
is an entire function of the physical complex variables \((x,z)\), and harmonic there, for each complex \(\zeta\). Indeed each factor is an entire power series in \(s\) or \(t\), and the product is invariant under \((s,t)\mapsto(-t,-s)\). Writing \(s=z+w,\ t=-z+w\), this means that the entire function of \(z,w\) is even in \(w\). Its Taylor series in \(w\) is therefore an entire series in \(w^2\), locally normally convergent by Cauchy, and \(w^2=z^2+x\cdot x\). This verifies descent even at the complex branch locus. On the real separated chart \(s=\xi^2,t=\eta^2\), \(Y_{n,j}(x)=(\xi\eta)^nY_{n,j}(\omega)\). The two radial factors \(\xi^n B_\nu(\zeta\xi)\), \(\eta^n B_\nu(i\zeta\eta)\) solve the radial operators \(\partial_r^2+(p-1)r^{-1}\partial_r-n(n+p-2)r^{-2}\) with eigenvalues \(-\zeta^2,+\zeta^2\), respectively, by their series. Equation (1) gives harmonicity off the axis, hence everywhere for the descended entire function.

## 2. Interpolation with uniform cost in both indices

The normalized [Bessel product](https://dlmf.nist.gov/10.21#E15) gives the following uniform bounds for \(\nu\ge0\): \(|B_\nu(w)|\le e^{|w|}\), and for each \(K\ge1\) there is \(r\in[K,2K]\) such that \(\min_{|w|=r}|B_\nu(w)|\ge e^{-Cr}\) with \(C\) absolute. Here is a short reminder. The upper bound follows from \((\nu+1)_m\ge m!\) and \(\binom{2m}{m}\le4^m\). The first positive zero is \(>1\) by the alternating series; successive positive zeros are separated by \(2\pi/\sqrt5>2\), by the Dirichlet Poincaré inequality for \(\sqrt{x}J_\nu(x)\) with differential-equation potential at most \(5/4\) on \(x\ge1\). Choose \(r\) outside radius-\(1/10\) neighborhoods of the zeros (they cover length \(<K\) of \([K,2K]\)). Each factor \(1-w^2/\alpha^2\) is minimized there at real \(w=r\). Zeros below \(r/2\) cost nothing; those beyond \(2r\) have total log loss \(O(r^2\sum_{\alpha>2r}\alpha^{-2})=O(r)\); in between, the factor is at least \(|\alpha-r|/(2r)\). Sorted distances are \(\ge c j\), giving total loss \(\sum_{j\ge1}\log^+(Cr/j)=O(r)\).

For \(n,k\ge0\) take \(K=\max(b^{-1},2\sqrt{(k+1)(\nu+k+1)})\). Apply this bound in \([bK,2bK]\), selecting a radius for \(\zeta\) denoted \(r_{n,k}\in[K,2K]\); then \(|B_\nu(i\zeta b)|\ge e^{-C b r_{n,k}}\) everywhere on the contour. Define
\[
 H_{n,j,k}(x,z)=
 \frac{(-4)^k k!(\nu+1)_k}{2\pi i\,b^n}
 \int_{|\zeta|=r_{n,k}}
 \frac{Y_{n,j}(x) B_\nu(\zeta\sqrt{s}) B_\nu(i\zeta\sqrt{t})}
      {\zeta^{2k+1} B_\nu(i\zeta b)}\,d\zeta .                       \tag{3}
\]
The numerator is (2). On the complex wall choose \(s=y\cdot y,t=b^2\); the denominator Bessel factor cancels on the contour. Cauchy extraction, including the \((-4)^k\) sign, gives \(H_{n,j,k}=Y_{n,j}(y)(y\cdot y)^k\). Internal poles of the pre-cancellation integrand do not affect this assertion.

On any fixed complex compact we have \(|H_{n,j,k}|\le C_A^{n+k+1}\), uniformly in \(n,j,k\). In fact \(4^k k!(\nu+1)_k\le r_{n,k}^{2k}\) (for \(k\ge1\) use \(k!\le k^k\) and \((\nu+1)_k\le(\nu+k)^k\)), and \(r_{n,k}\le C_b(n+k+1)\), even when \(\nu\) is much larger than \(k\). The two Bessel numerator factors are bounded by \(e^{r_{n,k}(\sqrt{|s|}+\sqrt{|t|})}\), and \(|s|,|t|\) are bounded on the given physical compact for either choice of the roots. Finally \(b^{-n}|Y_{n,j}(x)|\le C_{A,b}^{n+1}\) by real multilinear polarization; the real sphere supremum is at most \(\sqrt{\dim{\cal H}_n}\), which is at most polynomial in \(n\), by the rotation-invariant sum of squares.

Now \(f(y)=F(b y,(y\cdot y-b^2)/2)\) is entire on \(\mathbb C^p\). Expand its degree-\(m\) homogeneous polynomials on the sphere and recover the terms \(b_{n,j,k}Y_{n,j}(y)(y\cdot y)^k\), \(m=n+2k\), by homogeneous polynomial harmonic decomposition. Cauchy on the scalar radial circle of any radius \(\rho\) gives \(|b_{n,j,k}|\le \rho^{-n-2k}\sup_{\|y\|\le\rho}|f(y)|\). Hence \(\sum b_{n,j,k}H_{n,j,k}\) converges normally on every compact, using the polynomial bound on the number of \(j\)'s and taking \(\rho\) sufficiently large. It is entire harmonic, has the desired wall trace by (3), and gives the continuous linear lifting. It can be conjugation-symmetrized for real data.

## 3. Every classical solution on the rotational paraboloid interior

It suffices to treat a homogeneous-wall classical harmonic function \(h\) (subtract §2). Define its physical angular coefficients
\[
 h_{n,j}(\xi,\eta)=\int_{S^{p-1}}
       h(\xi\eta\omega,(\xi^2-\eta^2)/2)Y_{n,j}(\omega)\,d\sigma.
\]
For \(u,v\in\mathbb R^p\), \(0<|v|<b\), \(|u|>0\), put \(\xi=|u|,\eta=|v|\) and lift to the product cylinder by
\[
 {\cal G}(u,v)=\sum_{n,j} h_{n,j}(\xi,\eta)
                             Y_{n,j}(u/\xi)Y_{n,j}(v/\eta).         \tag{4}
\]
Away from the axes this series converges locally with all derivatives, since sphere integration by parts gives arbitrarily high polynomial decay in \(n\) for the smooth physical angular function and its radial derivatives on compact rectangles. The sphere Sobolev eigenfunction bounds for each \(Y_{n,j}\) cost only fixed polynomial powers in \(n\). The sum of the two \(p\)-dimensional polar Laplacians applied to a term of (4) is the corresponding coefficient of (1). Thus \({\cal G}\) is harmonic off the coordinate axes.

The lift is smooth across \(u=0\) or \(v=0\) inside the cylinder. At each such point \(z=(|u|^2-|v|^2)/2\) is a real axis point in \(\Omega_b\), so the physical \(h\) has a convergent holomorphic germ in \((x,z)\) there. Expand in powers homogeneous in \(x\), then decompose each degree-\(m\) term into \(Y_{n,j}(x)(x\cdot x)^k\), \(m=n+2k\), with coefficients holomorphic in \(z\). Its lift is the polynomial in \(u,v\) given by
\[
     Y_{n,j}(u)Y_{n,j}(v)( (u\cdot u)(v\cdot v))^k
\]
times the same coefficient at \(z=((u\cdot u)-(v\cdot v))/2\). Cauchy on a fixed local transverse ball bounds those coefficients geometrically in \(m\); polarization bounds the displayed polynomial by \(C^m(\|u\|\|v\|)^m\) times a polynomial in \(m\). Their sum thus converges normally where \(\|u\|\|v\|\) is small and \(z\) remains in the germ. This agrees with (4) at nonzero radii and proves regularity and harmonicity across the axes. Near the lateral wall \(h\) is smooth up to the boundary by local Dirichlet regularity for zero data. Its angular derivatives give common summable mode bounds on compact radial rectangles meeting \(\eta=b\), also when \(\xi=0\); since all angular coefficients vanish at \(\eta=b\), dominated convergence gives zero continuous trace of \({\cal G}\). The **homogeneous arbitrary-flat circular cylinder theorem** applied to \(B_b^p(v)\times\mathbb R^p(u)\) now gives an entire harmonic \(\widetilde{\cal G}\). This input is the transverse eigenfunction and flat-sphere-mean argument of the preceding cylinder companion, not a nonlinear reflection across the paraboloid.

It remains to descend the extension. Expand \(\widetilde{\cal G}\) homogeneously in the two variable blocks. For each \(n,j\), take the product-sphere coefficient of \(Y_{n,j}\otimes Y_{n,j}\) in bidegree \((n+2a,n+2c)\), and call it \(d_{n,j,a,c}\). Other bidegrees do not contribute to this angular coefficient. By the scalar Cauchy estimates in both radial variables,
\[
 |d_{n,j,a,c}|\le M_\rho\,\rho^{-2n-2a-2c}
\]
for arbitrary \(\rho>0\) and the corresponding compact supremum of \(\widetilde{\cal G}\). Thus \(\Phi_{n,j}(s,t)=\sum_{a,c\ge0}d_{n,j,a,c}s^a t^c\) is entire, and on \(s=\xi^2>0,\ 0<t=\eta^2<b^2\) the function \((\xi\eta)^n\Phi_{n,j}(\xi^2,\eta^2)\) equals \(h_{n,j}(\xi,\eta)\), by projecting (4).

The physical focus \((0,0)\) lies inside \(\Omega_b\). The same local transverse harmonic decomposition there expresses each \(h_{n,j}(\xi,\eta)/(\xi\eta)^n\) for small positive \(\xi,\eta\) as a holomorphic function of \(st\) and \((s-t)/2\). Hence \(\Phi_{n,j}(s,t)=\Phi_{n,j}(-t,-s)\) first near \((0,0)\) (uniqueness on a real open rectangle) and then everywhere. By the even-\(w\) descent of §1, each \(Y_{n,j}(x)\Phi_{n,j}(s,t)\) is entire in the physical variables. These functions sum normally there: on a given compact \(|s|,|t|\) are bounded, the coefficient bound gives \(|\Phi_{n,j}|\le C_\rho\rho^{-2n}\) by taking \(\rho^2>\max(|s|,|t|)\), and \(\rho\) can be increased to beat the exponential polarization bound for \(Y_{n,j}(x)\). The sum agrees with \(h\) by angular recovery in its original domain and is harmonic by the holomorphic identity principle applied to its Laplacian. This proves entire continuation for every solution.