# The heat-operator case of Maz’ya’s unbounded-domain coercivity question

[Maz’ya, *Seventy Five (Thousand) Unsolved Problems*, §7.8, Problem 62, pp. 31–32](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=32) asks about coercivity on unbounded domains for constant-coefficient operators and explicitly singles out the heat estimate in \(L^p\). Here is a necessary and sufficient capacitary inradius criterion for that operator in **arbitrary open space-time domains**, including the endpoints \(p=1,\infty\). This does not answer the other constant-coefficient cases.

Put \(P=\partial_t-\Delta_x\) on \(\mathbb R^d\times\mathbb R\), \(d\ge1\), and \(D=d+2\). Write \(Q_R(z)\) for the open product of a spatial sup-norm cube of radius \(R\) and a time interval of radius \(R^2\), centered at \(z\). For compact \(E\subset\overline Q_R(z)\) define the normalized capacity
\[
 {\cal C}_{p,R,z}(E)=R^{-D/p}\inf_{\substack{\phi\in C_c^\infty(Q_{2R}(z))\\
                              \phi=1\ \text{in a neighborhood of }E}}
 \left(\|\phi\|_p+R^2\|P\phi\|_p\right),
 \qquad D/\infty=0. \tag{1}
\]
The test functions can be real and need not be nonnegative. In particular no truncation in a second-order Sobolev norm is assumed. For nonempty open \(\Omega\) set
\[
 r_\gamma(\Omega)=
 \inf\left\{R>0:\inf_z{\cal C}_{p,R,z}\bigl(\overline Q_R(z)\setminus\Omega\bigr)\ge\gamma\right\}.
\]
The infimum of the empty set is infinity.

**Theorem.** For every \(1\le p\le\infty\) and every sufficiently small fixed \(\gamma>0\) depending only on \(d,p\), the best constant \(C_P(\Omega)\) in
\[
 \|u\|_{L^p(\Omega)}\le C_P(\Omega)\|Pu\|_{L^p(\Omega)}
 \qquad (u\in C_c^\infty(\Omega))
 \tag{2}
\]
satisfies \(C_P(\Omega)\asymp_{d,p,\gamma} r_\gamma(\Omega)^2\), interpreting infinite values as failure of coercivity. When \(p>(d+2)/2\), this is equivalent to bounded ordinary **parabolic** inradius. For \(p\le(d+2)/2\) that geometric replacement is false, even for the complement of a space-time lattice of points.

### 1. Full-space interpolation and local estimates

Use zero extensions for compactly supported smooth functions on \(\Omega\). For \(\lambda>0\) the full-space heat resolvent identity is
\[
 u(t)=\int_0^\infty e^{-\lambda s}e^{s\Delta_x}
              \big[(P+\lambda)u\big] (t-s)\,ds .
\]
It follows by integrating the derivative of \(e^{-\lambda s}e^{s\Delta_x}u(t-s)\); the terminal term vanishes for compactly supported time data. Since the spatial gradient of the heat kernel has \(L^1(dx)\)-norm \(C_d s^{-1/2}\), Minkowski and Young for all \(1\le p\le\infty\) give
\[
 \|\nabla_x u\|_p\le C_d\bigl(\lambda^{-1/2}\|Pu\|_p+
                                      \lambda^{1/2}\|u\|_p\bigr).
\]
Optimize \(\lambda\), or take a limit if a norm is zero, to obtain
\[
 \|\nabla_xu\|_p\le C_d\|Pu\|_p^{1/2}\|u\|_p^{1/2}.
 \tag{3}
\]
In particular adding \(R\|\nabla_x\phi\|_p\) to (1) changes capacity by only dimensional factors. This particular interpolation estimate does not require boundedness of all second-gradient singular integrals at either endpoint.

On any box \(Q=Q_{2R}(z)\), for a smooth \(u\) there exists a scalar \(c\) with
\[
 \|u-c\|_{L^p(Q)}
 \le C_{d,p}\left(R\|\nabla_x u\|_{L^p(Q)}
                    +R^2\|Pu\|_{L^p(Q)}\right). \tag{4}
\]
Indeed choose a spatial smooth weight \(\psi_R\) supported in the spatial cube \(Q_x\), of integral one, scaled from a fixed weight at unit length. Set \(a(t)=\int\psi_R u(\cdot,t)\). Spatial Poincaré with this weighted mean yields the first-gradient bound for \(u-a(t)\) at each time. Integration by parts gives
\(a'(t)=\int\psi_R Pu-\int\nabla_x\psi_R\cdot\nabla_x u\).
By Hölder, its \(L^p\)-norm in time is at most \(C R^{-d/p}(\|Pu\|_{L^p(Q)}+R^{-1}\|\nabla_xu\|_{L^p(Q)})\), including \(p=1,\infty\). Apply the time-interval Poincaré inequality to \(a\) and its constant time mean \(c\) with interval length \(8R^2\), then multiply by \(|Q_x|^{1/p}\) to compare the full norms. This proves (4).

### 2. Uniform capacity gives the global inequality

Suppose \(R\) is a radius in the defining set for \(r_\gamma\). Choose a fixed scaled smooth cutoff \(\chi\) that equals one on a neighborhood of \(\overline Q_R(z)\) and is supported in \(Q=Q_{2R}(z)\). It has \(\|\nabla_x\chi\|_\infty\lesssim R^{-1}\), \(\|P\chi\|_\infty\lesssim R^{-2}\). Given \(u\in C_c^\infty(\Omega)\), take \(c\) from (4). When \(c\ne0\), the test \(\phi=\chi(1-u/c)\) equals one near \(E=\overline Q_R(z)\setminus\Omega\), since the zero extension of \(u\) is identically zero in a neighborhood of the complement. From \(P(\chi v)=\chi Pv+v P\chi-2\nabla_x\chi\cdot\nabla_x v\) and (4),
\[
 \gamma |c| R^{D/p}
 \le C_{d,p}\left(R\|\nabla_x u\|_{L^p(Q)}+
                  R^2\|Pu\|_{L^p(Q)}\right).
\]
For complex \(u\) use the real part of \(\phi\) as the capacity test, which has no larger real-operator norm. This bound is trivial if \(c=0\). Adding (4) gives the same estimate for \(\|u\|_{L^p(Q_R(z))}\), with constant depending on \(\gamma\). Tile with these \(Q_R\) up to boundaries and sum the local norms, using bounded overlap of \(Q_{2R}\) and the supremum at \(p=\infty\). Then
\[
 \|u\|_p\le C_{d,p,\gamma}\bigl(R\|\nabla_xu\|_p+R^2\|Pu\|_p\bigr).
\]
Apply (3) and absorb a half of \(\|u\|_p\) by the arithmetic-geometric mean inequality. This proves \(C_P(\Omega)\le C_{d,p,\gamma}R^2\); take the infimum over the admissible radii.

### 3. Necessity and geometric inradius

Take a fixed nonzero real smooth cutoff \(\eta_0\) compactly supported in \(Q_1(0)\), with \(0\le\eta_0\le1\), and its rescaled translate \(\eta\) in \(Q_R(z)\). If \({\cal C}_{p,R,z}(E)<\gamma\), choose a capacity test with \(\|\phi\|_p+R^2\|P\phi\|_p<\gamma R^{D/p}\). Then \(u=\eta(1-\phi)\in C_c^\infty(\Omega)\), since \(\phi=1\) near \(E\). With \(\gamma\le\frac12\|\eta_0\|_p\),
\[
 \|u\|_p\ge c_{d,p}R^{D/p},
 \qquad
 \|Pu\|_p\le C_{d,p}R^{D/p-2}.
\]
The first estimate follows by subtracting \(\|\eta\phi\|_p\) from \(\|\eta\|_p\); the second follows from the product formula and \(R\|\nabla_x\phi\|_p\le C(\|\phi\|_p+R^2\|P\phi\|_p)\), from (3). Thus (2) with finite best constant rules out a bad center at any \(R\) with \(R^2>C_{d,p}C_P(\Omega)\), proving \(r_\gamma^2\le C_{d,p}C_P(\Omega)\). No growth or regularity of the boundary was used.

At unit length the resolvent with \(\lambda=1\) has kernel \({\bf1}_{s>0}e^{-s}(4\pi s)^{-d/2}e^{-|x|^2/(4s)}\). It belongs to \(L^{p'}(dx\,ds)\) precisely for the exponents here with \(p>D/2\): for \(1<p<\infty\) the small-\(s\) test is \(d(p'-1)/2<1\); the \(p=\infty\) case is integrability. Hence \(|\phi(z_0)|\le C(\|\phi\|_p+\|P\phi\|_p)\) for every point. Scaling gives a uniform positive lower bound for the capacity of any nonempty complement piece in (1). Thus in this regime the capacity criterion is exactly that some fixed scale has no empty complement piece, or equivalently that \(\Omega\) does not contain parabolic boxes of arbitrarily large radius. The open-versus-closed box convention leaves finiteness of this radius unchanged by shrinking a box slightly.

For \(p<D/2\) a point has zero capacity by dilating a fixed smooth plateau around that point at scale \(r\downarrow0\); \(\|P\phi_r\|_p=O(r^{D/p-2})\). At \(p=D/2>1\), choose the same smooth plateau equal to one on \(Q_1\), supported in \(Q_2\), then use
\(\phi_\ell=\ell^{-1}\sum_{j=1}^{\ell}\phi_{4^{-j}r_0}\), at a fixed sufficiently small \(r_0\). These averages equal one near the point; their \(L^p\) norms tend to zero and the supports of the \(P\)-images of the individual plateaus are in disjoint parabolic annuli. At criticality their \(P\)-norms are uniformly bounded individually, so \(\|P\phi_\ell\|_p^p=O(\ell^{1-p})\to0\). A finite set of points also has zero capacity by choosing disjoint support neighborhoods. Thus \(\Omega=(\mathbb R^d\times\mathbb R)\setminus\mathbb Z^{d+1}\) has bounded geometric parabolic inradius but violates (2) for all \(p\le D/2\).

### Prior and limitation

The mean-deviation and capacitary cutoff method is the standard idea in elliptic capacitary inradius theorems, which the original problem itself credits for \(\Delta\) (Maz’ya’s *Sobolev Spaces*, Chapter 16). Earlier results such as [Arrieta–Rodríguez-Bernal–Souplet (2001)](https://www.sciencedirect.com/science/article/pii/S0022123600935547) concern semigroup decay/Poincaré on spatial cylinders, not the present compactly supported test inequality on arbitrary space-time open sets. For \(1<p<\infty\) full-space maximal regularity also relates the graph norm to the usual anisotropic Sobolev norm; that relationship is not needed here. A focused search did not locate this exact space-time criterion with both \(p=1,\infty\) endpoints. The essential endpoint step is (4) using a spatial average and the equation, instead of separate control of the time derivative and full spatial Hessian. No novelty is claimed for the full-space kernel estimates or the classical elliptic capacity method.
