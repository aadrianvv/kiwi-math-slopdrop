# Arbitrary entire Dirichlet data on every strictly elliptic paraboloid

**Theorem.** For \(p\ge2\) and positive \(a_1,\ldots,a_p\), any holomorphic entire datum on \(\mathbb C^{p+1}\) has a holomorphic entire harmonic lifting on the real paraboloid \(2z=\sum_i x_i^2/a_i+\text{constant}\). The lifting is linear and compact-open continuous, depends only on the boundary trace, and agrees with it also on the complexified paraboloid. This is existence for all radial growth orders, not order preservation or continuation of every prescribed classical solution on nonrotational paraboloids. Parabolic cylinders with additional flat coordinates are also not asserted here. [Equal-axis all-solutions continuation](render-aldaz-round-paraboloid-arbitrary-entire-data.md) is a separate companion.

[Aldaz–Render, Results Math. 81 (2026), Theorem 2 and its following discussion](https://arxiv.org/pdf/2404.16735#page=2) give existence preserving order for data of order \(<1/2\) on general paraboloids, and explicitly leave unrestricted order for their nonhyperbolic quadratics open. [Render–Aldaz, Fischer decompositions for entire functions and the Dirichlet problem for parabolas, Theorem 4](https://arxiv.org/pdf/2209.03134#page=5) give the planar order-\(<1/2\) result. The ordinary planar parabola arbitrary-order conclusion follows directly from [the earlier slab result](https://doi.org/10.4153/CMB-2016-018-x) by pullback to an even square-root strip, as explained in the rotational companion. Here the new higher-dimensional result allows all unequal curvatures simultaneously.

The proof uses the real-compact complex-frequency continuation estimate and polynomial spectral avoidance from [*Arbitrary entire Dirichlet data on every ellipsoidal cylinder*](khavinson-lundberg-render-ellipsoidal-cylinder-arbitrary-entire-data.md), §§1–4. In those notations it gives, for \(K\ge1\), a radius \(R\in[K,2K]\) at which every \(|\kappa|=R\) permits the unique transverse solution \((\Delta-\kappa^2)U_\kappa=0\) of any entire wall datum \(P|_{\partial E}\), and its entire continuation satisfies
\[
    \sup_{\|X\|\le A,\ X\in\mathbb R^p}|U_\kappa(X)|
       \le C_A e^{C_A R}\sup_{\|X\|\le L_A,\ X\in\mathbb C^p}|P(X)|. \tag{1}
\]
Indeed \(\zeta=i\kappa\) in that companion and the whole circle avoids the Dirichlet spectrum in modulus. The same estimate holds on complex \(X\)-balls, with different fixed constants: \(U_\kappa(X)e^{i\kappa t}\) is harmonic on \(\mathbb R^{p+1}\), and complex compact norms of an entire harmonic function are bounded by its supremum on a sufficiently large real ball via homogeneous spherical expansion and polarization. The companion's uniform real continuation and ordinary interior resolvent continuity give local uniform continuity on the contour in real variables, and this harmonic complexification estimate gives the same on complex compacts.

## 1. A transform from transverse Helmholtz to a parabolic wall

Put \(a_*=\min_i a_i\), \(r_0=\sqrt{a_*}\), \(\delta_i=a_i-a_*\), \(d_i=r^2+\delta_i\), \(A(r)=\operatorname{diag}(\sqrt{d_i})\) and \(W=\det A(r)/r\). Translate \(z\) so the wall is
\[
  (x,z)=(A(r_0)y,(y\cdot y-r_0^2)/2).
\]
For \(r>0,\ y\in\mathbb R^p\), use \(x=A(r)y,\ z=(|y|^2-r^2)/2\) as coordinates wherever this map applies. It is a local diffeomorphism and covers a neighborhood of the entire wall: \(\sum_i x_i^2/(r^2+\delta_i)-r^2\) has strictly negative \(r\)-derivative there. No global branch of this coordinate is needed.

In these coordinates the radial direction is orthogonal to the \(y\)-directions. With \(X=1+\sum_i y_i^2/d_i\), its squared length is \(r^2X\); the tangential metric is \(D+y y^{\mathsf T}\), \(D=A(r)^2\); the volume density is \(r\det A(r)X\). The inverse tangential metric times \(X\) has form
\[
 \sum_i d_i^{-1}v_i^2+\sum_{i<j}(d_i d_j)^{-1}(y_i v_j-y_j v_i)^2
\]
at a covector \(v\), by the rank-one inverse formula. The fields \(L_{ij}^{(y)}=y_i\partial_{y_j}-y_j\partial_{y_i}\) have zero Euclidean divergence. Consequently the harmonic equation in these coordinates, after multiplying by the positive density, is
\[
 (W h_r)'+W\left(\sum_i\frac{r^2}{d_i}\partial_{y_i}^2
               +\sum_{i<j}\frac{r^2}{d_i d_j}(L^{(y)}_{ij})^2\right)h=0. \tag{2}
\]
For a transverse entire solution \(U\) of \((\Delta-\kappa^2)U=0\), \(\kappa\ne0\), the spherical Fourier transform
\[
  ({\cal T}_\kappa U)(A(r)y,(|y|^2-r^2)/2)
       =\int_{S^{p-1}} e^{i\kappa y\cdot\omega} U(A(r)\omega)\,d\sigma(\omega)
                                                                         \tag{3}
\]
is harmonic on this chart. In fact (2) under the integral exactly becomes the ellipsoid confocal Helmholtz equation: \(\partial_{y_i}^2\) contributes \(-\kappa^2\omega_i^2\), and \(L^{(y)}_{ij}=-L^{(\omega)}_{ij}\) on the dot-product kernel; integrating the squared generator by parts twice transfers it to \(U(A(r)\omega)\). The spherical radial equation is then (1) of the ellipsoidal-cylinder proof at \(\zeta=i\kappa\). Here and below \(d\sigma\) is sphere probability measure.

## 2. Global holomorphic descent and a uniform bound

For real \(a\in S^{p-1}\), the plane wave \(U(X)=e^{\kappa a\cdot X}\) solves the transverse equation. Its kernel (3) descends explicitly: with the even normalized Bessel function \(B_\nu(w)=\sum_{j\ge0}(-w^2/4)^j/[j!(\nu+1)_j]\) and \(\nu_0=p/2-1\), its angular integral is
\[
 {\cal K}_\kappa(a;x,z)
   = B_{\nu_0}\!\left(i\kappa\sqrt{\sum_i\delta_i a_i^2-2z+2i\,a\cdot x}\right).
                                                                         \tag{4}
\]
Indeed \(\int e^{\kappa\omega\cdot(A(r)a+i y)}\,d\sigma(\omega)=B_{\nu_0}(i\kappa\sqrt{(A(r)a+i y)\cdot(A(r)a+i y)})\), by the even sphere moments. The square in the latter expression is \(\sum_i\delta_i a_i^2-2z+2i\,a\cdot x\): the \(r^2\) from \(A(r)^2\) cancels the \(r^2\) from \(|y|^2\). Thus (4) is directly entire as an even-function power series, without passing through any focal chart or choosing a square-root branch.

Let \(Y_{m,j}\) be real orthonormal degree-\(m\) spherical harmonics, also viewed as homogeneous polynomials; set \(\nu_m=m+p/2-1\). Define the regular Helmholtz mode \(E_{m,j}(X)=Y_{m,j}(X)B_{\nu_m}(i\kappa\sqrt{X\cdot X})\). The exact plane-wave identity is
\[
 E_{m,j}(X)=\frac{2^m(p/2)_m}{\kappa^m}
              \int_{S^{p-1}} e^{\kappa a\cdot X}Y_{m,j}(a)\,d\sigma(a).     \tag{5}
\]
For example differentiate \(\int e^{\kappa a\cdot X}d\sigma=B_{\nu_0}(i\kappa\sqrt{X\cdot X})\) by \(Y_{m,j}(\partial_X)\). The identity \(Y_{m,j}(\partial_X)(X\cdot X)^l=2^m l^{\underline m}(X\cdot X)^{l-m}Y_{m,j}(X)\) follows by discarding all trace contractions in the symmetric tensor of the harmonic polynomial, and is zero if \(l<m\). This gives (5) with the displayed normalization. Every entire transverse solution has the normally convergent expansion \(U=\sum_{m,j}c_{m,j} E_{m,j}\): decompose each homogeneous Taylor polynomial of \(U\) into harmonic parts times powers of \(X\cdot X\); the equation fixes the radial coefficients by the recurrence of \(B_{\nu_m}(i\kappa\sqrt{X\cdot X})\). The leading coefficient \(c_{m,j}\) is the degree-\(m\) spherical coefficient of the degree-\(m\) Taylor polynomial, so
\[
 |c_{m,j}|\le L^{-m}\sup_{\|X\|\le L}|U(X)|\quad\text{for every }L>0.
                                                                         \tag{6}
\]
This follows from Cauchy in scalar \(X=t\omega\), \(\omega\) on the real unit sphere. Normal convergence also follows from (6), the exponential polarization bound on each complex compact for \(Y_{m,j}\), and the bound \(|B_\nu(w)|\le e^{|w|}\) for \(\nu\ge0\), which follows directly from its series.

For a fixed complex physical compact, for \(|\kappa|=R\ge1\), and for scalar \(t\), (4) gives
\[
 \sup_{a\in S^{p-1}}|{\cal K}_\kappa(t a;x,z)|\le e^{C_A R(1+|t|)}.
\]
In its \(t\)-Taylor expansion a term of degree \(l<m\) is orthogonal on the real sphere to \(Y_{m,j}\), because it is homogeneous polynomial of degree \(l\) in \(a\). Hence Cauchy and a geometric sum at any \(T\ge2\) give
\[
 \left|\int {\cal K}_\kappa(a;x,z)Y_{m,j}(a)\,d\sigma(a)\right|
 \le 2 e^{C_A R(1+T)}T^{-m}.
\]
Set \(T=2+m/R\). Then \(2^m(p/2)_m/(R T)^m\le C_p^m\) because \(R T=2R+m\) and \((p/2)_m\le (m+p/2)^m\). Thus the descended kernel for one mode, from (4)–(5), is bounded by \(C_A e^{C_A R} C_A^m\). Equations (5)–(6) now extend (3) to all complex physical space as a normally convergent sum and yield
\[
 \sup_{\|(x,z)\|\le A}|{\cal T}_\kappa U(x,z)|
     \le C_A e^{C_A R}\sup_{\|X\|\le L_A}|U(X)|                      \tag{7}
\]
for a fixed large \(L_A\), using the polynomial dimension bound in \(m\). To see that the sum equals (3) on the real chart, use the normal expansion of \(U\) on the compact set \(\{A(r)\omega\}\) and (5), which identifies each term there. This also proves global harmonicity by (2) and the identity principle. These uniform sums prove compact continuity in \(\kappa\) along a contour whenever \(U_\kappa\) varies locally uniformly on its complex compacts. Notably (7) loses only an exponential in \(R\); estimating the plane-wave coefficient in (5) without the degree-\(m\) Cauchy cutoff would not justify the summation.

## 3. Exact homogeneous interpolation and arbitrary entire summation

For degree \(n\) and one real spherical basis function \(Y_{n,j}\), let \(U_\kappa\) be the entire continuation in (1) with wall datum \(P(X)=Y_{n,j}(A(r_0)^{-1}X)\). On the parabolic wall (3) and (5) (now with \(i\kappa\) in the plane wave) give
\[
 {\cal T}_\kappa U_\kappa(A(r_0)y,(y\cdot y-r_0^2)/2)
     =\frac{(i\kappa)^n}{2^n(p/2)_n}Y_{n,j}(y)
                         B_{\nu_n}(\kappa\sqrt{y\cdot y}).           \tag{8}
\]
Initially derived for real \(y\), this holds on the complex wall by the entire parametrization in \(y\). Choose \(K=2(n+k+p)\) and the safe circle \(R\in[K,2K]\) from (1), independently of the datum and \(j\). Multiply the contour coefficient of \(\kappa^{n+2k}\) in \({\cal T}_\kappa U_\kappa\) by
\[
     \frac{2^n(p/2)_n}{i^n}(-4)^k k!(\nu_n+1)_k .
\]
Here “contour coefficient” means \((2\pi i)^{-1}\int_{|\kappa|=R}({\cal T}_\kappa U_\kappa)\kappa^{-n-2k-1}d\kappa\), not a claim about analyticity inside the circle. The continuous family and (7) give an entire harmonic resulting \(H_{n,j,k}\). On the wall (8) is an entire analytic function of \(\kappa\), so literal Cauchy extraction gives \(Y_{n,j}(y)(y\cdot y)^k\) with the indicated sign. The normalizing prefactor has absolute value \(2^{n+2k}(p/2)_{n+k}k!\le K^{n+2k}\le R^{n+2k}\). Finally \(\|P\|_L\le C_L^{n+1}\) by real multilinear polarization and the sphere sum-of-squares bound. Equations (1) and (7) then give \(\|H_{n,j,k}\|_A\le C_A^{n+k+1}\) on every complex compact, uniformly in both indices.

For the original datum define the entire parametrized trace \(f(y)=F(A(r_0)y,(y\cdot y-r_0^2)/2)\). Decomposition of its degree-\(n+2k\) homogeneous polynomials gives terms \(b_{n,j,k}Y_{n,j}(y)(y\cdot y)^k\) with \(|b_{n,j,k}|\le\rho^{-n-2k}\sup_{\|y\|\le\rho}|f(y)|\) for every \(\rho\), by the same Cauchy and sphere-projection estimate as (6). The sum \(\sum b_{n,j,k}H_{n,j,k}\) converges normally and is harmonic, and the wall equality follows. Choices of circles were fixed by degree and the shape only. The estimates prove linearity, compact-open continuity and trace dependence; conjugation symmetrization gives a real lifting for real data.