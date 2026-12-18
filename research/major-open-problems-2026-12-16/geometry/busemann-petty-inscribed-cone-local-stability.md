# Sharp local stability for the largest central-section cone (Busemann–Petty 6(b))

Research draft, 18 December 2026. For a convex body \(K\subset\mathbb R^d\) with \(0\in\operatorname{int}K\), put
\[
{\cal C}(K)=\max_{|u|=1}\frac{h_K(u)\,|K\cap u^\perp|_{d-1}}{d\,|K|}
\]
(the largest relative volume of the cone whose base is a full hyperplane section through \(0\) and whose vertex is at a point of \(K\) on its farther supporting plane, allowing either ray orientation in the maximum). Write \(B\) for the Euclidean unit ball, \(\omega_j=|B_2^j|\), and let \(D(K)=\inf\{a\ge1:B\subset TK\subset aB,\ T\in GL(d)\}\); the distinguished origin is fixed.

**Theorem.** In every \(d\ge3\), there are \(c_d,\epsilon_d>0\) such that \(D(K)\le1+\epsilon_d\) implies
\[
\frac{{\cal C}(K)}{{\cal C}(B)}-1\ \ge\
c_d\big(D(K)-1\big)^{(d+1)/2},\qquad
{\cal C}(B)=\frac{\omega_{d-1}}{d\omega_d}. \tag{1}
\]
The only equality with the ball's value is a centered ellipsoid. The power is optimal even for symmetric bodies. This needs neither regularity nor central symmetry. Equivalently, in a normalized scalar second-moment position, the relative excess also controls the \(L^1\) radial difference to the ball linearly.

For symmetric bodies this answers the local form of [Busemann–Petty (1956), Problem 6(b), printed p.92](https://journals.msp.org/mscand/article/download/2869/2868/2900#page=5). They ask for the minimizer over all bodies of fixed volume; their separate 6(a) is maximin and is not claimed here. [Martini–Mustafaev–Zarbaliev, 2024/25, Eq. (1)](https://link.springer.com/article/10.1007/s00010-024-01109-6) states this same global min–max and ellipsoid conjecture. [Alfonseca–Nazarov–Ryabogin–Yaskin, 2021](https://doi.org/10.1016/j.aim.2021.107920) prove local rigidity for Problems 5 and 8; in particular Problem 5 takes the *cone-volume function constant*, not just a bound on its maximum. Spherical Radon linearization and the degree-two obstruction are shared. [Lutwak 1993](https://doi.org/10.1006/jmaa.1993.1205) and [Mustafaev 2024](https://doi.org/10.4153/S000843952300067X) concern a different minimax inequality, including a polar-body term. Focused literature and public project searches found no matching sharp local 6(b) result.

## 1. Affine normalization and a coercive Funk estimate

The ratio \({\cal C}\) is invariant under invertible linear maps: for \(u'=T^{-\top}u/|T^{-\top}u|\), the section Jacobian is \(|\det T|\,|T^{-\top}u|\), and the height is divided by \(|T^{-\top}u|\). Equivalently, relative volumes of cones are preserved. Let \(\omega_d=|K|\) and the uncentered moment matrix \(\int_K xx^\top dx\) be scalar after normalization. If \(D(K)\le1+\epsilon\), first choose a linear image between \(B\) and \((1+2\epsilon)B\), and write \(Q=\int_K xx^\top dx\) in that position. In Loewner order \(Q\) lies between \(Q_B=(\omega_d/(d+2))I\) and \((1+2\epsilon)^{d+2}Q_B\). The map \(Q_B^{1/2}Q^{-1/2}\) gives scalar second moment, and a final dilation normalizes volume while preserving this property. Consequently the normalized body has radial function \(\rho=1+f\), where \(\delta=\|f\|_\infty=O_d(\epsilon)\).

Use normalized spherical measure \(\sigma\), and let \(Rf(u)\) be the probability mean of \(f\) over the equator \(u^\perp\cap S^{d-1}\). Denote \(L=I+(d-1)R\) and the orthogonal harmonic projection onto degree two by \(P_2\); the latter is well-defined and bounded on \(L^1\) by its finite continuous kernel. We claim
\[
\|g\|_1\le C_d\big(\|Lg\|_1+\|P_2g\|_1\big). \tag{2}
\]
The operator \(R\) is an \(L^1\) contraction and self-adjoint in the \(L^1,L^\infty\) pairing by rotation symmetry of the joint orthogonal-pair law. Its odd harmonic multipliers are zero. On degree \(2j\) the multiplier is
\[
r_{2j}=(-1)^j\frac{1\cdot3\cdots(2j-1)}{(d-1)(d+1)\cdots(d+2j-3)},\quad r_0=1.
\]
Indeed rotational invariance diagonalizes \(R\) on spherical harmonics, and evaluation on the zonal harmonic at its pole gives \(C_{2j}^{(d-2)/2}(0)/C_{2j}^{(d-2)/2}(1)\), the displayed ratio. In \(d\ge3\), the absolute values strictly decrease for \(j\ge1\). Thus \(L\) vanishes exactly on degree two, also when interpreted on \(L^1\), by testing all harmonics and their uniform density among continuous functions.

For compactness of \(R^2\), choose the intermediate direction uniformly on \(u^\perp\), then choose \(v\) uniformly perpendicular to that intermediate direction. The scalar \(u\cdot v\) has the first-coordinate law on \(S^{d-2}\), i.e. density proportional to \((1-t^2)^{(d-4)/2}\); the angular law at fixed \(t\) is rotationally invariant. Relative to \(\sigma(dv)\) the resulting kernel is \(b_d(1-(u\cdot v)^2)^{-1/2}\). It is integrable for \(d\ge3\). Truncate it by its minimum with an increasing constant, extending at the two poles continuously: the error operator norm on \(L^1\) tends to zero since the kernel's integrals in each variable are uniform by rotation. The continuous-kernel truncations are compact on \(L^1\), for example by equicontinuity on the unit ball and Arzelà–Ascoli. Hence \(R^2\) is compact. If (2) fails, normalized \(g_i\) with \(\|g_i\|_1=1\), \(Lg_i\to0\), and \(P_2g_i\to0\) satisfy \(g_i-(d-1)^2R^2g_i\to0\) in \(L^1\). A subsequence converges to a unit-norm element of \(\ker L\cap\ker P_2\), impossible. This proves (2).

## 2. From one-sided cone control to linear deficit

In the normalized position, polar volume integration gives \(\int\rho^d\,d\sigma=1\), and scalar second moment gives \(P_2(\rho^{d+2})=0\) by polar integration against all traceless quadratic forms. Taylor expansion with error bounded by \(C_d\delta |f|\) therefore yields
\[
\left|\int Lf\,d\sigma\right|
=d\left|\int f\,d\sigma\right|\le C_d\delta\|f\|_1,\qquad
\|P_2f\|_1\le C_d\delta\|f\|_1. \tag{3}
\]
No centroid condition is used. In the same position
\[
1+\eta:=\frac{{\cal C}(K)}{{\cal C}(B)}
       =\max_{u} h_K(u)R(\rho^{d-1})(u).
\]
Since \(h_K\ge\rho\) and \(R\) preserves positivity, we have
\[
Lf+E=\rho R(\rho^{d-1})-1\le\eta,\qquad
\|E\|_1\le C_d\delta\|f\|_1. \tag{4}
\]
For the error, expand \(\rho^{d-1}=1+(d-1)f+E_0\) with \(|E_0|\le C_d\delta|f|\) and use the \(L^1\) contraction followed by multiplication by \(1+f\). Taking positive parts of (4) and using (3) shows
\[
\|Lf\|_1=2\int (Lf)_+\,d\sigma-\int Lf\,d\sigma
\le 2\max(\eta,0)+C_d\delta\|f\|_1.
\]
Using (2)–(3) and absorbing the small error,
\(\max(\eta,0)\ge c_d\|f\|_1\). If \(f=0\), the normalized body is \(B\). Otherwise the right side is strictly positive, hence \(\eta>0\). The same proof in this position controls the relative excess even when the cone apex is forced to be \(\rho(u)u\) (orthogonal to the base), since (4) only uses \(\rho R(\rho^{d-1})\).

## 3. Sharp conversion to distance

The gauge \(p_K=1/\rho\) on the sphere is the support function of the polar \(K^\circ\), also without symmetry. From \((1-\delta)B\subset K\subset(1+\delta)B\), any exposed point \(z\) of the support face of \(K^\circ\) at \(u\), or indeed any point on that face, has
\[
|z|\le(1-\delta)^{-1},\quad
z\cdot u\ge(1+\delta)^{-1},\quad
|z-(z\cdot u)u|\le C\sqrt{\delta}.
\]
Restricting the Lipschitz support function to any unit-speed great circle, its derivative a.e. is a tangential component of a support maximizer and has absolute value at most \(C\sqrt\delta\). This follows directly by bounding each difference quotient between the scalar products for old and new maximizers, whose limit points remain in the old support face. Consequently \(\rho\) is \(C'\sqrt\delta\)-Lipschitz for spherical distance. A point where \(|f|=\delta\) thus has \(|f|\ge\delta/2\) throughout a spherical cap of angular radius \(c\sqrt\delta\). It follows that \(\|f\|_1\ge c_d\delta^{(d+1)/2}\). Finally \(D(K)\le(1+\delta)/(1-\delta)\), giving (1).

For optimality let \(K_a=B\cap\{|x_d|\le1-a\}\), \(0<a<1-1/\sqrt2\). Both \(h,\rho\le1\); hence
\[
0<\frac{{\cal C}(K_a)}{{\cal C}(B)}-1
\le \frac{|B|}{|K_a|}-1=O_d(a^{(d+1)/2}),
\]
by integrating the two caps' \((d-1)\)-area profiles. We have \(D(K_a)-1\asymp a\): the easy upper bound is \(1/(1-a)-1\). For a centered ellipsoid \(E\) with \(E\subset K_a\subset (1+b)E\), write its support as \(\sqrt{u^\top A u}\). Then \(I-A\succeq0\), \(e_d^\top(I-A)e_d\ge2a-a^2\), and for \(u_\pm=(e_1\pm e_d)/\sqrt2\) we have \(h_{K_a}(u_\pm)=1\). This gives \(u_\pm^\top(I-A)u_\pm\le1-(1+b)^{-2}\le2b\). Averaging eliminates the cross term and gives \(2b\ge(2a-a^2)/2\). Taking the infimum over these sandwiches proves the required lower bound on distance and sharpness of the exponent.