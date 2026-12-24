# Ramm's elliptic-system problem: exact classification of all smooth fixed pairs

*December 18, 2026. This strengthens the counterexamples and the common-Laplacian fixed-pair theorem, not a separate original problem.*

**Theorem.** Let \(D\subset\mathbb R^d\), \(d\ge2\), be a bounded connected smooth domain. Let
\[
L=-\operatorname{div}(C_L\nabla)+V,\qquad
M=-\operatorname{div}(C_M\nabla)+W
\]
be real selfadjoint Dirichlet operators, with smooth real coefficients up to the boundary, symmetric uniformly positive definite principal matrices, and strictly positive Dirichlet spectrum. The potentials may have either sign. The problem
\[
Lu+a v=0,\qquad Mv-bu=0,\qquad
u|_{\partial D}=v|_{\partial D}=0
\tag{1}
\]
has only the zero solution for **every** pair of strictly positive real polynomial couplings \(a,b\) precisely when
\[
M=M_q L M_q \quad\text{for some smooth strictly positive }q\text{ on }\overline D ;
\tag{2}
\]
here \(M_c\) denotes multiplication by \(c\). Equivalently, \(C_M=q^2 C_L\) and \(W=q^2V-q\,\operatorname{div}(C_L\nabla q)\). When (2) holds, uniqueness holds for every strictly positive continuous coupling pair. If the coefficient identities in (2) fail on an interior ball for every positive smooth \(q\) on that ball, one can also choose smooth positive counterexample couplings that are constant outside that ball. Nonunique solutions can be taken real, nonzero, and smooth up to the boundary.

This gives the negative answer to [Ramm, *Three open problems in analysis*, 2006, Problem 2, p. 2](https://arxiv.org/pdf/math/0603631#page=2), also printed [2009, §2](https://ajmaa.org/searchroot/files/pdf/v6n1/v6i1p15.pdf#page=2), and identifies exactly which fixed smooth pairs have the universal uniqueness property. In the [April 2025 restatement, end of §2](https://www.mathematicsgroup.com/articles/AMP-8-248.php), the variable coupling question is distinguished from the positive constant coupling theorem. Ramm explicitly notes the sufficient case \(L=M\); its positive-multiplier conjugate in (2) follows by equally elementary algebra. In contrast, the necessity in (2) uses the off-diagonal Green minors. [Mitidieri–Sweers, 1995, §6](https://fa.ewi.tudelft.nl/~sweers/postscripts/weaklycoupled.pdf#page=21) study existence and restricted positivity for noncooperative systems; their conditions for a given coupling do not give this universal fixed-pair characterization. Focused searches found no previous criterion of this scope. We make no assertion here in dimension one or for nonselfadjoint pairs.

## 1. Reduction to two opposite Green minors

Set \(A=L^{-1}, B=M^{-1}\), with symmetric positive Green kernels \(G_L,G_M\). Positivity and the needed kernel estimates are detailed in §2. If four pairwise distinct points \(x_1,x_2,y_1,y_2\) obey
\[
\det[G_L(x_i,y_j)]_{i,j=1}^2\,\det[G_M(x_i,y_j)]_{i,j=1}^2<0,
\tag{3}
\]
then (1) fails for some positive polynomial couplings, without changing \(L,M\).

Indeed, take disjoint equal-radius balls \(X_i,Y_j\) about the four points, with common volume \(\nu_\varepsilon\). Use temporary couplings \(a_\varepsilon=\sum_i1_{X_i}/\nu_\varepsilon\), \(b_\varepsilon=\sum_j1_{Y_j}/\nu_\varepsilon\). The product \(K=M_{a_\varepsilon} B M_{b_\varepsilon} A\) has its range supported on \(X_1\cup X_2\). Identify those two patches with fixed copies of the unit ball with probability measure. Its block kernel on that supported space, with output \(x\in X_i\) and input \(z\in X_k\), is
\[
\sum_j\int_{Y_j} G_M(x,y)G_L(y,z)\,\frac{dy}{\nu_\varepsilon}
\]
relative to the input patch probability measure. It converges uniformly, hence in operator norm, to the constant matrix of kernels \(\sum_j G_M(x_i,y_j)G_L(y_j,x_k)\). That limiting operator is zero on patch-mean-zero functions and acts on patch constants by a matrix of negative determinant by (3) and symmetry. It has a simple negative eigenvalue, retained for small \(\varepsilon\) by norm continuity of rank-one Riesz projections about it; real coefficients keep the singleton eigenvalue real. The nonzero eigenvalue is simple also on all of \(L^2(D)\) since the product is zero on the quotient by the supported space.

Fix such an \(\varepsilon\). Bounded smoothing approximations to the two step functions, with positive constants added tending to zero, give strong convergence of the multipliers. They give norm convergence of the product: the error in the \(b\) multiplier is immediately followed on the right by the compact inverse \(A\), and that in \(a\) by the compact \(B M_{b_\varepsilon}A\) after separating the two errors. Take close enough positive smooth approximations, with the smooth nonconstant parts inside the given ball if the four points are in it. Uniform Stone–Weierstrass polynomial approximation on \(\overline D\) can preserve their lower bounds and, by product norm continuity, the simple real negative eigenvalue. For either type of couplings, if \(K h=\lambda h\) with \(h\ne0\) real and \(\lambda<0\), set \(u=-Ah,v=B M_b u\) and replace \(a\) by \(-a/\lambda\). This gives (1) since \(a v=-\lambda h\) before replacing \(a\). Boundary regularity follows by the Dirichlet elliptic bootstrap.

Conversely, if (2) holds, put \(h=1/q\). Then \(B=M_h A M_h\), and \(M_a B M_b A=M_{a h} A M_{b h} A\) is similar, by the bounded invertible multiplier \(M_{\sqrt{a h}}\), to
\[
M_{\sqrt{a h}} A M_{b h} A M_{\sqrt{a h}}\succeq0 .
\]
There is no eigenvalue \(-1\), so (1) has only the zero solution. This part applies to any positive continuous pair.

## 2. The local anisotropic Green expansion

For a generic operator \(T=-\operatorname{div}(C\nabla)+U\) as above, a smooth uniformly elliptic extension of \(C\) to all of \(\mathbb R^d\) can be made by a cutoff and convex blend with the identity outside a neighborhood of \(\overline D\). Positivity of the Dirichlet heat kernel follows from the parabolic maximum principle (a constant shift handles signed bounded \(U\)), with strict positivity inside a connected domain. For small positive times it is bounded above by the whole-space divergence-form heat kernel times \(e^{t\|U_-\|_\infty}\), by domination upon Dirichlet killing and bounded zeroth-order perturbation. We use [Aronson's divergence-form Gaussian upper bound](https://doi.org/10.1090/S0002-9904-1967-11830-5), or the primary proof in [Bass 2002](https://doi.org/10.1112/S0024609301008918). For \(t\ge2\), split off unit heat times at both ends and bound the middle operator in \(L^2\) by \(e^{-(t-2)\lambda_1(T)}\); the unit-time kernel rows have uniformly bounded \(L^2\) norm by the small-time bound. Integrating the heat kernel gives the inverse Green kernel and
\[
0<G_T(x,y)\le
\begin{cases}
C(1+|x-y|^{2-d}), & d\ge3,\\
C(1+|\log |x-y||), &d=2 .
\end{cases}
\tag{4}
\]
For \(x\) in a compact interior region and \(y\) close to \(x\), the rescaled interior elliptic gradient estimate on a ball of radius \(|x-y|/2\) bounds its first \(x\)-derivative by \(C|x-y|^{-1}\) times the corresponding right side of (4). For \(y\) bounded away from \(x\) the gradient is uniformly bounded in that region by the same interior estimate.

For a constant positive definite matrix \(C_0\), its fundamental solution is
\[
\Gamma_{C_0}(v)=(\det C_0)^{-1/2}\Gamma_I(C_0^{-1/2}v),
\]
where \(\Gamma_I(v)=c_d|v|^{2-d}\) for \(d\ge3\) and \((2\pi)^{-1}\log(1/|v|)\) for \(d=2\). Freeze at the pole \(y\). For \(y\) in a fixed small interior neighborhood of \(x\), choose one smooth compactly supported cutoff \(\chi\) equal to one there and write
\[
T\big(\chi\,\Gamma_{C(y)}(\cdot-y)\big)=\delta_y+e_y,\qquad
|e_y(z)|\le C(1+|z-y|^{1-d}).
\]
The difference of matrices \(C(z)-C(y)\) is \(O(|z-y|)\), so the Hessian of the frozen fundamental solution introduces a residual of size \(O(|z-y|^{1-d})\), as does the derivative of the coefficients. The zeroth-order term is less singular also in \(d=2\). No point mass arises from the principal difference: its boundary flux on a sphere of radius \(r\) is \(O(r)\). The cutoff errors are uniformly smooth away from the pole. Applying the inverse against smooth test functions, or equivalently testing this identity against \(T^{-1}\varphi\), gives for \(x\ne y\)
\[
G_T(x,y)=\chi(x)\Gamma_{C(y)}(x-y)
              -\int_D G_T(x,z)e_y(z)\,dz.
\tag{5}
\]
All integrals in that test are absolutely integrable by (4) and \(e_y\in L^1\). Off the diagonal the first \(x\)-derivative is given by differentiating the \(G_T\) factor in the integral, since \(e_y\) is smooth near \(x\ne y\) and the local first derivative singularity is integrable.

Write \(r=|x-y|\). For \(d\ge3\), split the integral in (5) at \(|x-z|=2r\) and then into dyadic annuli. The correction is \(O(1+|\log r|+r^{3-d})\) in value and \(O(1+|\log r|+r^{2-d})\) for its first derivative: the powers convolved have orders \((2,1)\) and \((1,1)\), respectively. On the inner ball this follows by scaling, since the two singularities are separated by unit distance after scaling; on each outer annulus the two distances are comparable. In \(d=2\) the value correction is \(O(1)\) by Hölder with local \(L^3\) for the logarithm and \(L^{3/2}\) for the inverse distance. The gradient correction is \(O(1+|\log r|^2)\): on the inner ball the product is \(r^{-2}\) times two separated integrable inverse distances with a logarithm near one, and its integral is \(O(1+|\log r|)\); on the outer annuli use \((1+|\log |x-z||)/|x-z|^2\). These errors are little-oh of the leading value and gradient respectively, in every dimension under consideration.

In particular, for any unit direction \(e\) and fixed interior \(x\), as \(r\downarrow0\),
\[
\nabla_x\log G_T(x,x+r e)
=\gamma_d(r)\frac{C(x)^{-1}e}{e^{\mathsf T}C(x)^{-1}e}
      +o(\gamma_d(r)),\qquad
\gamma_d(r)=
\begin{cases}
(d-2)/r,&d\ge3,\\
1/(r\log(1/r)),&d=2.
\end{cases}
\tag{6}
\]
Here \(\nabla_x\) always differentiates the first variable with the second held fixed; only then do we substitute \(x+r e\). The factor in (6) follows by differentiating the frozen constant-matrix expression and using \(C(y)\to C(x)\). A second immediate consequence of (5) is that if two principal matrices at \(x\) satisfy \(C_M(x)=s(x) C_L(x)\), their diagonal Green ratio tends to \(1/s(x)\) as \(y\to x\). In \(d\ge3\) the factor follows from \(s^{-d/2}\) times \(s^{(d-2)/2}\); in dimension two the determinant factor is \(s^{-1}\) and the logarithm changes by only a bounded term.

## 3. No opposite minors forces positive congruence

Assume that (3) fails for every quadruple in \(D\), or more generally in one specified interior ball \(O\). Denote the region by \(\mathcal U\). For every pair of distinct fixed poles \(y,z\in\mathcal U\), the ratios \(R_T(x)=G_T(x,y)/G_T(x,z)\), \(T=L,M\), have nonnegative products of differences at any two observation points in \(\mathcal U\) distinct from the poles: this is the negation of (3), after canceling positive factors. Taking the two observation points to be \(x,x+\varepsilon e\), dividing by \(\varepsilon^2\) and passing to the limit shows that
\[
F_x(y)-F_x(z),\quad J_x(y)-J_x(z),\qquad
F_x(y)=\nabla_x\log G_L(x,y),\quad J_x(y)=\nabla_x\log G_M(x,y)
\]
have nonnegative products of projections on every vector \(e\). When the first difference is nonzero this forces the second difference to be parallel to it: perturb any vector perpendicular to the first by small vectors to either side and apply the sign condition.

For fixed \(x\), the values of \(F_x\) contain a noncollinear triple by (6), using three nearby poles in directions \(e_1,e_2,-e_1\), where \(e_1,e_2\) are orthogonal. The three pairwise differences within the triple then share a single multiplier \(k(x)\), because two independent vectors and their difference must preserve parallel directions. This yields \(J_x=k(x)F_x+b(x)\) on the triple. For any other pole \(y\), at least two differences from its \(F_x(y)\) to anchors are independent, and \(J_x(y)-k(x)F_x(y)-b(x)\) is parallel to both, hence zero. By (6), taking the scalar product with the radial direction for poles \(x+r e\) and dividing by \(\gamma_d(r)\) now gives \(1=k(x)\): the scalar product of either matrix expression in (6) with \(e\) is one. It follows that the two anisotropic direction maps in (6) agree for every unit \(e\). This implies \(C_M(x)=s(x) C_L(x)\), because the linear map \(C_L(x)C_M(x)^{-1}\) takes every vector to a scalar multiple of itself, so is scalar. The factor \(s(x)=d^{-1}\operatorname{tr}(C_L(x)^{-1}C_M(x))\) is smooth and positive.

The relation \(J_x-F_x=b(x)\) says that \(\nabla_x\log Q(x,y)\), with \(Q=G_M/G_L\), does not depend on \(y\). Pick \(z\in\mathcal U\) and put \(H(x)=Q(x,z)\) for \(x\ne z\). For each \(y\ne z\), the ratio \(Q(x,y)/H(x)\) is constant on the connected punctured region \(\mathcal U\setminus\{y,z\}\). By the diagonal limit in §2 its value is \(1/(s(y)H(y))\). Symmetry gives \(s(x)H(x)^2=s(y)H(y)^2\). Therefore for all distinct \(x,y\in\mathcal U\), with the base pole included by continuity,
\[
G_M(x,y)=s(x)^{-1/2}s(y)^{-1/2}G_L(x,y).
\tag{7}
\]

If \(\mathcal U=D\), (7) is the inverse identity \(M^{-1}=M_{q^{-1}}L^{-1}M_{q^{-1}}\) for \(q=\sqrt s\), and hence (2); the smooth positive multipliers preserve the Dirichlet domain. If \(\mathcal U\) is the specified ball, (7) still implies the local coefficient identities. Indeed, away from its pole the right side solves the homogeneous equation for \(M_q L M_q\) at the \(x\) end. The actual kernel also solves the equation for \(M\), and these two operators have the same principal matrix \(C_M=q^2 C_L\). Their difference is multiplication by \(W-(q^2 V-q\,\operatorname{div}(C_L\nabla q))\), which must vanish at every point of the ball since the kernel is positive there. This proves the local implication too. In both cases the contrapositive supplies (3) when the congruence fails, concluding by §1.