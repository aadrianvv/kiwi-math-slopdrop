# Ramm's uniqueness problem: the exact fixed Schrödinger-pair criterion

*December 18, 2026. Stronger companion to the ball barrier construction.*

**Theorem.** Let \(D\subset\mathbb R^d\), \(d\ge2\), be any bounded connected smooth domain. Fix any two nonnegative real \(C^\infty(\overline D)\) potentials \(V,W\). Let \(L=-\Delta+V\), \(M=-\Delta+W\) with zero Dirichlet boundary condition. Then
\[
Lu+a v=0,\qquad Mv-bu=0,\qquad u|_{\partial D}=v|_{\partial D}=0
\tag{1}
\]
has only the zero solution for **every** pair of strictly positive real polynomial couplings \(a,b\) if and only if \(V=W\). If \(V\ne W\), the failure can also be witnessed by strictly positive smooth couplings each constant outside any prescribed interior ball on which \(V\) and \(W\) differ. No changes to either prescribed operator are made. The solution is real and smooth up to the boundary.

The counterexample answers [Ramm, March 2006, Problem 2, p. 2](https://arxiv.org/pdf/math/0603631#page=2), also printed in [2009, §2](https://ajmaa.org/searchroot/files/pdf/v6n1/v6i1p15.pdf#page=2). It answers the variable-coupling question in the [April 2025 restatement, end of §2](https://www.mathematicsgroup.com/articles/AMP-8-248.php), whose positive theorem assumes constant couplings. The equality case \(L=M\) was already known, as Ramm explicitly says. This is the same problem as the first checkerboard and ball barrier constructions, now for every prescribed distinct pair in the common-Laplacian class. It makes no claim in dimension one or for arbitrary distinct principal parts. Targeted exact-question, fixed-pair uniqueness, Green-cross-ratio and competing-repository searches found no prior argument of this scope.

## 1. A negative product of two Green minors suffices

Write \(A=L^{-1}\), \(B=M^{-1}\), and let \(G_V,G_W\) be their symmetric Green kernels, smooth and strictly positive off the diagonal by elliptic regularity and the maximum principle. For a bounded function \(c\) write \(M_c\) for multiplication by \(c\). We will find four distinct interior points \(x_1,x_2,y_1,y_2\) with
\[
\det[G_V(x_i,y_j)]_{i,j=1}^2\;\det[G_W(x_i,y_j)]_{i,j=1}^2<0.
\tag{2}
\]

Suppose first that such points are found. Let \(X_i,Y_j\) be disjoint balls of the same radius \(\varepsilon\) around \(x_i,y_j\), respectively, of common volume \(\nu_\varepsilon\), and use temporary multipliers
\[
a_\varepsilon=\nu_\varepsilon^{-1}\sum_i1_{X_i},\qquad
b_\varepsilon=\nu_\varepsilon^{-1}\sum_j1_{Y_j}.
\]
The range of \(K_\varepsilon=M_{a_\varepsilon} B M_{b_\varepsilon} A\) is supported in \(X_1\cup X_2\). On this supported space use the two patch probability measures \(dz/\nu_\varepsilon\) and identify each patch by translation and scaling with the unit ball carrying normalized Lebesgue measure. (The supported norm differs from the original \(L^2\) norm by a single scalar, so spectra are unchanged.) For output \(x\in X_i\) and input \(z\in X_k\), the block kernel relative to the input patch probability measure is exactly
\[
\sum_{j=1}^2\int_{Y_j}G_W(x,y)G_V(y,z)\,\frac{dy}{\nu_\varepsilon}.
\]
All \(x,y\) and \(y,z\) pairs stay away from the diagonal. After rescaling the displayed kernels converge uniformly, hence in Hilbert–Schmidt and operator norm on the fixed two-patch space, to their constant values \(F_{ik}=\sum_jG_W(x_i,y_j)G_V(y_j,x_k)\). The limiting operator kills the functions of mean zero on each patch and acts on patch constants by the two-by-two matrix \(F\). By symmetry of \(G_V\), (2) gives \(\det F<0\). This real matrix has two nonzero simple real eigenvalues of opposite signs.

Take a sufficiently small disk centered at the negative eigenvalue and contained in the left half-plane. Riesz projection continuity in operator norm gives a rank-one projection in the disk for all sufficiently small \(\varepsilon\); reality makes its sole eigenvalue real. It is simple also in all of \(L^2(D)\): the range is supported on the patches, the induced operator on the quotient is zero, and any generalized vector at a nonzero eigenvalue therefore lies in the supported space.

Fix one such \(\varepsilon\). Smooth the two step functions by convolution, extend them by zero first, and add a small strictly positive constant to each. These approximations are uniformly bounded and converge pointwise almost everywhere to the step functions as the smoothing and added constants go to zero. Thus the multiplication operators converge strongly. The respective multiplication errors are immediately followed on the right in the full product by the compact operators \(A\) and \(B M_{b_\varepsilon} A\), using the decomposition
\[
M_{a'}B M_{b'} A-M_{a_\varepsilon}B M_{b_\varepsilon} A
=M_{a'} B(M_{b'}-M_{b_\varepsilon}) A
 +(M_{a'}-M_{a_\varepsilon})B M_{b_\varepsilon} A .
\]
The convergence of the product is in operator norm. If the four points lie in a specified interior ball, the smooth parts may be supported in that ball, so each coupling is constant outside it. Uniform real polynomial approximation on the compact closure of \(D\) is then possible by Stone–Weierstrass; choose the uniform errors smaller than half the positive lower bounds, and small enough to retain the simple real negative eigenvalue. The operators \(A,B\) stay fixed throughout.

For either resulting smooth or polynomial product \(M_a B M_b A\), let \(h\ne0\) be a real eigenfunction at a negative eigenvalue \(\lambda\). Set \(u=-Ah,\ v=B M_b u\). Then \(Mv=b u\) and \(a v=-\lambda h\). Replacing \(a\) by the positive function \(-a/\lambda\) gives (1), with \(u\ne0\), and preserves polynomial or smooth constant-off-the-ball character. Smoothness of the real pair up to the boundary then follows from the Dirichlet elliptic bootstrap.

If \(A=B\), on the other hand, the compact product \(M_a A M_b A\) is similar to the nonnegative selfadjoint operator
\[
M_{\sqrt a} A M_b A M_{\sqrt a}
\]
for any strictly positive continuous \(a,b\) on \(\overline D\). Here \(M_{\sqrt a}\) is boundedly invertible. A nonzero solution of (1) would give a \(-1\) eigenvector \(h=-Lu=a v\ne0\), which is impossible. This establishes the positive direction independently.

## 2. Diagonal normalization, including the differentiated two-dimensional case

For any interior point \(x\), write \(r=|x-y|\). As \(y\to x\) the two kernels have the same leading free-space singularity:
\[
\begin{array}{ll}
G_U(x,y)=c_d r^{2-d}(1+o(1)),&
\nabla_x\log G_U(x,y)=(2-d)(x-y)/r^2+o(1/r),\quad d\ge3,\\[1mm]
G_U(x,y)=(2\pi)^{-1}\log(1/r)+O(1),&
\nabla_x\log G_U(x,y)=-(x-y)/(r^2\log(1/r))
     +o(1/(r\log(1/r))),\quad d=2 ,
\end{array}
\tag{3}
\]
where \(U=V\) or \(W\). We give the local estimates to make the derivative in the first variable precise.

For the Dirichlet Laplacian, \(G_0(x,y)\) is the free fundamental solution minus its harmonic boundary correction. When \(x,y\) lie in a fixed compact interior ball, the harmonic correction and its first \(x\)-derivative are uniformly bounded, by the maximum principle for the boundary data and the interior harmonic gradient estimate. Globally \(0<G_U(z,y)\le G_0(z,y)\le C|z-y|^{2-d}\) for \(d\ge3\), or \(C\log(R/|z-y|)\) in dimension two with \(R>\max(1,\operatorname{diam}D)\), by positivity and comparison. For \(x\) in a smaller interior ball, \(|\nabla_xG_0(x,z)|\le C(1+|x-z|^{1-d})\) for all \(z\): near \(x\) use the preceding correction, and outside its neighborhood use the interior harmonic gradient estimate applied in a ball about \(x\) disjoint from \(z\), where the global bounds bound the harmonic function uniformly.

The resolvent identity gives, off the diagonal,
\[
G_0(x,y)-G_U(x,y)=\int_DG_0(x,z)\,U(z)G_U(z,y)\,dz.
\]
Its first \(x\)-derivative is given by differentiating \(G_0\); locally near \(x\ne y\) the forcing is smooth and the singular first derivative is integrable, while the remaining integral can be differentiated away from \(x\). For \(d\ge3\) convolution of two local powers \(|x-z|^{a-d}|z-y|^{b-d}\) for \(a,b>0\), \(a,b<d\), bounds the correction by \(O(1+|\log r|+r^{a+b-d})\): scale the ball \(|z-x|\le2r\) by \(r\), and sum annuli outside it. Use \((a,b)=(2,2)\) for the value and \((1,2)\) for the derivative; both are little-oh of the leading corresponding fundamental-solution terms. For \(d=2\) the two convolution errors are uniformly bounded by Hölder: logarithms have every finite local \(L^p\) norm, and \(|x-z|^{-1}\) belongs uniformly to local \(L^{3/2}\). This proves (3) in both cases. In particular the ratio \(G_W(x,y)/G_V(x,y)\) tends to one at the diagonal.

## 3. Agreement in every cross-ratio order forces equality of potentials

Work inside any open ball \(O\Subset D\) on which \(V,W\) differ somewhere. Suppose that (2) never holds for four distinct points in \(O\). For fixed distinct \(y,z\in O\), the determinant order reads
\[
\big(R_V(x_1)-R_V(x_2)\big)\big(R_W(x_1)-R_W(x_2)\big)\ge0,\qquad
 R_U(x)=\frac{G_U(x,y)}{G_U(x,z)},
\tag{4}
\]
for \(x_1,x_2\in O\setminus\{y,z\}\). The omitted factors from expanding the two determinants are strictly positive. Set \(x_1=x\), \(x_2=x+\epsilon e\), divide by \(\epsilon^2\) and let \(\epsilon\to0\). For any fixed \(x\in O\) the two vectors
\[
A_x(y)-A_x(z),\qquad B_x(y)-B_x(z),\qquad
A_x(y)=\nabla_x\log G_V(x,y),\quad B_x(y)=\nabla_x\log G_W(x,y)
\]
have nonnegative product of their projections onto every direction \(e\); the division by \(R_U(x)\) to take logs is positive. If the first vector is nonzero, the second is a scalar multiple of it: perturb a vector orthogonal to the first on either side, and the projection test forces its projection onto the second to be zero. The scalar is nonnegative.

Fix \(x\). Equation (3) shows that the values \(A_x(y)\) include a noncollinear triple: take \(y-x\) to be the same sufficiently small length along \(e_1,e_2,-e_1\). Comparing the three differences on this triple, the two independent edge vectors and the triangle relation force their scalars to be identical. Write this scalar \(k(x)\), and the corresponding affine translation \(b(x)\). For any other \(y\), at least two differences between \(A_x(y)\) and the three anchor values are linearly independent. Thus \(B_x(y)-(k(x) A_x(y)+b(x))\) is parallel to each of those two vectors, and is zero. We have \(B_x(y)=k(x) A_x(y)+b(x)\) for all \(y\ne x\) in \(O\). As \(y\to x\) along a fixed ray, the common divergent leading gradient in (3) forces \(k(x)=1\). Thus the gradient in \(x\) of \(\log(G_W(x,y)/G_V(x,y))\) is independent of \(y\).

To integrate this statement, choose \(z\in O\), and set \(H(x)=G_W(x,z)/G_V(x,z)>0\) for \(x\ne z\). For each \(y\ne z\), the ratio \((G_W(x,y)/G_V(x,y))/H(x)\) is constant in \(x\in O\setminus\{y,z\}\), a connected set because \(d\ge2\). Its value as \(x\to y\) is \(1/H(y)\) by (3). Hence \(G_W(x,y)/G_V(x,y)=H(x)/H(y)\). Both kernels are symmetric, so \(H(x)/H(y)=H(y)/H(x)\); positivity implies that \(H\) is constant. The kernels agree in \(O\) off the diagonal, including at \(z\) by continuity (or the diagonal limit of \(H\)). For any \(x\in O\), use a pole distinct from \(x\). Its common positive kernel solves each homogeneous Schrödinger equation locally at \(x\); subtraction gives \((V(x)-W(x))G_V(x,y)=0\). This contradicts the choice of \(O\). Consequently (2) holds in every such ball, and §1 proves the claimed fixed-pair criterion.