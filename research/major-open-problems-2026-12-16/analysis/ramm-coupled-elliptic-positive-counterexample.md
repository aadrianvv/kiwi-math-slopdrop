# A counterexample to Ramm's coupled elliptic uniqueness problem

*December 18, 2026. Proof draft for independent review.*

[Ramm, *Three open problems in analysis*, March 2006, Problem 2](https://arxiv.org/pdf/math/0603631#page=2), also [*Some Open Problems in Analysis*, 2009, Problem 2](https://ajmaa.org/searchroot/files/pdf/v6n1/v6i1p15.pdf#page=2), asks whether \(Lu+av=0,\ Mv-bu=0\) with zero Dirichlet boundary conditions has only the trivial solution for real strictly positive selfadjoint second-order elliptic \(L,M\), smooth strictly positive couplings \(a,b\), and a smooth bounded domain with connected boundary in \(d>1\). He notes the known one-dimensional result. The author's [April 2025 follow-up](https://doi.org/10.17352/amp.000148) proves a constant-coupling case and repeats the question for variable couplings in dimension three; it does not prove the requested general assertion. Targeted searches for the exact variable-coupling problem and counterexamples did not locate a matching answer.

**Theorem.** The answer to the original problem is no. There are counterexamples on a bounded strongly convex planar domain with analytic boundary, with constant-coefficient uniformly elliptic real \(L,M\), and with strictly positive polynomial couplings \(a,b\).

## 1. A checkerboard negative eigenvalue before elliptic regularization

Work first in the square \(Q=(0,1)^2\). Write \(H=-d^2/dx^2+1\) with Dirichlet conditions on \((0,1)\), and \(S=H^{-1}\). Define bounded \(A_0=S\otimes I\), \(B_0=I\otimes S\) on \(L^2(Q)\). Their integral action is only in the first and second variable, respectively. Choose two disjoint open subintervals \(I_1<I_2\) with disjoint closures in \((0,1)\), and smooth nonnegative bumps \(p_i\) supported on \(\overline{I_i}\), positive inside \(I_i\). Put
\[
a_0(x,y)=p_1(x)p_1(y)+p_2(x)p_2(y),\qquad
b_0(x,y)=p_1(x)p_2(y)+p_2(x)p_1(y).
\]
Use \(M_c\) for multiplication by \(c\) and \(K_0=M_{a_0}B_0 M_{b_0}A_0\). This is compact: \(b_0\) is a finite sum of separated products \(\beta(x)\gamma(y)\), for each of which \(B_0 M_{\beta\otimes\gamma} A_0=(M_\beta S)\otimes(S M_\gamma)\) is the tensor product of compact operators. Its range is supported in the two diagonal squares \(V_i=I_i\times I_i\), up to null sets.

Restricted to \(L^2(V_1)\oplus L^2(V_2)\), it has only off-diagonal transitions. For \(h\) supported in \(V_i\), \(A_0\) keeps the \(y\)-coordinate in \(I_i\), so \(b_0\) keeps only the \(x\)-coordinate in \(I_j\), \(j\ne i\); \(B_0\) keeps \(x\) there and \(a_0\) then keeps \(y\) in \(I_j\). On \(V_j\times V_i\) the integral kernel is
\[
p_j(x)^2p_j(y)\,G(x,x')\,G(y,y')\,p_i(y'),
\quad (x,y)\in V_j,\ (x',y')\in V_i,
\]
where \(G(t,s)=\sinh(\min(t,s))\sinh(1-\max(t,s))/\sinh(1)\) is the positive one-dimensional Green kernel. Each pair of arguments is in separated intervals, so each \(G\) factor splits as a function of its output coordinate times a function of its input coordinate. Thus each off-diagonal block is rank one with a positive product kernel, of form \(h\mapsto\phi_j\ell_i(h)\), with \(\phi_j>0\) and a functional \(\ell_i\) given by a positive density on \(V_i\). On the two-dimensional range spanned by \(\phi_1,\phi_2\) the two off-diagonal entries \(\ell_1(\phi_1),\ell_2(\phi_2)\) are strictly positive, giving the two distinct eigenvalues
\[
\lambda_\pm=\pm\sqrt{\ell_1(\phi_1)\ell_2(\phi_2)}.
\]
In particular \(\lambda_-\) is algebraically simple on the **full** ambient space. Indeed \(K_0\) acts as zero on the quotient by the diagonal-square subspace, so any generalized eigenvector for \(\lambda\ne0\) lies in that subspace, by applying \((K_0-\lambda)^m\) on the quotient. Its restriction in turn acts as zero modulo its two-dimensional range; applying the same argument transfers the entire generalized eigenspace to the displayed matrix.

## 2. Norm-stable ellipticity and strictly positive couplings

For \(\epsilon>0\) let \(L_\epsilon=H_x+\epsilon H_y\), \(M_\epsilon=\epsilon H_x+H_y\) on the square, with Dirichlet conditions, and put \(A_\epsilon=L_\epsilon^{-1}\), \(B_\epsilon=M_\epsilon^{-1}\). These are strictly positive real selfadjoint elliptic operators and inverses. The sine-product basis diagonalizes all of the inverses and the limiting directional operators. If \(\lambda_m,\lambda_n\) are the eigenvalues of \(H\) in the two coordinates, the diagonal contractions \(C_\epsilon,D_\epsilon\) with entries
\[
\frac{\lambda_n}{\epsilon\lambda_m+\lambda_n},\qquad
\frac{\lambda_m}{\lambda_m+\epsilon\lambda_n}
\]
are real selfadjoint and converge strongly to \(I\) as \(\epsilon\downarrow0\). They give the exact identity
\[
B_\epsilon M_{b_0} A_\epsilon
=C_\epsilon\,(B_0 M_{b_0} A_0)\,D_\epsilon .
\tag{2}
\]
The middle factor is compact by the tensor calculation in §1. For a compact \(T\), if bounded selfadjoint contractions \(C_\epsilon,D_\epsilon\) tend strongly to \(I\), then \(\|C_\epsilon T D_\epsilon-T\|\to0\): the first error is at most \(\|(C_\epsilon-I)T\|\), and the second equals \(\|(D_\epsilon-I)T^*\|\), both tending to zero by uniform strong convergence on compact sets. Equation (2) therefore gives norm convergence to \(K_0\) after multiplication by \(a_0\); neither unsandwiched inverse needed norm convergence.

A simple isolated negative real eigenvalue persists under a sufficiently small real operator-norm perturbation. Choose a small symmetric complex disk about it contained in \(\{\Re z<0\}\); the contour resolvent and Riesz projection vary continuously and the rank remains one. Conjugation symmetry of the real operator forces the sole eigenvalue in that disk to be real. Fix sufficiently small \(\epsilon>0\) using this fact. Next add sufficiently small positive constants to both \(a_0,b_0\), and if desired uniformly approximate these strictly positive functions on \(\overline Q\) by real polynomials \(a,b\), preserving positivity and simplicity of the negative eigenvalue. All these are norm perturbations of bounded multiplication operators. Thus the product \(K=M_a B_\epsilon M_b A_\epsilon\) for a fixed \(\epsilon>0\) and strictly positive polynomial \(a,b\) has an isolated simple negative eigenvalue.

## 3. A smooth convex domain and a real nontrivial PDE solution

Choose smooth interior domains increasing to \(Q\), for example
\[
D_k=\left\{(x,y): (2x-1)^{2k}+(2y-1)^{2k}
+\frac{(2x-1)^2+(2y-1)^2}{k}<1\right\}.
\]
These are bounded and strongly convex with connected real-analytic boundaries: the defining polynomial has positive definite Hessian, its only critical point is the center at height zero, and height one is regular. Both coordinates are strictly between zero and one on \(D_k\); on that open square the defining polynomials decrease with \(k\) and tend pointwise to zero. In particular the \(H_0^1(D_k)\), extended by zero, have dense increasing union in \(H_0^1(Q)\).

For either fixed uniformly elliptic operator in §2, let \(\mathcal H=H_0^1(Q)\) with its form inner product, \(J:\mathcal H\to L^2(Q)\) the compact inclusion, and \(P_k\) the form-orthogonal projection onto the zero-extended \(H_0^1(D_k)\). The inverse on \(Q\) is \(JJ^*\), and the inverse on \(D_k\), applied by restriction and zero extension, is \(JP_kJ^*\) by the Dirichlet weak solution identity. Since \(P_k\to I\) strongly and \(J^*\) is compact, these inverses converge in operator norm. With the same polynomial multipliers, \(M_a B_{\epsilon,D_k}M_b A_{\epsilon,D_k}\) thus converges in norm (as an operator on \(L^2(Q)\)) to \(K\). Fix a large \(k\) and its simple real negative eigenvalue \(\lambda<0\). A real nonzero eigenfunction \(h\) exists by realness and simplicity and lies in \(L^2(D_k)\) since the product has range supported there. From now on use the unextended Dirichlet inverses \(A,B\) on \(D_k\).

Set \(t=-1/\lambda>0\),
\[
u=-A h,\qquad v=B M_b u.
\]
Then \(Lu=-h,\ Mv=bu\), and \(t a v=-t(M_a B M_b A)h=-t\lambda h=h\). Thus \(Lu+(t a)v=0\) and \(Mv-bu=0\). Both have zero Dirichlet boundary values by construction; elliptic regularity gives smoothness through the boundary by iteration, and \(u\ne0\) since \(h\ne0\). The scaled polynomial \(t a\) remains strictly positive, completing the original unrestricted counterexample.
