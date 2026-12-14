# The Euclidean sphere is a saddle for Busemann surface area in dimension three

Research draft. Proposed proof, pending independent review.

## 1. Question and statements

For an origin-symmetric convex body \(K\subset\mathbb R^n\), write
\[
 A_K(u)=|K\cap u^\perp|_{n-1},\qquad
 \beta(K)=\kappa_{n-1}\int_{S^{n-1}}\frac{dS_K(u)}{A_K(u)},
 \qquad \kappa_j=|B_2^j|.
\]
Here \(dS_K\) is the usual, not probability-normalized, surface area measure. Thus \(\beta\) is the Busemann area of the unit sphere in the norm with unit ball \(K\); this is not Holmes–Thompson area. We have \(\beta(B_2^n)=n\kappa_n\). The quotient is linearly invariant: the surface area element at normal \(u\) transforms under \(T\) by \(|\det T|\,|T^{-t}u|\), and the same factor applies to the central section at the corresponding unit normal \(T^{-t}u/|T^{-t}u|\).

[Busemann–Petty (1956), Problem 7, pp. 91–92](https://doi.org/10.7146/math.scand.a-10457) ask for the minimizer of \(\beta/\kappa_{n-1}\). [Álvarez Paiva–Thompson (2004), *Volumes on Normed and Finsler Spaces*, p. 39, after Theorem 6.13](https://library.slmath.org/books/Book50/files/02AT.pdf#page=39) record the conjecture for \(n\ge3\) that the minimum is \(n\kappa_n\), noting that the rhombic dodecahedron also has the Euclidean value in dimension three. The first result below refutes this conjectured **value**. The version attributed to Thompson by [Mustafaev (2006), p. 2](https://emis.de/ft/14341#page=2) is stated for \(n>3\); it is **not** refuted here. We neither identify the global three-dimensional minimizer nor prove the global conjecture for \(n>3\).

**Theorem 1.** In \(\mathbb R^3\), for every sufficiently small nonzero real \(t\) the support function
\[
 h(u)=1+t P_6(u_3),\qquad
 P_6(z)=(231z^6-315z^4+105z^2-5)/16
\]
defines a real-analytic, positive-curvature, origin-symmetric body of revolution \(K_t\) with
\[
  \frac{\beta(K_t)}{4\pi}=1-\frac{231}{832}t^2+O(|t|^3)<1 .
\]
One can instead take \(h(u)=1+t\sum_{i=1}^3 P_6(u_i)\) to get a strict counterexample invariant under all signed permutations. Modulo linear transformations the second variation at the ball has negative space of dimension 13, exactly the degree-six spherical harmonics, and is strictly positive in the remaining harmonic degrees.

**Theorem 2.** In each \(n\ge4\) ellipsoids are strict local minimizers modulo linear transformations in the \(C^2\) topology of support functions. More precisely, for \(h_K\) sufficiently close to 1 in \(C^2(S^{n-1})\), there is an invertible \(T\) close to the identity such that \(f=h_{TK}-1\) has its degree-zero and degree-two spherical harmonics zero, and
\[
      \frac{\beta(K)}{n\kappa_n}\ \ge\ 1+c_n\|f\|_{H^1}^2,\qquad c_n>0.
\]
This assertion is local in a differentiable topology, not a Hausdorff-neighborhood theorem.

## 2. Uniform second-order formula

Put \(m=n-1\), let \(d\sigma\) denote uniform probability on \(S^m\), and let \(R\) denote the normalized Funk transform (equatorial average). Write \(\int\) without a measure for integration against \(\sigma\). The transform preserves integrals by rotation invariance, is an \(L^2\) contraction by Jensen, and contracts the \(H^1\) norm as well: it commutes with infinitesimal rotations, whose squared derivatives sum to the squared spherical gradient. For \(h=1+f\) with \(\delta=\|f\|_{C^2}\) small, put
\[
 B=\nabla^2 f+f\,{\rm Id},\qquad D={\rm tr}(B)=(\Delta+m)f.
\]
The Hessian is spherical and the Laplacian has nonpositive spectrum. Since \(I+B>0\) and \(h>0\), \(h\) is the support function of a positive-curvature body (the homogeneous extension is convex), with inverse Gauss map \(u\mapsto h(u)u+\nabla f(u)\). Write \(\rho\) for its radial function. By the surface area formula in these coordinates, and polar integration in each section,
\[
 \frac{\beta(K)}{n\kappa_n}=\int\frac{\det(I+B)}{R(\rho^m)} .
 \tag{1}
\]
All error constants below may depend on \(n\).

We claim the following uniform expansion:
\[
 \frac{\beta(K)}{n\kappa_n}
 =1+\frac12\int|\nabla f|^2
       -m\int (Rf)D +m^2\int(Rf)^2
       +O(\delta\|f\|_{H^1}^2).
 \tag{2}
\]
In particular, no bound on the ratio of the second-derivative energy to the first-derivative energy is needed.

First, for \(\theta\in S^m\),
\[
 \rho(\theta)=1+f(\theta)-\tfrac12|\nabla f(\theta)|^2
                         +O(\delta |\nabla f(\theta)|^2),\qquad
 |\nabla\rho(\theta)-\nabla f(\theta)|\le C\delta|\nabla f(\theta)|.
 \tag{3}
\]
Indeed, minimize \(h(u)/\langle u,\theta\rangle\) over the open positive hemisphere. The minimizer is unique by smoothness of the strictly convex body. In geodesic coordinates \(z=\exp_\theta^{-1}u\) the minimum is near 0, first within \(O(\sqrt\delta)\) by comparison with \(u=\theta\). Throughout that neighborhood the Hessian in \(z\) is \(I+O(\delta)\), from the factor \(1/\cos|z|\) and the \(C^2\) bound on \(f\). Thus \(z=-\nabla f(\theta)+O(\delta|\nabla f(\theta)|)\), yielding the value estimate by Taylor's formula. Differentiating in \(\theta\) at the minimizing \(u\) gives \(-\rho(\theta)(\tan|z|/|z|)z\), with the continuous convention at 0. This proves (3).

Set \(a=R(\rho^m)-1\), \(g=(1+a)^{-1}-1\). Formula (3), the contraction properties, and the chain rule give
\[
 \begin{split}
 &\|a\|_\infty+\|g\|_\infty\le C\delta,\qquad
 \|a\|_{H^1}+\|g\|_{H^1}\le C\|f\|_{H^1},\\
 &\|a-mRf\|_{H^1}+\|g+mRf\|_{H^1}\le C\delta\|f\|_{H^1},\\
 &\int a=m\int f+\tfrac{m(m-1)}2\int f^2-\tfrac m2\int|\nabla f|^2
                 +O(\delta\|f\|_{H^1}^2).
 \end{split}
 \tag{4}
\]
In particular \(\int g=-\int a+m^2\int(Rf)^2+O(\delta\|f\|_{H^1}^2)\) by expansion in \(a\).

For the determinant let \(e_j(B)\) denote the elementary symmetric polynomials, \(e_0=1\), and \(N_{j-1}=\partial e_j/\partial B\) their Newton tensors. We use
\[
 j e_j(B)=N_{j-1}:B,\qquad
 {\rm tr}(N_{j-1})=(m-j+1)e_{j-1}(B),\qquad
 {\rm div}(N_{j-1})=0 .
\]
The first two identities follow by homogeneity and expansion in eigenvalues. For the last, \(B\) satisfies the Codazzi equations \(\nabla_i B_{k\ell}=\nabla_k B_{i\ell}\) by the curvature tensor of the unit sphere, the \(fI\) term canceling the commutator on \(\nabla f\). Differentiate the recursion \(N_j=e_j I-N_{j-1}B\) starting from \(N_0=I\); the remaining derivative of \(B\) contracts by Codazzi to \(\nabla e_j\). These identities can first be applied for smooth \(f\), with the resulting integrated formulas passing by \(C^2\) approximation. Integration by parts gives
\[
 j\int b\, e_j(B)=-\int N_{j-1}(\nabla b,\nabla f)
            +(m-j+1)\int b f e_{j-1}(B).
\]
Hence
\[
 \left|\int b\, e_j(B)\right|
          \le C\delta^{j-1}\|b\|_{H^1}\|f\|_{H^1},\qquad
 j\int e_j(B)=(m-j+1)\int f e_{j-1}(B).
 \tag{5}
\]
The first estimate works for \(j\ge1\); the second with the first gives \(O(\delta\|f\|_{H^1}^2)\) for \(\int e_j\) when \(j\ge3\). Further, \(\int e_2=(m-1)\int f D/2\). Consequently (1) equals
\[
 1 + m\int f+\tfrac{m-1}{2}\int fD
        +\int g -m\int(Rf)D + O(\delta\|f\|_{H^1}^2);
\]
here (5) handles both the product with \(g\) for \(j\ge2\) and the error in replacing \(g\) by \(-mRf\) for \(j=1\). Substitution from (4) and one more integration by parts prove (2).

## 3. Signs and normalization

On harmonics of degree \(\ell=2k\), the eigenvalues of \(-\Delta\) and \(R\) are respectively
\[
 \lambda_\ell=\ell(\ell+m-1),\qquad
 r_\ell=(-1)^k\prod_{i=0}^{k-1}\frac{2i+1}{m+2i}.
\]
For the latter formula average a harmonic about a pole, obtaining its value at the pole times the normalized zonal harmonic. Its equatorial value is the ratio of Gegenbauer values at 0 and 1: expanding \((1-2zt+t^2)^{-(m-1)/2}\) at these two points gives the displayed product. Evenness excludes odd harmonics. Thus each degree contributes in (2) its squared \(L^2\) norm times
\[
 q_\ell=\tfrac12\lambda_\ell +m(\lambda_\ell-m) r_\ell+m^2 r_\ell^2.
 \tag{6}
\]
One has \(q_0=q_2=0\). For \(\ell\ge4\) with \(r_\ell>0\), \(q_\ell\ge\lambda_\ell/2\). When \(m\ge3\) and \(\ell\ge6\), \(m|r_\ell|\le15/((m+2)(m+4))\le3/7\), so \(q_\ell\ge\lambda_\ell/14\). When \(m=2\) and \(\ell\ge10\), \(2|r_\ell|\le126/256<1/2\), again giving positivity. But for \(m=2,\ell=6\),
\[
 \lambda_6=42,\qquad r_6=-5/16,\qquad
 q_6=21-25+25/64=-231/64 .
\]
The squared norm of \(P_6(u_3)\) is \(1/13\) by Legendre orthogonality. The signed-permutation-invariant sum is nonzero since it is \(3/8\) at \(u=e_1\). This verifies Theorem 1, including the saddle assertion since the real degree-six space in three dimensions has dimension \(2\cdot6+1\).

Finally let \(T=I+M\), \(M\) symmetric and small. Project \(h_K(T^t u)-1\), with homogeneous extension understood, onto degrees zero and two. At \(h_K=1, M=0\) the derivative in \(M\) is \(u\mapsto u^t M u\), an isomorphism onto this space. The implicit function theorem therefore gives the stated normalization continuously near the ball (the projection map is \(C^1\) with \(h_K\) in \(C^2\)). The normalized support function remains \(C^2\)-close to 1. For \(n\ge4\), (6) now controls the squared \(H^1\) norm uniformly from below on the remaining degrees, so the error in (2) is absorbed for sufficiently small \(\delta\). Linear invariance proves Theorem 2.

### Exact coefficient check

Run `node check-coefficient.js` in this directory to integrate the monomials of the degree-six perturbation exactly, directly from (1).
