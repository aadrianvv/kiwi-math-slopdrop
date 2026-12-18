# The second Robin eigenvalue is not concave, even for smooth strictly convex domains

For a bounded domain \(\Omega\subset\mathbb R^d\), let \(\lambda_2(\Omega;\alpha)\) be the second eigenvalue, counting multiplicity, of \(-\Delta\) with the constant Robin condition \(\partial_\nu u+\alpha u=0\).

**Theorem.** In every dimension \(d\ge2\), for every three prescribed positive numbers \(a_1<a_2<a_3\), there is a bounded \(C^\infty\) strictly convex domain \(\Omega\) such that
\[
 \lambda_2(\Omega;a_2)
 <
 (1-t)\lambda_2(\Omega;a_1)+t\lambda_2(\Omega;a_3),
 \qquad t=\frac{a_2-a_1}{a_3-a_1}.
 \tag{1}
\]
In dimension two a thin convex trapezoid already suffices before smoothing and scaling. This refutes [Laugesen's 2019 Conjecture C, §2, p. 7](https://arxiv.org/pdf/1905.07658#page=7), repeated literally in [Oberwolfach Report 36/2023, p. 2099](https://publications.mfo.de/bitstream/handle/mfo/4070/OWR_2023_36.pdf?isAllowed=y&sequence=4#page=83). It does not concern concavity of the first eigenvalue, separately known by its Rayleigh principle, or the monotonicity of the spectral ratio (Conjecture B, addressed for a different class by [Dai–Sun, arXiv:2609.23544](https://arxiv.org/abs/2609.23544)). Laugesen's proof for boxes or a fixed odd symmetry branch is unaffected. Targeted literature and repository searches found no prior convex positive-parameter counterexample to C.

## 1. Thin trapezoid reduction at fixed nonzero slope

Let \(w_\eta(x)=1+\eta x\), \(0<x<1\), \(\eta>0\). Use
\[
 \Omega_{\varepsilon,\eta}=\{(x,y):0<x<1,\ 0<y<\varepsilon w_\eta(x)\}.
\]
For fixed \(\eta,\beta>0\), the eigenvalues \(\lambda_j(\Omega_{\varepsilon,\eta};\varepsilon\beta)\) converge as \(\varepsilon\downarrow0\) to the eigenvalues of the weighted one-dimensional form
\[
 q_{\eta,\beta}(f)=\int_0^1 w_\eta|f'|^2+2\beta\int_0^1 |f|^2,
 \qquad \|f\|_\eta^2=\int_0^1 w_\eta|f|^2,\quad f\in H^1(0,1). \tag{2}
\]
The endpoints in this form are Neumann, not Robin. Indeed pull back using \(y=\varepsilon z\) to the fixed trapezoid \(D_\eta=\{0<x<1,0<z<w_\eta(x)\}\), and divide both the form and the squared \(L^2\)-norm by \(\varepsilon\). The resulting numerator is
\[
 \int_{D_\eta}(|U_x|^2+\varepsilon^{-2}|U_z|^2)
 +\beta\int_0^1\big(|U(x,0)|^2+\sqrt{1+\varepsilon^2\eta^2}\,|U(x,w_\eta(x))|^2\big)\,dx
 +\varepsilon\beta\sum_{x=0,1}\int_0^{w_\eta(x)}|U(x,z)|^2\,dz .
 \tag{3}
\]
The last integrals are the vertical ends. The denominator is \(\int_{D_\eta}|U|^2\). Testing on subspaces of functions \(U(x,z)=f(x)\) proves the min–max upper limit for every fixed \(j\). For a sequence realizing the lower limit, take the first \(j\) orthonormal eigenfunctions in this normalization; their energies are bounded by the upper limit. All terms are nonnegative. Their fixed-domain \(H^1\) norms are bounded, and \(\partial_z U\to0\) in \(L^2\). Rellich compactness and compactness of the Lipschitz trace in \(L^2\) give strong \(L^2(D_\eta)\) and strong boundary trace convergence along a common subsequence. The limits are functions of \(x\) alone in \(H^1(0,1)\) (for example read them in the common rectangle \(0<z<1/2\)), orthonormal for \(\|\cdot\|_\eta\). Lower semicontinuity of \(\int |U_x|^2\) and convergence of the two wall integrals show (2) is no greater than the limiting energy on each linear combination of these eigenfunctions. The vertical ends may be dropped for this lower bound and vanish for the upper tests. Min–max on the limit \(j\)-space proves convergence. The same argument applies to a finite list of fixed \(\beta\)'s by choosing \(\varepsilon\) small for all of them.

## 2. Subtract an affine term, then take small slope

For a parameter \(b>0\) let \(\beta=b/\eta\), and subtract the affine term \(2b/\eta\) from the eigenvalues of (2). This replaces the numerator by
\[
 \int_0^1(1+\eta x)|f'|^2-2b\int_0^1 x|f|^2,\qquad
 \|f\|_\eta^2=\int_0^1(1+\eta x)|f|^2.
 \tag{4}
\]
In particular the potential term is exactly \(-2b x\) in the quadratic form, not just an expansion in \(x\), because the subtracted constant multiplies the weighted denominator. For each fixed \(b\) and fixed eigenvalue index, (4) converges as \(\eta\downarrow0\) to the Neumann Schrödinger problem
\[
 \mathcal L_b=-\frac{d^2}{dx^2}-2b x\quad\text{on }(0,1).
\]
For instance add \(2b+1\) times the respective squared norms to both forms to make them positive and coercive. The difference of the two positive forms is bounded by \(C_b\eta\|f\|_{H^1}^2\) and the squared norms agree within factors \(1,1+\eta\). Min–max gives convergence; only finitely many \(b\)'s are needed.

Let \(\gamma_2(b)\) be the second eigenvalue of \(\mathcal L_b\). It is analytic near zero by bounded perturbation of the simple Neumann eigenvalue \(\pi^2\). With \(e_0=1\), \(e_k=\sqrt2\cos(k\pi x)\) for \(k\ge1\), and \(A_k=\langle e_k,x e_1\rangle\), the simple-eigenvalue perturbation formula gives
\[
 \frac{\gamma_2''(0)}2
 =\frac4{\pi^2}\left(A_0^2-\sum_{k\ge2}\frac{|A_k|^2}{k^2-1}\right)>0.
 \tag{5}
\]
To check the sign without infinite summation, \(A_0=-2\sqrt2/\pi^2\), \(A_1=1/2\), and
\(\sum_{k\ne1}|A_k|^2=\|(x-1/2)e_1\|_2^2\le1/4\).
Thus the bracket is at least \((4/3)(8/\pi^4)-1/12>0\), since \(\pi^4<128\). Formula (5) follows also by differentiating the eigenvalue equation twice, with the first eigenvector derivative orthogonal to \(e_1\), and expanding in the Neumann basis.

By continuity of the second derivative \(\gamma_2\) is strictly convex throughout a small positive interval. Choose \(b_j=s_0 a_j\) for a fixed \(s_0>0\) small enough that all three lie in this interval, and use the same interpolation coefficient \(t\) as in (1). The strict Jensen gap persists first for (4) at a sufficiently small fixed \(\eta>0\). Adding back \(2b/\eta\) leaves the gap unchanged. It then persists for the eigenvalues of the single domain \(\Omega_{\varepsilon,\eta}\) at parameters \(\alpha_j=\varepsilon b_j/\eta\), by §1 at sufficiently small fixed \(\varepsilon>0\). All three test parameters are strictly positive. Last, scaling this domain by \(s=\varepsilon s_0/\eta\) converts them to \(a_j\), since \(\lambda_j(s\Omega;\alpha)=s^{-2}\lambda_j(\Omega;s\alpha)\). Equivalently defer this last scaling until after the higher-dimensional and smoothing steps.

## 3. Higher dimensions and strict smooth convexity

For \(d>2\), before scaling take the products \(\Omega_{\varepsilon,\eta}\times(0,\ell)^{d-2}\) with a fixed small \(\ell>0\). Keep the three \(b_j\)'s and the already chosen \(\eta\) fixed, and let \(\varepsilon\downarrow0\) as in §2. The planar spectral gaps at the three \(\alpha_j\)'s are bounded uniformly, by the limits in §1. Choose \(\ell\) with \(\pi^2/\ell^2\) strictly larger than a common bound. The Robin interval gap approaches \(\pi^2/\ell^2\) as \(\alpha_j\to0\). By separation into tensor products, at all three parameters the second product eigenvalue is the second planar eigenvalue plus \((d-2)\lambda_1((0,\ell);\alpha_j)\). The latter added term tends to zero, whereas the planar Jensen gap has the positive limit already obtained at fixed \(\eta\); it cannot prevent persistence. Choosing a sufficiently small single \(\varepsilon>0\) and applying the same scaling proves (1) on a convex polytope in every dimension.

For completeness the strict violation persists under smooth strictly convex approximation. The following continuity fact suffices: Hausdorff convergence of full-dimensional convex bodies to a full-dimensional convex body gives convergence of every fixed Robin eigenvalue of their interiors at each fixed positive parameter. Translate to put zero in their common interior and take radial parametrizations \(F_j(x)=\rho_j(x/|x|)x\) of the unit ball. The maps and inverses are uniformly Lipschitz: the bodies lie between two fixed positive-radius concentric balls and the homogeneous gauges are convex and uniformly Lipschitz on bounded sets. The \(\rho_j\) converge uniformly, with their angular derivatives converging almost everywhere. Indeed the homogeneous gauges converge locally uniformly; gradients of convex functions converge wherever all those gradients exist and the limiting function is differentiable, by the supporting inequalities. Polar integration of this statement gives the angular assertion. Thus the pulled-back volume weights converge uniformly, and the boundary weights and the uniformly elliptic Dirichlet energy matrices converge boundedly almost everywhere on the respective fixed spheres and balls. The latter weights are \(\rho_j^d\) for volume and \(\rho_j^{d-1}(1+|\nabla_S\log\rho_j|^2)^{1/2}\) for the boundary. For the energy matrix \(A_j\), weak lower semicontinuity along a bounded \(H^1\) sequence follows from
\(\int A_j\nabla v_j\cdot\nabla v_j\ge 2\int g\cdot\nabla v_j-\int A_j^{-1}g\cdot g\)
for every fixed \(g\in L^2\), taking limits then \(g=A\nabla v\). The compact trace gives strong \(L^2\) boundary convergence along subsequences. Fixed finite-dimensional test spaces give the upper min–max limit and compactness of the first \(j\) eigenfunctions gives the lower one, exactly as in §1. This proves the continuity fact.

Approximate the support function of the fixed convex polytope by smooth averaging under rotations near the identity, and add a vanishing positive constant. The average is again a support function, and the added ball makes the smooth spherical support Hessian plus the support times the identity strictly positive. These support functions converge uniformly to the original and give \(C^\infty\) positively curved domains. The strict three-point inequality survives by the continuity fact at its three fixed positive parameters, completing (1).