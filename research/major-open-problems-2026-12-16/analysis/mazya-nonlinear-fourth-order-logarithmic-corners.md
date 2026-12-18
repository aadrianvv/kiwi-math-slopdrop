# Logarithmically rotating corners for a fully coercive nonlinear fourth-order energy

Research proof, 18 December 2026. Independently checked within the project; not externally refereed.

**Theorem.** In the planar right sector \(S=\{0<r<1,\ |\theta|<\pi/4\}\), consider the vector-valued variational integral
\[
 {\cal E}_p(U)=\frac1p\int_S (|D^2U|^2+|\Delta U|^2)^{p/2},
 \qquad U:S\longrightarrow\mathbb R^2 .
\]
For all \(p\) in an open interval containing \(2\), there is a nonzero minimizer in its trace class \(U+W^{2,p}_0(S;\mathbb R^2)\) which is clamped on both straight sides and has the exact form
\[
       U(r,\theta)=r^{a(p)}\,R_{b(p)\log r}\,\Psi_p(\theta),
           \qquad 3<a(p)<4,\quad b(p)>0 .
\]
Here \(R\) denotes rotation in the target. In particular, even for \(p\ne2\) these fourth-order variational solutions cannot have a nonzero leading profile \(r^\mu\Phi(\theta)\) with a real exponent and a fixed angular function. The energy is strictly convex in the entire Hessian and has standard \(p\)-ellipticity, not merely convexity in its trace.

This is a counterexample to a literal universal real single-power analogue of (6.1) for vector-valued fourth-order variational equations, in the direction of [Maz'ya 2018, Problem 47, p.26](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=26). The problem notes the absence of a higher-order analogue rather than stating that every such analogue must be a single real power. The result does not classify corner asymptotics or settle the scalar fourth-order or second-order system questions.

## 1. The nonlinear angular shooting equation

Identify the target with \(\mathbb C\), and write \(U=r^\lambda\psi(\theta)\), where \(\lambda=a+ib\) and \(r^\lambda=e^{\lambda\log r}\). In the orthonormal polar frame the three entries of \(D^2U/r^{\lambda-2}\) are
\[
       h_{rr}=\lambda(\lambda-1)\psi,\qquad
       h_{r\theta}=(\lambda-1)\psi',\qquad
       h_{\theta\theta}=\psi''+\lambda\psi .
\]
Let \(h\) be this symmetric tensor and \(G=|h|^2+|\operatorname{tr}h|^2\), where \(|h|^2\) counts the mixed entry twice. The Euler stress, viewed as a symmetric tensor with values in the target, has polar entries \(r^\gamma s_{ij}\), where
\[
 \gamma=(p-1)(\operatorname{Re}\lambda-2)+i\operatorname{Im}\lambda,\qquad
 s=G^{(p-2)/2}(h+(\operatorname{tr}h)I).
\]
This is just positive homogeneity in amplitude and equivariance under target rotations. The first divergence has angular components \((\gamma+1)s_{rr}+s'_{r\theta}-s_{\theta\theta}\) and \((\gamma+2)s_{r\theta}+s'_{\theta\theta}\), with common factor \(r^{\gamma-1}\). Consequently the fourth-order Euler equation is equivalent to
\[
      s''_{\theta\theta}+2(\gamma+1)s'_{r\theta}
                      +\gamma(\gamma+1)s_{rr}-\gamma s_{\theta\theta}=0.      \tag{1}
\]
The leading real two-by-two coefficient multiplying \(\psi^{(4)}\) is \(D_{\psi''}s_{\theta\theta}\). It is positive definite wherever \(h\ne0\): it is the restriction of the Hessian of the energy density to variations in the \(\theta\theta\) entry. In fact \(M\mapsto(M,\operatorname{tr}M)\) is injective with bounded inverse on its image, and the Hessian of \(|X|^p/p\) at \(X\ne0\) has eigenvalues between \(\min(1,p-1)|X|^{p-2}\) and \(\max(1,p-1)|X|^{p-2}\). This also proves full \(p\)-ellipticity. Thus (1) is a smooth real first-order ODE system in the four complex angular jets near any compact reference trajectory with nonzero Hessian. It is invariant under \(\theta\mapsto-\theta\), so \(\psi'(0)=\psi'''(0)=0\) gives an even solution by uniqueness.

## 2. Persistence of a nonreal clamped root

Set \(\alpha=\pi/4\). At \(p=2\) the Euler operator is \(2\Delta^2\). The even family away from repeated exponents is \(A\cos(\lambda\theta)+B\cos((\lambda-2)\theta)\). Define the two endpoint columns \(c_\nu=(\cos(\nu\alpha),-\nu\sin(\nu\alpha))^T\). Then
\[
 D(\lambda)=\det(c_\lambda,c_{\lambda-2})
       =\sin(2\alpha(\lambda-1))+(\lambda-1)\sin(2\alpha).                 \tag{2}
\]
This is the classical even clamped determinant, credited below. To record a simple root explicitly, put \(z=2\alpha(\lambda-1)=x+iy\) and \(\kappa=2/\pi\). For \(y>0\) choose \(x(y)\in(\pi,3\pi/2)\) with \(\cos x(y)=-\kappa y/\sinh y\). The continuous function \(-\sin x(y)\cosh y-\kappa x(y)\) is negative at its \(y=0\) limit since \(\kappa x>2\), and positive for large \(y\). Its zero solves \(\sin z+\kappa z=0\). The complex derivative \(\cos z+\kappa\) has strictly positive imaginary part since \(-\sin x\sinh y>0\). Therefore the corresponding \(\lambda_0\) is simple, \(3<\operatorname{Re}\lambda_0<4\) and \(\operatorname{Im}\lambda_0>0\).

At the root, both columns are nonzero and there is a complex \(A_0\) with \(A_0c_{\lambda_0}+c_{\lambda_0-2}=0\); the second coefficient has been fixed to one. The reference trace-Hessian angular factor is
\[
      \psi_0''+\lambda_0^2\psi_0
             =4(\lambda_0-1)\cos((\lambda_0-2)\theta).
\]
It is nowhere zero on the closed angle interval: zeros of the complex cosine are real, and at \(\theta=0\) the cosine is one. Thus \(h\ne0\) uniformly on the reference angular path.

Use (1) to shoot from \(\theta=0\) with
\[
 \psi(0)=A+1,\quad \psi'(0)=0,\quad
 \psi''(0)=-\lambda^2 A-(\lambda-2)^2,\quad \psi'''(0)=0 .
\]
The initial-value solutions exist through \(\alpha\) for \((A,\lambda,p)\) in a neighborhood of \((A_0,\lambda_0,2)\), by smooth dependence on the compact nonzero reference trajectory. Let \(E(A,\lambda,p)=(\psi(\alpha),\psi'(\alpha))\in\mathbb C^2\). At \(p=2\), \(E=A c_\lambda+c_{\lambda-2}\) is holomorphic in \(A,\lambda\). Its two complex derivative columns at the root are \(c_\lambda,A_0c_\lambda'+c_{\lambda-2}'\). Their determinant equals \(D'(\lambda_0)\), by \(c_{\lambda_0-2}=-A_0c_{\lambda_0}\), so the real four-by-four Jacobian is invertible. The real implicit function theorem gives \(A(p),\lambda(p)\) with \(E=0\) for all \(p\) sufficiently near \(2\). Even reflection gives the clamped condition also at \(-\alpha\). The nonreal part and the real-part bounds persist by continuity.

## 3. Variational status and oscillation

The resulting \(U\) is smooth away from the vertex, and \(D^jU=O(r^{\operatorname{Re}\lambda-j})\) for each fixed \(j\). In particular \(U\in W^{2,p}(S;\mathbb R^2)\). The polar calculations give \(\operatorname{div}^2 S=0\) in the open sector; the stress belongs to \(L^{p/(p-1)}\), so the weak Euler identity extends from compactly supported tests to \(W^{2,p}_0(S)\) by its defining density. Convexity gives the minimizer assertion in its full trace class (the outer circular data are those of the explicit \(U\)); strict convexity gives uniqueness there. At an angle where \(\psi\ne0\), the rescaled vector \(r^{-\operatorname{Re}\lambda}U\) rotates on a nonzero circle without a limit. A lower real exponent would produce the zero profile, and a greater real exponent diverges in norm on that ray. Therefore the obstruction is to any nonzero real-homogeneous leading profile.

**Priority.** The linear corner eigenvalues and logarithmic oscillation are classical: Dean–Montagnon and [Moffatt 1964, equations (3.4)–(3.9)](https://www.damtp.cam.ac.uk/user/hkm2/PDFs/Moffatt_1964_JFM_18_1.pdf#page=7) already give (2), its nonreal roots, and the oscillation for the biharmonic equation. [Blum–Rannacher 1980](https://doi.org/10.1002/mma.1670020416) and the discussion in [Bjørstad–Tjøstheim 1999, §2](https://www.math.ucdavis.edu/~saito/data/biharmonic/bjorstad-tjostheim.pdf#page=2) cover weakly nonlinear lower-order perturbations whose leading corner operator stays biharmonic. Here \(p\ne2\) changes the principal stress itself, with no linear principal term; it remains nonlinear at every scale. Targeted searches did not locate this exact nonlinear vectorial persistence for a fully coercive Hessian energy; no claim is made about priority of the linear roots, nor about generalized Newtonian fluid systems with other constitutive laws.
