# Strict Pólya inequalities on every bounded Fourier-spectral domain

Research draft. Independent proof audit passed; final priority checking remains separate. This is a general exact subclass of the 1954/1961 Pólya eigenvalue conjecture, not a result on arbitrary smooth or nonspectral domains.

An open bounded nonempty set \(\Omega\subset\mathbb R^d\) is **Fourier-spectral** if there is \(\Lambda\subset\mathbb R^d\) such that \(e_\lambda(x)=|\Omega|^{-1/2}e^{2\pi i\lambda\cdot x}\), \(\lambda\in\Lambda\), form an orthonormal basis of \(L^2(\Omega)\). Neither periodicity nor translational tiling of \(\Omega\) is assumed.

**Theorem.** For every Fourier-spectral \(\Omega\) and every \(E>0\), the Dirichlet and Neumann Laplacians satisfy
\[
  N_D^{\le}(E)\ \le\ \frac{|\Omega|\,\omega_d}{(2\pi)^d}E^{d/2}
                  \ \le\ N_N^{<}(E).                                  \tag{1}
\]
Here \(N_D^{\le}(E)=\dim\mathbf 1_{[0,E]}(\Delta_D)\) and \(N_N^{<}(E)=\dim\mathbf 1_{[0,E)}(\Delta_N)\) for the nonnegative operators from the closed forms on \(H_0^1(\Omega)\) and \(H^1(\Omega)\). For arbitrary bounded open \(\Omega\) the latter spectral dimension may be infinite; no compact Neumann embedding is assumed. Both inequalities in (1) are strict if \(d\ge2\). In the discrete Neumann case, this implies exactly the usual strict Pólya bounds (with the zero eigenvalue indexed by 0). The companion matrix-symbol comparison in §3 gives, for example, strict counting bounds for isotropic clamped and free elasticity on every bounded Lipschitz Fourier-spectral domain in \(d\ge2\).

## 1. A fixed averaging kernel, with positive mass on every positive-measure set

Use the Fourier convention \(\widehat u(\xi)=\int e^{-2\pi i x\cdot\xi}u(x)\,dx\), and set \(W(\xi)=|\widehat{\mathbf 1_\Omega}(\xi)|^2/|\Omega|\). Then \(W\in L^1\), \(W\ge0\), and \(\int W=1\) by Plancherel. Parseval for the basis applied to an exponential of arbitrary frequency gives
\[
         (W*\delta_\Lambda)(u)=\sum_{\lambda\in\Lambda}W(u-\lambda)=|\Omega|
                        \qquad(u\in\mathbb R^d).                        \tag{2}
\]
The spectrum is uniformly separated: orthogonality makes every nonzero difference of spectrum points a zero of \(\widehat{\mathbf 1_\Omega}\), which is continuous and nonzero near zero. In particular compact sets contain only finitely many spectrum points.

Since \(\Omega\) is bounded, its indicator's Fourier transform is real analytic on \(\mathbb R^d\) (differentiate under the bounded-support integral, or extend to complex frequencies). It is nonzero at zero, so its zero set has Lebesgue measure zero; hence \(W>0\) a.e. For any bounded, compactly supported nonnegative kernel \(b\), the bounded shifted count \(F_b=b*\delta_\Lambda\) satisfies the **exact** identity
\[
         W*F_b=|\Omega| \int b .                                       \tag{3}
\]
This follows from (2) by nonnegative Fubini, and does not require an asymptotic density theorem. Write \(m_b=|\Omega|\int b\). If \(F_b\) is a.e.-constant, that constant must be \(m_b\). Otherwise \(F_b<m_b\) and \(F_b>m_b\) each hold on sets of positive measure: a nonzero nonnegative difference on a set of positive measure cannot have zero convolution with \(W>0\) a.e.

For \(b\) the indicator of a positive-radius ball, \(F_b\) is not a.e.-constant when \(d\ge2\). Choose any one translated sphere. Only finitely many other translated spheres can approach it. Their intersections with it have zero surface measure since they have different centers. Choose a point of the sphere off all those intersections; in a small neighborhood all other indicators are constant, and the chosen one jumps across its own sphere. The same proof works for a finite positive linear combination of indicators of concentric balls of possibly different radii: count coincident spheres with their positive combined weight, and distinct sphere intersections still have zero surface measure.

## 2. Min–max comparison on both sides

For any \(u\in\mathbb R^d\), use the frequency set \(u-\Lambda\), which is again a spectrum (complex conjugate and multiply by a fixed exponential). Let \(B_E=\{\xi:4\pi^2|\xi|^2<E\}\). For \(f\in H_0^1(\Omega)\), weak integration by parts against each exponential, first for \(C_c^\infty\) and then by density, gives
\[
 \langle\partial_j f,e_\xi\rangle
      =2\pi i\xi_j \langle f,e_\xi\rangle
\]
with the inner-product convention linear in the first entry. Applying Parseval to each derivative gives
\[
 \int_\Omega|\nabla f|^2=\sum_{\xi\in u-\Lambda}4\pi^2|\xi|^2
                      |\langle f,e_\xi\rangle|^2 .                     \tag{4}
\]
The coefficient transform is an isometry, so the Dirichlet min–max count at \([0,E]\) is at most the number of frequencies satisfying \(4\pi^2|\xi|^2\le E\). Directly, a subspace of larger dimension would contain a nonzero vector with zero coefficients at all these frequencies, forcing its Rayleigh quotient above \(E\) by (4).

Conversely, the span of the \(e_\xi\) with \(4\pi^2|\xi|^2<E\) lies in \(H^1(\Omega)\). Its form energy is diagonal with the same weights, because differentiation just multiplies these particular plane waves and they are orthogonal. Every nonzero vector in this finite-dimensional span has Rayleigh quotient strictly below \(E\), giving the opposite inequality \(N_N^{<}(E)\ge |(u-\Lambda)\cap B_E|\). This dimension argument does not assume discrete Neumann spectrum: if the spectral subspace below \(E\) had smaller dimension, some nonzero trial vector would have spectral support in \([E,\infty)\), a contradiction.

Apart from the null set of shifts with a frequency on the ball boundary, the two frequency counts agree with \(F_b(u)\), \(b=\mathbf 1_{B_E}\). Apply (3), taking a shift with count \(\le m_b\) for the Dirichlet comparison and one with count \(\ge m_b\) for Neumann. If \(d\ge2\) take them strictly on the appropriate sides by the sphere argument. Since \(|B_E|=\omega_d E^{d/2}/(2\pi)^d\), this proves (1).

## 3. Constant-coefficient matrix symbols and free elasticity

Here is a precise form generalization. Let \(P_1(D),\dots,P_\ell(D)\) be constant-coefficient linear differential operators acting on \(\mathbb C^s\)-valued functions, of order at most \(k\); each output may have its own finite dimension. Write \(P_j(\xi)\) for the matrix determined by \(P_j(D)(v e^{2\pi i\xi\cdot x})=(P_j(\xi)v)e^{2\pi i\xi\cdot x}\), and assume the least eigenvalue of the Hermitian matrix
\[
             M(\xi)=\sum_j P_j(\xi)^*P_j(\xi)
\]
tends to \(+\infty\) as \(|\xi|\to\infty\). Use the quadratic energy \(\sum_j\|P_j(D)f\|_{L^2(\Omega)}^2\), with Dirichlet domain \(H_0^k(\Omega;\mathbb C^s)\) and natural domain \(H^k(\Omega;\mathbb C^s)\) whenever these realize closed forms. If a form-domain choice is not known to be closed, the statement for that domain is the same inequality for the variational dimensions (maximal subspaces with every Rayleigh quotient at most \(E\) for Dirichlet, strictly less than \(E\) for natural boundary). No form closure assertion follows just from the symbol assumption.

Put \(b_E(\xi)=\#\{\text{eigenvalues of }M(\xi)\text{ less than }E\}\), counting multiplicity. This is a bounded nonnegative kernel with bounded support. Since \(\det(M(\xi)-EI)\) is a nonzero polynomial (it is positive for sufficiently large real \(\xi\)), shifts with any \(E\)-level frequency form a null set. Derivative Parseval as in (4), now in each vector coordinate and for each derivative of order at most \(k\), gives the matrix energy on the Dirichlet domain. For the natural form, use the span of frequency plane waves with polarization vectors in the eigenspaces of \(M(\xi)\) of eigenvalue less than \(E\). Their energy diagonalizes exactly. Thus
\[
          N_D^{\le}(E)\le |\Omega|\int_{\mathbb R^d} b_E(\xi)\,d\xi
                       \le N_{\rm nat}^{<}(E),                           \tag{5}
\]
with both strict if \(b_E*\delta_\Lambda\) is not constant a.e. This uses the same weighted shift test, with no new regularity assumption on \(\Lambda\).

For example, for the scalar \(k\)-th Hessian energy
\(\sum_{|\alpha|=k}\binom{k}{\alpha}\|\partial^\alpha f\|_2^2\) the symbol is \((2\pi|\xi|)^{2k}\) and \(b_E\) is a ball indicator, so this gives strict polyharmonic comparisons for \(d\ge2\). The natural condition here is the one defined by that Hessian form, not the spectral power of the Neumann Laplacian. For isotropic elasticity with Lamé parameters \(\mu>0,\lambda\ge0\), take
\[
     q(f)=\int_\Omega \bigl(2\mu|\operatorname{sym}\nabla f|^2+
                                 \lambda|\operatorname{div}f|^2\bigr)\,dx .
\]
On bounded Lipschitz domains the usual Korn inequality with an \(L^2\) term gives closed forms on \(H_0^1\) and \(H^1\), the clamped and traction-free realizations. Its symbol has transverse eigenvalue \(4\pi^2\mu|\xi|^2\) of multiplicity \(d-1\), and longitudinal eigenvalue \(4\pi^2(\lambda+2\mu)|\xi|^2\) of multiplicity one. The kernel \(b_E\) is a positive sum of two ball indicators, so (5) is strict in \(d\ge2\), with middle term
\[
  |\Omega|\frac{\omega_d E^{d/2}}{(2\pi)^d}
       \bigl((d-1)\mu^{-d/2}+(\lambda+2\mu)^{-d/2}\bigr).
\]

## Prior and scope

[Pólya's 1961 paper](https://doi.org/10.1112/plms/s3-11.1.419) is the original tiling-domain comparison; the conjecture is commonly dated to his 1954 ICM formulation or the 1961 article. Strict Pólya comparisons already occur in special cases, including periodic Neumann tiles by He–Jiang–Lin–Wang, [arXiv:2610.19455](https://arxiv.org/abs/2610.19455), and disks/appropriate sectors and other cases in Filonov–Levitin–Polterovich–Sher, [*Pólya’s conjecture for Euclidean balls*](https://doi.org/10.1007/s00222-023-01198-1). The ordinary diagonal derivative extension for a Fourier-spectral set is part of [Fuglede's classical joint-spectrum theorem](https://doi.org/10.1016/0022-1236(74)90072-X), and Parseval identity (2) is elementary and standard in spectral-set theory. The proposed new result is the strict two-sided Pólya consequence for **all** bounded open Fourier-spectral sets, via the everywhere weighted mean (3), and its matrix-symbol counterpart. The hypothesis is not equivalent to translational tiling in general: [Tao's example](https://arxiv.org/abs/math/0306134) is a Fourier-spectral finite union of unit cubes (up to null boundaries) that does not tile by translations. This illustrates the difference of hypotheses; it is not a claim that each concrete union of cubes lacks other known proofs of (1). Targeted searches for Pólya bounds or strictness on general Fuglede-spectral domains did not locate the exact statement. Priority remains provisional. Neither the full Pólya conjecture nor the claim for general Riesz-basis domains is made.
