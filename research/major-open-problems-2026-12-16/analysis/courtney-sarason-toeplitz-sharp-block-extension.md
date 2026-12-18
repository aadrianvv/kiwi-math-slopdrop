# The sharp Toeplitz extension constant is unchanged for complex matrix blocks

Companion to [*The sharp Courtney–Sarason constant for finite self-adjoint Toeplitz induction*](courtney-sarason-toeplitz-sharp-uniform-constant.md). Research draft, 18 December 2026. The scalar problem and its witnesses are proved in the main manuscript; the argument here is entirely in the upper estimate.

Let \(C=\pi/(2\beta)\), where \(\beta=\cos\beta\in(0,\pi/2)\). For arbitrary \(m,N\ge1\), let \(A=[A_{j-k}]_{0\le j,k\le N}\), \(A_k\in M_m(\mathbb C)\), be a finite block Toeplitz matrix, with **no self-adjointness hypothesis**. There is a matrix-valued symbol \(F\in L^\infty(\mathbb T;M_m)\) with \(\widehat F(k)=A_k\) for \(|k|\le N\) and
\[
 \mathop{\rm ess\,sup}_{t\in\mathbb T}\|F(t)\|\le C\|A\|.
\]
For each fixed block size \(m\), the optimal constant uniform in \(N\) is \(C\), and the fixed-\(N\) maxima tend to \(C\) as \(N\to\infty\). No finite-\(N\) strict upper bound for blocks or linear choice of the symbol is asserted.

**Proof.** The zero matrix is trivial; normalize \(\|A\|=1\). The block matrix \(\left[\begin{smallmatrix}I&A\\ A^*&I\end{smallmatrix}\right]\) is positive semidefinite. Interleave the two copies of each of the \(N+1\) coefficient coordinates, so it is a positive Toeplitz matrix with \(2m\)-dimensional blocks
\[
 B_k=\begin{pmatrix}\boldsymbol 1_{k=0} I_m&A_k\\
                     A_{-k}^*&\boldsymbol 1_{k=0} I_m\end{pmatrix},
             \qquad |k|\le N.
\]
For explicit positive matrix-valued moments, write \(B_{j-k}=V_j^*V_k\), with \(V_j:\mathbb C^{2m}\to\mathcal K\) obtained from the positive square root of this finite block matrix and \(\mathcal K\) the joint range span. The map \(\sum_{j<N}V_jx_j\mapsto\sum_{j<N}V_{j+1}x_j\) preserves its Gram norm by the Toeplitz identities. It is a well-defined isometry onto the later range span; extend it to a unitary \(U\) on \(\mathcal K\) by matching their equal-dimensional orthogonal complements. Then \(V_j=U^jV_0\). For the spectral resolution \(E_U\) on \(\mathbb T\), the positive \(2m\times2m\) matrix-valued measure
\[
 M(\cdot)=V_0^*E_U(\cdot)V_0=\begin{pmatrix}\nu_1&\sigma\\\sigma^*&\nu_2\end{pmatrix}
\]
has \(\widehat M(j-k)=V_0^*U^{k-j}V_0=B_{j-k}\). In particular the diagonal matrix measures have zeroth coefficient \(I_m\) and vanish in every other Fourier mode with \(1\le|k|\le N\).

For every pair of unit vectors \(x,y\in\mathbb C^m\), compress positivity of \(M(E)\) along \((x,0),(0,y)\) for every Borel set \(E\). This gives
\[
 |\langle x,\sigma(E)y\rangle|
 \le\sqrt{\langle x,\nu_1(E)x\rangle\langle y,\nu_2(E)y\rangle}
 \le\frac{\langle x,\nu_1(E)x\rangle+\langle y,\nu_2(E)y\rangle}{2}.
\]
The same bound on every member of a partition of \(E\) yields domination of the **total variation** of the scalar complex measure \(\langle x,\sigma(\cdot)y\rangle\) by the indicated positive scalar measure.

Use the main manuscript's reproducing kernel \(K_{N+1}=F_N\Psi((N+1)\,\cdot)\), with Fejér \(F_N\ge0\), \(|K_{N+1}|\le C F_N\), and \(\widehat K_{N+1}(k)=1\) for \(|k|\le N\). Let \(F=K_{N+1}*\sigma\), entry by entry. It has the required coefficients. Since \(F_N*\nu_i=I_m\), scalar variation domination gives, for all unit \(x,y\),
\[
 |\langle x,F(t)y\rangle|\le\frac C2\big[\langle x,(F_N*\nu_1)(t)x\rangle+
                                     \langle y,(F_N*\nu_2)(t)y\rangle\big]=C.
\]
This proves the bound.

For sharpness at any fixed block size \(m\), replace a scalar witness \(A^{\rm sc}\) by \(A^{\rm sc}\otimes I_m\), with unchanged norm. Compressing any matrix symbol of it against a fixed unit vector of \(\mathbb C^m\) gives a scalar symbol of \(A^{\rm sc}\), of no larger essential norm. The scalar limits in the main manuscript therefore force the same sharp \(C\) and full limit for every fixed block size. \(\square\)
