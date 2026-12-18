# The exceptional-modulus lower bound for every hyperbolic integer matrix

Research draft, 18 December 2026. This supersedes the dimension-two lower bound (Part B) in [Hyperbolic affine walks: nonsingular matrices and sharp exceptional moduli](dubail-massoulie-endomorphism-and-sharp-mixing.md), and is the same research package. The upper bound in Part A there is unchanged.

Let \(A\) be any nonsingular integer \(d\times d\) matrix with no eigenvalue of modulus one. Let \(\mu\) be any symmetric probability on \(\mathbb Z^d\) with finite second moment and strictly positive torus Fourier transform, as holds in particular if \(\mu(0)>1/2\). Assume the invariant difference lattice
\[
 H=\langle A^j(b-b'):b,b'\in\operatorname{supp}\mu,\ j\ge0\rangle_\mathbb Z
\]
is full rank, with index \(I\). Run \(X_{t+1}=A X_t+B_{t+1}\pmod n\) with independent noise from \(\mu\). There is an explicit sequence of moduli \(n_k\), coprime to \(I\det A\), and a constant \(c>0\) such that
\[
 \left\|\mathcal L_0(X_{\lfloor c\log n_k\log\log n_k\rfloor})-U_{n_k}\right\|_{\mathrm{TV}}\ \longrightarrow\ 1.
 \tag{1}
\]
The moduli grow geometrically along an arithmetic progression of indices \(k\). Together with the affine upper bound this shows that the extra logarithm is necessary along some moduli for **every** hyperbolic integer matrix and every such fixed noise law. It resolves the all-moduli order question in [Dubail–Massoulié, arXiv:2106.10079 v2 Remark 5 pp. 3–4](https://arxiv.org/pdf/2106.10079#page=3), also for the nonsingular coprime extension of their setting. This does not assert that every sequence with short congruence order has the same lower bound, or a cutoff constant. The separating statistic is the Fourier-character method of [Chung–Diaconis–Graham (1987) for scalar doubling](https://doi.org/10.1214/aop/1176992088); the new inputs are rational hyperbolic pulses, simultaneous coprimality, and their paired variance estimate.

## 1. A hyperbolic periodic pulse with coprime denominator

Put \(D=A^\top\) and \(F=\det(D-I_d)\ne0\), where \(I_d\) is the identity matrix. Let \(\mathcal P\) consist of the primes dividing \(|I\det A|\). Define
\[
 R=\prod_{p\in\mathcal P}p^{v_p(F)}.
\]
For every \(p\in\mathcal P\), fix \(a_p>v_p(F)\) and act by \(D\) on \(V_p=(\mathbb Z/p^{a_p}\mathbb Z)^d\). On this finite module the stable kernel and stable image of the powers of \(D\) give a direct sum \(K_p\oplus W_p=V_p\), where \(D\) is nilpotent on \(K_p\) and invertible on \(W_p\). Indeed, for a sufficiently large \(j\) the images and kernels stabilize; \(D\) maps its stable image onto itself and hence bijectively. For any \(x\), use invertibility there to find \(w\) in the stable image with \(D^j w=D^j x\), leaving \(x-w\) in the stable kernel, and their intersection is zero.

Let \(L\) be the least common multiple of the orders of \(D|_{W_p}\); the empty least common multiple is \(1\). Restrict to \(k\equiv1\pmod L\). Then \(D^k-I_d\) and \(D-I_d\) on \(V_p\) have the same kernel size: the restrictions agree on \(W_p\), and on \(K_p\) both are invertible by a finite geometric sum. If \(u_i\) are the integer Smith diagonal valuations at \(p\) of \(D^k-I_d\), its kernel size modulo \(p^{a_p}\) is \(p^{\sum_i\min(u_i,a_p)}\). This must equal \(p^{v_p(F)}<p^{a_p}\), by the same formula for \(D-I_d\). Therefore all \(u_i<a_p\) and \(v_p(\det(D^k-I_d))=v_p(F)\).

Now set
\[
 n_k=\frac{|\det(D^k-I_d)|}{R},
 \qquad
 \xi_k=(D^k-I_d)^{-1}Rv\bmod\mathbb Z^d
 \quad\text{for a fixed }v\in\mathbb Z^d\setminus\{0\}.
\]
The determinant never vanishes by hyperbolicity. The exact valuations prove coprimality of \(n_k\) with \(I\det A\), and the adjugate identity places \(\xi_k\) on the \(n_k\)-grid. It satisfies \(D^k\xi_k=\xi_k\) on the torus. Moreover \(n_k\sim R^{-1}\Lambda^k\), where \(\Lambda=\prod_{|\lambda|>1}|\lambda|>1\) with eigenvalues counted with multiplicity: stable factors of the determinant have absolute value tending to \(1\), and unstable factors become asymptotic to \(|\lambda|^k\). There is at least one unstable eigenvalue because a nonsingular integer matrix has determinant of absolute value at least \(1\).

Decompose \(\mathbb R^d=E^s\oplus E^u\) into the stable and unstable real generalized eigenspaces, with restrictions \(D_s,D_u\). There are \(C<\infty,\theta<1\) such that \(\|D_s^j\|,\|D_u^{-j}\|\le C\theta^j\) for \(j\ge0\), choosing \(\theta\) slightly larger than the respective spectral radii to absorb all polynomial Jordan factors. For the representative
\[
 x_u=D^u(D^k-I_d)^{-1}Rv,\qquad 0\le u\le k,
\]
the stable projection has norm \(O(\theta^u)\), since \((D_s^k-I)^{-1}\) is uniformly bounded. The unstable projection has norm \(O(\theta^{k-u})\), since \(D_u^u(D_u^k-I)^{-1}=D_u^{u-k}(I-D_u^{-k})^{-1}\). These bounds are uniform in \(k,u\) and include an empty stable space. In particular if \(d_c\) is distance on the discrete circle of length \(k\), the periodic orbit \(\omega(u)=D^u\xi_k\) obeys
\[
 \operatorname{dist}(\omega(u),0)\le C'\theta^{d_c(u,0)} .
 \tag{2}
\]
The real lift \(x_u\) is itself uniformly small throughout \(k/4\le u\le k/2\), a stronger statement than its torus distance.

## 2. Many separated shifts distinguish the law

Put \(h=\log\widehat\mu\), a real even \(C^2\) function since \(\mu\) has finite second moment and its continuous transform is bounded away from zero on the compact torus. It vanishes with its first derivative at zero, is Lipschitz, and \(|h(\xi)|\le C\operatorname{dist}(\xi,0)^2\). The period product \(p_k=\exp(\sum_{u<k}h(\omega(u)))\) satisfies \(1\ge p_k\ge p_*>0\) by (2).

Take integers \(j\) in \([k/4,k/2]\) with spacing \(L_k=\lceil C_1\log k\rceil\). There are \(J\asymp k/\log k\) such shifts. The phases \(\zeta_j=D^j\xi_k\) are all nonzero and distinct up to sign; none is its own negative for large \(k\). To prove this, their real lifts \(x_j\) are uniformly \(o(1)\) and nonzero, so any of those congruences between them is equality in \(\mathbb R^d\). Equality \(x_i=\pm x_j\) with \(i\ne j\) would give a nonzero kernel vector for \(D^{|i-j|}\mp I_d\), prohibited by hyperbolicity. Similarly \(x_j=-x_j\) is impossible.

For shifts \(i\ne j\), apply the inequality
\[
 |h(\xi\pm\eta)-h(\xi)-h(\eta)|
 \le 2\,\operatorname{Lip}(h)\min(\operatorname{dist}(\xi,0),\operatorname{dist}(\eta,0)),
\]
using evenness of \(h\). At time \(u\) the two shifted orbits in (2) have pulse centers \(-i,-j\), a circular distance at least \(L_k\) apart. At least one of the two distances to its center is at least \(L_k/2\). Thus the sum of this error over one period is \(O(k\theta^{L_k/2})\). At time \(t=kb\), starting from zero, the Fourier factorization of the affine walk gives the coefficients
\[
 \widehat P_t(\zeta_j)=p_k^b,\qquad
 \widehat P_t(\zeta_i\pm\zeta_j)=p_k^{2b}
          \exp\big(O(bk\theta^{L_k/2})\big)\quad(i\ne j).
\]
Here a grid phase \(\zeta\) denotes the character \(x\mapsto e^{2\pi i\langle x,\zeta\rangle}\). Since the characters are distinct up to sign, \(Z(x)=\sum_j\cos(2\pi\langle x,\zeta_j\rangle)\) has mean zero and variance \(J/2\) under \(U_{n_k}\). Under \(P_t\) its mean is \(Jp_k^b\), and its variance is at most \(J+o(J^2p_k^{2b})\) by the cosine product identity, choosing \(C_1\) large and \(b=O(\log k)\). For \(b=\lfloor c_2\log k\rfloor\) with \(c_2>0\) sufficiently small, \(Jp_k^{2b}\ge Jp_*^{2b}\to\infty\). Chebyshev then separates the two laws with event \(Z\ge Jp_k^b/2\), whose probabilities tend respectively to one and zero. Because uniform is stationary on these coprime grids and \(\log n_k\asymp k\), monotonicity in time proves (1).

The finitely generated Heisenberg Fibonacci example in §3 of the previous affine note still gives a genuinely nonabelian sharp-order family, by projecting to its abelian Fibonacci factor. No claim is made that all nonabelian groups have this obstruction.
