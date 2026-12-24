# Universal local smoothing for the averaging process

Proposed proof, 19 December 2026. This answers Aldous–Lanoue's 2012 [Open Problem §3.3(i)](https://www.stat.berkeley.edu/~aldous/Papers/me-averaging.pdf#page=10): whether the expected Dirichlet energy of the averaging process is bounded by the initial variance times a universal function tending to zero, assuming the total meeting rate does not fall below one at any vertex. No lower bound on rates is needed, and the sharp universal order is \(t^{-1}\).

Let \(n\) agents have finite symmetric pairwise rates \(\nu_{ij}\), with independent Poisson meeting clocks. At a meeting replace the two values by their average. With Aldous–Lanoue's normalization, write
\[
 {\cal E}(x,x)=\frac{1}{2n}\sum_{i,j}\nu_{ij}(x_i-x_j)^2,\qquad
 \operatorname{var}(x)=n^{-1}\sum_i(x_i-\bar x)^2 .
\]
Then for every deterministic \(x\) and \(t>0\),
\[
 \boxed{\quad \mathbb E_x{\cal E}(X(t),X(t))
           \ \le\ \frac{11}{t}\operatorname{var}(x).\quad}               \tag{1}
\]
The lower rate restriction in the question does not improve the order: unit-rate cycles and one low Fourier mode give a ratio asymptotic to \(1/(et)\). No optimal universal numerical coefficient is asserted.

**Prior scope.** Aldous–Lanoue Proposition 4 proved the time-integrated identity, and their §3.2(iii) notes that the instantaneous mean energy itself need not decrease. [Sau 2024](https://arxiv.org/pdf/2311.14176#page=7), Theorem 2.1, obtains sharp and stronger local-energy profiles for the point-mass start on fixed-dimensional tori, not the graph-uniform initial-variance inequality. [Banerjee–Burdzy 2021](https://arxiv.org/abs/2001.09524) discuss the analogous question in their *smoothing* and potlatch models, whose updates are different from pairwise averaging. The argument here uses an absolutely continuous-time operator renewal decomposition, with a matrix inequality for the time-integrated energy rather than scalar monotonicity.

## 1. Operator representation

Let \(P_e=(e_i-e_j)(e_i-e_j)^\top/2\) for the meeting edge \(e=\{i,j\}\), \(M_e=I-P_e\), and set
\[
 A=\sum_e\nu_e P_e,\qquad \Phi(C)=\sum_e\nu_e P_e C P_e .
\]
The linear maps on symmetric matrices \(T_t(C)\) given by
\(\langle v,T_t(C)v\rangle=\mathbb E_v\langle X(t),CX(t)\rangle\)
have generator
\[
 {\cal L}(C)=\sum_e\nu_e(M_e C M_e-C)=-AC-CA+\Phi(C).
\]
They preserve the positive cone and \(T_t(I)\le I\), by the pathwise product of orthogonal projections. Write \(R(t)=T_t(A)\ge0\). Since \({\cal L}(I)=-A\),
\[
       \int_0^t R(s)\,ds=I-T_t(I)\le I,\qquad
       \int_0^t\Phi(R(s))\,ds\le\Phi(I)=A.                              \tag{2}
\]
This is an operator-valued version of the integrated dissipation identity. Duhamel gives
\[
 R(t)=Ae^{-2tA}+
     \int_0^t e^{-(t-s)A}\Phi(R(s))e^{-(t-s)A}\,ds .                    \tag{3}
\]
The edge Laplacian is \(2A\), so the desired expectation is \(2\langle x,R(t)x\rangle/n\). Constants may be subtracted from \(x\), since they are fixed by every update and annihilated by \(A\).

## 2. Early and late feedback

Fix \(t>0\), put \(h=3t/4\), and abbreviate \(B_s=\Phi(R(s))\). For a unit vector \(v\), the quadratic form of the part of (3) from \(s\le h\) is the square of the norm of \(B_s^{1/2} e^{-(t-s)A}v\) in \(L^2([0,h];\mathbb R^n)\). Expand
\[
 e^{-(t-s)A}v=e^{-tA}v+\int_0^s A e^{-(t-u)A}v\,du .
\]
By the triangle inequality and Minkowski in this \(L^2\) space, and using \(\int_u^h B_s\,ds\le A\) from (2) for each \(u\),
\[
 \begin{split}
 \left(\int_0^h\|B_s^{1/2}e^{-(t-s)A}v\|^2\,ds\right)^{1/2}
 &\le \|A^{1/2}e^{-tA}v\|
      +\int_0^h\|A^{3/2}e^{-(t-u)A}v\|\,du\\
 &\le t^{-1/2}\left[(2e)^{-1/2}+2(3/(2e))^{3/2}\right].
 \end{split}                                                             \tag{4}
\]
The last line uses \(\sup_{x\ge0}x^\alpha e^{-vx}=(\alpha/(ev))^\alpha\) and the elementary integral of \((t-u)^{-3/2}\). No commutation of \(B_s\) and \(A\) is required.

For \(J(t)=\sup_{0<s\le t}s\|R(s)\|\) (finite on every compact interval) use \(R(s)\le J(t)I/h\) for \(s\ge h\). The late part of (3) is bounded in operator order by
\[
 \frac{J(t)}h
 \int_h^t Ae^{-2(t-s)A}\,ds
 \ \le\ \frac{2J(t)}{3t}I.                                               \tag{5}
\]
The factor \(1/2\) in the integrated heat kernel of \(A\) is what permits the absorption. The direct term has norm at most \((2et)^{-1}\). Combining (4)–(5) at all times \(s\le t\), taking the supremum and absorbing \(2J(t)/3\), gives
\[
 J(t)\le
 3\left[(2e)^{-1}
       +\left((2e)^{-1/2}+2(3/(2e))^{3/2}\right)^2\right].
\]
Multiplying by the factor two from the Dirichlet normalization bounds the constant in (1) by 11.

For a mean-zero eigenfunction \(x\) of the Laplacian with eigenvalue \(\lambda>0\), the deterministic mean flow is \(e^{-tA}x=e^{-\lambda t/2}x\). By Jensen's inequality for the nonnegative quadratic form,
\[
 \mathbb E_x{\cal E}(X(t),X(t))\ge
 {\cal E}(e^{-tA}x,e^{-tA}x)=\lambda e^{-\lambda t}\operatorname{var}(x).
\]
A unit-rate cycle of length \(n\sim 2\pi\sqrt t\) has \(\lambda=2(1-\cos(2\pi/n))\sim t^{-1}\), and every vertex has meeting-rate sum two. This proves sharpness of the order in the question itself.

## 3. What property of the updates is used?

The same mechanism applies to independent Poisson updates \(M_e=I-P_e\) on a Hilbert space, with finitely many finite-rate clocks and bounded selfadjoint \(0\le P_e\le q I\) for a common \(q<2\). The update products are contractions. For \(A=\sum_e\nu_eP_e\) and the same map \(\Phi\), one has \(\Phi(I)\le q A\) and
\(-{\cal L}(I)=2A-\Phi(I)\ge(2-q)A\). Thus \(\int_0^t R(s)\,ds\le I/(2-q)\) and \(\int_0^t B_s\,ds\le q A/(2-q)\). In (4) take any fixed \(h=\theta t\) with \(q/2<\theta<1\); the early bound is \(C_q/t\) and the late coefficient in (5) becomes \(q/(2\theta)<1\). This proves the \(O_q(t^{-1})\) bound for \(\mathbb E\langle X(t),A X(t)\rangle/\|X(0)\|^2\), with no commutation hypothesis. It includes ordinary weighted-mean updates after changing the inner product to the weighted Euclidean one. The restriction below \(q=2\) cannot be omitted for this general energy: an update that is a reflection through a hyperplane can preserve a nonzero energy forever.
