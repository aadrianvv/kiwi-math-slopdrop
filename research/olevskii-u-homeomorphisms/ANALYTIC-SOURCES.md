# Uniformly convergent analytic sources already detect every nonlinear homeomorphism

Companion to [the classification for $U(\mathbb T)$](PROOF.md). Research draft; not externally reviewed.

Write $U^+$ for the closed subspace of $U$ consisting of functions with no negative frequencies, equivalently boundary values of uniformly convergent Taylor series. The norm is the same as in the main proof. We strengthen its hypothesis 2 as follows.

**Theorem.** Let $\phi$ be a circle homeomorphism. Suppose every $f\in U^+$ satisfies
$$
\sup_n\|S_n(f\circ\phi)\|_\infty<\infty .
$$
The output sums here are symmetric Fourier sums. Then $\phi(t)=\pm t+b$ modulo $2\pi$. These maps conversely preserve uniform Fourier convergence.

We give the changes to the main proof. One cannot just project a general $U$ function onto its analytic part with a presumed $U$ norm bound.

## 1. The initial reductions

Reflect the parameter **after** composition if necessary: for a reflection $R$ replace $\phi$ by $\phi\circ R$, so the input space is unchanged. Uniform boundedness gives (1) of the main proof on $U^+$. For the null-set argument use the analytic form of Oberlin's interpolation theorem: each continuous function on a compact null subset of the circle extends to a member of $U^+$. This is [D. M. Oberlin, *A Rudin-Carleson theorem for uniformly convergent Taylor series*, Michigan Math. J. 27 (1980), 309–313](https://doi.org/10.1307/mmj/1029002404), stated explicitly in [Olevskiĭ, 1985, p.189, discussion after Theorem 1.3](https://www.mathnet.ru/links/34fd23744b0aa966c85e0e75a4b9fe9e/rm2650_eng.pdf#page=9). The positive-measure obstruction is still Oberlin's 1983 Theorem 2 as in the main proof, which applies to any bounded extension. Thus $\psi=\phi^{-1}$ is absolutely continuous. Section 2 of the main proof only applies the composition hypothesis to the analytic characters $e^{int}$ for $n\ge1$; the subsequent smooth multiplication is on the **output**. Section 3 is unchanged.

## 2. Reconstructing a real distribution from its analytic tests

Fix $n$ and $y$. The density $h_n$ in (7) of the main proof is **real**. The corresponding functional on $U^+$ has norm at most $M$. As in (4), Hahn–Banach on the space of convergent sequences of partial sums gives measures $\nu_k$, $k\in\mathbb N_0\cup\{\infty\}$, with $\sum_k\|\nu_k\|_{\rm TV}\le M$, representing it on $U^+$. For arbitrary smooth tests $v$ define the distribution
$$
L_\nu(v)=\sum_k\int P_{[0,k]}v\,d\nu_k,\qquad
P_{[0,\infty]}=P_{\ge0}.
$$
This is well defined by absolute summability of the Fourier coefficients of $v$. On nonnegative characters it agrees with $h_n\,dm$, and on strictly negative characters it vanishes. Consequently, with $\overline L(v)=\overline{L(\overline v)}$,
$$
h_n\,dm=L_\nu+\overline{L_\nu}-L_\nu(1)\,dm.
\tag{A}
$$
Indeed these distributions agree on every character, including the constant since $L_\nu(1)$ is real.

For any list $\omega_k$ obtained by restricting the measures, write
$$
T_\omega=L_\omega+\overline{L_\omega}
-\operatorname{Re}L_\omega(1)\,dm.
$$
This assignment is additive under splitting the list. Whenever $T_\omega$ has a locally integrable density $h$ on an open arc $I$, we have
$$
\sup_{s>0}s\,m\{t\in I:|h(t)|>s\}
\le C\sum_k \|\omega_k\|_{\rm TV}.
\tag{B}
$$
To verify this, convolve with the smooth approximate identities of §4 of the main proof. For one such real bump $\chi$, the convolution of $L_\omega$ has density
$$
\sum_k P_{[-k,0]}(\omega_k*\chi),
$$
where $k=\infty$ means $P_{\le0}$. This sum converges uniformly because the sum of the absolute Fourier coefficients of each smoothed term is bounded by $\|\omega_k\|_{\rm TV}\sum_j|\widehat\chi(j)|$. For finite lists the weak bound follows from the appendix of the main proof: use $P_{[-k,0]}=P_{\le0}-P_{\le-k-1}$, omitting the second projection for the infinite endpoint. Both lists of endpoints are allowed there, and the sum of the $L^1$ norms before projection is bounded by the right side of (B) without $C$. Pass to the full list, then add the conjugate and the constant using the weak quasi-triangle inequality. Let the bump support shrink as in (6) of the main proof. This proves (B) with an absolute constant, without assuming bounded analytic projection on $U$.

## 3. The same annuli

Use (A) and split all measures at $J_r$ exactly as in §5 of the main proof. On $I_r$ the remote part of $L_\nu$ has kernels
$$
K_k(t-u)=\frac{1-e^{-i(k+1)(t-u)}}{1-e^{-i(t-u)}}\quad(k<\infty),
\qquad K_\infty(t-u)=\frac1{1-e^{-i(t-u)}}.
$$
The infinite endpoint follows by Abel regularization on smooth tests, with uniform kernel convergence off the diagonal. All these kernels have absolute value $\le C/r$ there. The remote $T$ density uses this sum, its conjugate, and a constant of size $\le M$. Thus (10) still holds with a changed absolute constant, and the remote phase test (11) still tends to zero: the same compact-family argument covers both denominators, their conjugates, and frequency zero. The local $T$ distribution on $I_r$ is precisely $h_n$ minus this remote density, by (A). Apply (B) instead of (6); the lower bound (12) and the disjoint-annulus contradiction are unchanged. $\square$
