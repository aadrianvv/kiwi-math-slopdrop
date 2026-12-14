# A Weil–Petersson quasicircle with unbounded normalized Fekete discriminants

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r255.md)

Johansson and Viklund's [Conjecture 1.12, equation (1.29)](https://link.springer.com/article/10.1007/s00222-026-01417-5) already appears on [page 8 of their 2023 preprint](https://arxiv.org/pdf/2309.00308v1#page=8). For a unit-capacity Jordan curve $\eta$ put
$$
 Z_{n,\infty}(\eta)=\max_{z_1,\ldots,z_n\in\eta}
               \prod_{i<j}|z_i-z_j|^2.
$$
Thus $Z_{n,\infty}(\mathbb T)=n^n$ by Hadamard's inequality and the roots of unity. The conjectured sufficiency of Weil–Petersson regularity for bounded $\limsup$ of $8\log(Z_{n,\infty}(\eta)/n^n)$ fails. This concerns only the zero-temperature statement, not the finite-$\beta$ conjectures. The converse direction and the analytic-curve limit are prior results of Pommerenke, as summarized in Theorem 1.5 and after (1.29) in the cited paper.

**Theorem.** There is a unit-capacity Weil–Petersson quasicircle $\eta$ with exterior parametrization in $C^{1,\alpha}$ for every $0<\alpha<1$ and in the angular Sobolev space $H^s(\mathbb T)$ for every $s<2$, for which along a subsequence
$$
 \log \frac{Z_{n,\infty}(\eta)}{n^n} \ \ge\ (1-o(1))\log n .
$$

**Construction.** Take $N_1$ a sufficiently large integer, $N_{j+1}=N_j^2$, and
$$
 a_j=\frac{\log N_j}{N_j^2},\qquad
 g(w)=w+\sum_{j\ge1}a_j w^{1-N_j}\qquad(|w|\ge1).
$$
Choose $N_1$ so large that $\delta=\sum (N_j-1)a_j<1/(4e)$. Every divided difference of $g$ on this closed exterior is within $\delta$ of one by the geometric sum formula in the reciprocal variables. In particular $g$ is injective and $|g'|\ge 1-\delta$. Its boundary is $\eta=g(\mathbb T)$; the normalization at infinity gives capacity one. More explicitly, extend $g$ to the disk by $w+\sum a_j\overline w^{N_j-1}$. This is a global bi-Lipschitz homeomorphism: its perturbation of the identity is $\delta$-Lipschitz on each piece and hence globally by cutting line segments at the circle, and surjectivity follows by contraction. Thus $\eta$ is a quasicircle.

The asserted trace regularity follows from $\sum N_j^{1+\alpha} a_j<\infty$ and $\sum N_j^{2s}a_j^2<\infty$. For the Weil–Petersson property, the exterior Dirichlet integral of $\log g'$ is finite since
$$
 \int_{|w|>1}\left|\frac{g''(w)}{g'(w)}\right|^2\,dA(w)
 \le\frac{\pi}{(1-\delta)^2}\sum_j N_j(N_j-1)^2a_j^2<\infty .
$$
Equivalently, to use directly the Fekete–Pommerenke criterion in Lemma 1.9 of the cited paper, the exterior function $\log|(g^{-1})'|$ has finite Dirichlet energy by conformal invariance. Its boundary values admit a finite-energy extension inside: extend $-\log|g'|$ harmonically in the disk from its $H^{1/2}$ trace and transport by the bi-Lipschitz extension of $g$. The interior harmonic extension costs no more, so $I^F(\eta)<\infty$.

**A grid with a hidden dilation.** Fix $k\ge2$, write $n=N_k$, $M=N_{k-1}=\sqrt n$, and let $\zeta_1,\ldots,\zeta_n$ be the $n$th roots of unity. Every $N_j$ with $j\ge k$ is a multiple of $n$. Hence, with $B=\sum_{j\ge k}a_j$,
$$
 g(\zeta)=(1+B)h(\zeta),\qquad
 h(w)=w+\sum_{j<k}\frac{a_j}{1+B} w^{1-N_j}.
$$
All these dilated points are on the original $\eta$. The low frequencies left in $h$ have a negligible discriminant effect on this grid. In fact put
$$
 Q(u,v)=1-\sum_{j<k}\frac{a_j}{1+B}
                     \sum_{\ell=1}^{N_j-1}u^\ell v^{N_j-\ell}.
$$
Then $Q(1/w,1/z)=(h(w)-h(z))/(w-z)$ for $w\ne z$. For $|u|,|v|\le e^{1/M}$, $|Q-1|\le e\delta<1/4$. Consequently $L=\log Q$ has a uniformly bounded branch there, zero at the origin. The Taylor coefficients satisfy $|L_{pq}|\le C e^{-(p+q)/M}$, and vanish if $p=0$ or $q=0$. Likewise $L(u,u)$ has zero constant term and coefficients bounded by $Ce^{-p/M}$ in degree $p$.

Summing over the reciprocal roots of unity, only multiples of $n$ survive in each variable. The sum over all ordered pairs of the values of $L$ is therefore $O(n^2 e^{-2n/M})$, and the sum on the diagonal is $O(n e^{-n/M})$. Both are $o(1)$. Subtracting and taking real parts proves
$$
 \log\prod_{i<j}|h(\zeta_i)-h(\zeta_j)|^2 =n\log n+o(1).
$$
Restoring the dilation gains $n(n-1)\log(1+B)\ge n(n-1)\log(1+a_k)=(1-o(1))\log n$. The maximum is at least this trial value. $\square$
