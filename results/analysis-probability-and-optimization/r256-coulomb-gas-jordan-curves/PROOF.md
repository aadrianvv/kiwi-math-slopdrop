# Finite-temperature Coulomb gases on Jordan curves: a Jack expansion and a trace resonance

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r256.md)

K. Johansson and F. Viklund (JV) ask in [Conjecture 1.10](https://link.springer.com/article/10.1007/s00222-026-01417-5), also [arXiv v1, p. 8 (2023)](https://arxiv.org/pdf/2309.00308v1#page=8), whether the boundedness criterion and free energy formula below hold at all positive finite inverse temperatures. The analytic mechanism at finite temperature differs from [testing a single grid in the Fekete problem](../r255-fekete-discriminant/PROOF.md). The limit formula was known for smooth curves at all positive inverse temperatures by [Courteaut–Johansson, Theorem 1.1 and Proposition 4.1](https://arxiv.org/abs/2304.09726), with a related smooth external-potential result by [Johansson–Wolfs, Theorem 2.1](https://arxiv.org/abs/2609.20675). [Gorbunov](https://arxiv.org/abs/2510.15172) uses a related Jack expansion for multiplicative one-body functionals on the circle at $\beta\le2$, not the quadratic Grunsky interaction on general Jordan curves.

For a Jordan curve $\eta$ of logarithmic capacity one put
$$
 Z_{n,\beta}(\eta)=\frac1{n!}\int_{\eta^n}
          \prod_{i<j}|z_i-z_j|^\beta\prod_i |dz_i|,\qquad
 R_{n,\beta}=\frac{Z_{n,\beta}(\eta)}{Z_{n,\beta}(\mathbb T)}
 \qquad(0<\beta<\infty).
$$
Let $I^L,I^F$ denote the Loewner and Fekete–Pommerenke energies in JV's normalization.

**Theorem.**

1. For every $\beta>0$, finite $\liminf_n R_{n,\beta}$ implies that $\eta$ is a Weil–Petersson quasicircle. For such curves,
   $$
   \liminf_{n\to\infty}\log R_{n,\beta}\ \ge\
   \frac{I^L(\eta)}{24}+
    \frac18\left(\sqrt{\beta/2}-\sqrt{2/\beta}\right)^2 I^F(\eta). \tag{1}
   $$
2. For $0<\beta\le2$ the ratios are nondecreasing and equality holds in (1) with an ordinary limit. Thus the conjecture is true throughout this range. The case $\beta=2$ is Johansson's theorem and is used as an input.
3. For **every fixed $\beta\ge4$** there is a unit-capacity Weil–Petersson quasicircle, even with a regular $C^{1,1/2}$ exterior parametrization, for which $\limsup_n R_{n,\beta}=\infty$. Thus the proposed general criterion is false.

No sufficiency claim for $2<\beta<4$ is made here.

## 1. Positive Jack expansion

Normalize the exterior conformal map by $g(w)=w+b_0+\sum_{m\ge2}c_m w^{1-m}$. Use the Grunsky coefficients and diagonal from JV Section 2:
$$
 \log\frac{g(w)-g(z)}{w-z}=-\sum_{k,l\ge1}a_{kl}w^{-k}z^{-l},
 \quad \log g'(w)=-\sum_{m\ge1}d_m w^{-m},\qquad
 d_m=\sum_{k=1}^{m-1}a_{k,m-k}.
$$
The logarithms vanish at infinity. Set $\alpha=2/\beta$ and consider the formal symmetric function
$$
 F=\exp\left\{-\frac{\beta}{4}\sum_{k,l\ge1}a_{kl}p_kp_l+
                  \frac{\beta-2}{4}\sum_{m\ge1}d_m p_m\right\}, \tag{2}
$$
where power sums $p_k$ have weight $k$. At each total weight this is a finite polynomial.

For $r>1$ replace $g$ by $g_r(w)=g(rw)/r$ and write $\eta_r=g_r(\mathbb T)$. Then the ratio for $\eta_r$ equals
$$
 \mathbb E_{n,\beta}\big| F((r^{-k}p_k)_{k\ge1})\big|^2,
 \qquad p_k=\sum_{j=1}^n x_j^k ,
$$
where $x_j=e^{-it_j}$ and the probability density in the angles is proportional to $\prod_{i<j}|x_i-x_j|^\beta$. Indeed the change of variables supplies exactly one factor $|g_r'|$ per node. The sum over unordered pairs in its logarithmic interaction uses $(p_kp_l-p_{k+l})/2$ after symmetrizing with $a_{kl}=a_{lk}$, and the subtracted diagonal combines with the derivative factor to give (2) after taking the modulus squared. At $r>1$ the analytic power series converges uniformly on the torus.

Use the Jack inner product
$$
 \langle p_\lambda,p_\mu\rangle_\alpha
 =\mathbf1_{\lambda=\mu}\alpha^{\ell(\lambda)}z_\lambda,
 \qquad z_\lambda=\prod_{j\ge1}j^{m_j(\lambda)}m_j(\lambda)! .
$$
Here $\ell$ denotes length and $m_j$ multiplicity. Expand $F=\sum_\lambda f_\lambda P_\lambda$ in any fixed normalization of the Jack basis with parameter $\alpha$. By [Jiang–Matsumoto, §4.1, (4.1), (4.3) and Lemma 4.2](https://arxiv.org/pdf/1102.4123#page=11), the circular inner product also makes these specializations orthogonal and their squared norms have ratio to the Jack squared norms
$$
 W_\lambda(n)=
 \begin{cases}
 \displaystyle\prod_{(i,j)\in\lambda}
 \frac{n+(j-1)\alpha-(i-1)}{n+j\alpha-i},&\ell(\lambda)\le n,\\
 0,&\ell(\lambda)>n.
 \end{cases}
$$
Thus for $\eta_r$ the ratio is the following sum with an extra factor $r^{-2|\lambda|}$ in each term. Letting $r\downarrow1$ gives
$$
 R_{n,\beta}=\sum_\lambda |f_\lambda|^2\|P_\lambda\|_\alpha^2 W_\lambda(n).\tag{3}
$$

The empty partition contributes one, so $R_{n,\beta}\ge1$. For completeness the radial limit agrees with arclength. For rectifiable Jordan curves the boundary parametrization is absolutely continuous and the angular derivatives of the radially approximated traces converge in $L^1$ by the classical Hardy-space theorem for rectifiable conformal images. Equivalently the boundary map has bounded variation, and after subtracting the leading term the angular derivative measure has one-sided Fourier spectrum, so is absolutely continuous by F. and M. Riesz; radial Poisson smoothing gives $L^1$ convergence. Together with uniform convergence of $g_r$ on the circle this proves convergence of the integrals, since the products of the arclength densities converge in $L^1$ on the product. For nonrectifiable curves, at least one arbitrarily small closed subarc has infinite length (partition the curve), and one can take $n-1$ other positive-length subarcs a positive distance apart and away from it. Lower semicontinuity of length under uniform convergence gives divergence on this product of arcs, just as for the original integral. This also matches the radial convention of [Johansson, (1.19)](https://arxiv.org/pdf/2110.11032#page=4).

For each fixed partition $W_\lambda(n)\to1$. If $\alpha\ge1$ each factor is $1+(1-\alpha)/(n+j\alpha-i)$ and increases weakly to one; so does $W_\lambda(n)$ including the zero convention. Hence
$$
 \liminf_n R_{n,\beta}\ge\|F\|_\alpha^2:=\sum_\lambda |f_\lambda|^2\|P_\lambda\|_\alpha^2,
 \tag{4}
$$
by Fatou, with increasing convergence to this value for $\beta\le2$.

## 2. Evaluation of the infinite norm

Write
$$
 B=(\sqrt{kl}\,a_{kl}),\quad \mathbf d=(\sqrt m\,d_m),\quad
 \tau=\frac{\beta-2}{4}\sqrt\alpha
      =\frac12(\sqrt{\beta/2}-\sqrt{2/\beta}).
$$
Set $p_k=0$ for $k>M$ and substitute $p_k=\sqrt{\alpha k}\,z_k$ for $k\le M$, with independent standard complex Gaussians of density $\pi^{-1}e^{-|z|^2}$. By orthogonality of monomials, the truncated squared norm is
$$
 \mathbb E\left|\exp\{-\tfrac12 z^T B_M z+\tau\mathbf d_M^T z\}\right|^2, \tag{5}
$$
using principal truncations. This holds also with infinite values by integrating the angular Parseval identities; the norms increase to $\|F\|_\alpha^2$ by retaining successively more power-sum monomials.

Symmetrizing $z$ and $-z$ shows (5) is at least its value at $\tau=0$, since $\cosh$ is at least one. The latter is precisely the truncated norm for $\beta=2$. By (4) with equality at $\beta=2$ and [Johansson, Theorem 1.3](https://arxiv.org/pdf/2110.11032#page=4), this proves necessity at every $\beta$: a finite lower limit forces the Weil–Petersson property.

For such a curve, put $D=(\operatorname{Re}\mathbf d,\operatorname{Im}\mathbf d)$ and
$$
 \mathcal K=\begin{pmatrix}
 \operatorname{Re}B&\operatorname{Im}B\\
 \operatorname{Im}B&-\operatorname{Re}B
 \end{pmatrix}.
$$
Then $D\in\ell^2\oplus\ell^2$ and $\|\mathcal K\|<1$ by JV Section 2. In coordinates $(\operatorname{Re}z,-\operatorname{Im}z)$ the exponent including the Gaussian density has quadratic form $-(I+\mathcal K_M)$ and linear coefficient $2\tau D_M$. Completing the square shows that (5) divided by its value at $\tau=0$ is
$$
 \exp\{\tau^2\langle D_M,(I+\mathcal K_M)^{-1}D_M\rangle\}.
$$
The inverses converge strongly when extended as the identity off the truncation by the uniformly convergent Neumann series. The limiting quadratic form is $I^F(\eta)/2$ by JV Lemma 2.5, (2.21), and the logarithm at $\tau=0$ tends to $I^L(\eta)/24$ by Johansson's result, also JV (1.25). Thus (4) proves (1) and the assertion for $\beta\le2$.

## 3. The resonant degree at $\beta\ge4$

Fix such a $\beta$ and put $\gamma=\beta/2=1/\alpha$. First we need
$$
 V_n:=\mathbb E_{n,\beta}|p_n|^2\ \ge\
 \begin{cases}
 c n\log n,&\beta=4,\\
 c_\beta n^{2-2\alpha},&\beta>4 .
 \end{cases} \tag{6}
$$
The endpoint is exactly [Jiang–Matsumoto, Proposition 2(iii)](https://arxiv.org/pdf/1102.4123#page=7) with $m=n$. For the second bound, the elementary symmetric function $e_n$ is a Jack polynomial up to normalization (column partition, see their (4.8)). Its infinite Jack squared norm is $(\alpha)_n/n!$, as follows either by summing $\sum_{\lambda\vdash n}\alpha^{\ell(\lambda)}/z_\lambda$ or by the generating series $(1-t)^{-\alpha}$, and $|\langle p_n,e_n\rangle_\alpha|=\alpha$ by the single-part term of $e_n$. Here $(\alpha)_n$ is the rising factorial. Its coefficient in the Jack expansion of $p_n$ therefore has modulus $\alpha n!/(\alpha)_n\asymp_\beta n^{1-\alpha}$. In $n$ circular variables $e_n=\prod_j x_j$ has squared norm one. Orthogonality proves (6).

The homogeneous part of (2) of weight $n$, specialized to $n$ variables, is of the form
$$
 F_{[n]}=G_n+c_n T_n,\qquad
 T_n=\frac12\left[(\gamma-1)(n-1)p_n-\gamma\sum_{k=1}^{n-1}p_k p_{n-k}\right], \tag{7}
$$
where $G_n$ depends only on $c_m$ with $m<n$. Indeed the divided difference in reciprocal variables is
$$
 1-\sum_{m\ge2}c_m \sum_{k=1}^{m-1}u^k v^{m-k}.
$$
In its logarithm $c_n$ first occurs at degree $n$, with the displayed monomials and a minus sign. Its contribution to $d_n$ is $(n-1)c_n$. Exponentiating introduces no other dependence on $c_n$ in weight $n$.

It is essential that the two parts of $T_n$ do not cancel the resonance. With density $W=\prod_{i<j}|x_i-x_j|^\beta$ take the positive circular generator
$$
 \mathcal L=-W^{-1}\sum_j\partial_{t_j}(W\partial_{t_j}).
$$
For $x_j=e^{-it_j}$, direct differentiation gives
$$
 \mathcal L p_n=n^2p_n+\gamma n\sum_{k=1}^{n-1}p_kp_{n-k}.
$$
Indeed the pair drift divided by $\gamma n$ is the sum over $i<j$ of $(x_i+x_j)(x_i^n-x_j^n)/(x_i-x_j)$, which expands as the indicated power-sum convolution since the exponent equals the number of variables. The two endpoint monomials give $(n-1)p_n$ after summing pairs, and the intermediate terms give $\sum_{k=1}^{n-1}(p_kp_{n-k}-p_n)$. Integration by parts gives $\langle\mathcal L p_n,p_n\rangle_{n,\beta}=\mathbb E\sum_j|\partial_{t_j}p_n|^2=n^3$; there is no collision boundary term, as $W$ is continuously differentiable for the range in use. Thus (7) yields
$$
 \langle T_n,p_n\rangle_{n,\beta}
 =\tfrac12\big[(\gamma(n-1)+1)V_n-n^2\big].
$$
By (6), $V_n/n\to\infty$. Cauchy–Schwarz now gives
$$
 \|T_n\|_{n,\beta}^2\ge c_\beta n^2 V_n \tag{8}
$$
for large $n$.

## 4. One curve at a fixed temperature

Take integers $N_1$ sufficiently large and $N_{j+1}=N_j^2$. Use only the coefficients
$$
 c_{N_j}=\frac{\sigma_j}{j\, N_j^{3/2}},\qquad \sigma_j\in\{-1,1\}.
$$
Choose $\sigma_j$ recursively to maximize the squared circular norm of (7) at $n=N_j$ between the two choices. This is well-defined by triangularity. Averaging the two squared norms and using the parallelogram identity shows the chosen norm squared is at least $\|T_n\|_{n,\beta}^2/(j^2 n^3)$.

All choices give admissible curves. In fact $\sum (m-1)|c_m|<1/4$ if $N_1$ is large; hence the divided difference stays within $1/4$ of one on the closed exterior, proving univalence and regularity there. The exterior trace is $C^{1,1/2}$, since its derivative modulus at scale $h$ is bounded by $C\sum_j N_j^{-1/2}\min(1,N_j h)=O(\sqrt h)$ after splitting at $1/h$. Further $\sum m^3|c_m|^2<\infty$, so $\int_{|w|>1}|g''/g'|^2\,dA<\infty$, giving the Weil–Petersson property by the criterion in the proof of JV Lemma 2.5. One can also extend the perturbation inside by $\sum c_m\overline w^{m-1}$, giving a bi-Lipschitz extension.

Since distinct total weights are orthogonal, (3) bounds the ratio below by this single weight's squared norm. For $n=N_j$, (6) and (8) imply
$$
 R_{n,\beta}\ge c_\beta\frac{V_n}{j^2 n}\ge
 \begin{cases}
 c\,\log(n)/j^2,&\beta=4,\\
 c_\beta n^{1-2\alpha}/j^2,&\beta>4 .
 \end{cases}
$$
Both lower bounds diverge, completing the counterexample. $\square$
