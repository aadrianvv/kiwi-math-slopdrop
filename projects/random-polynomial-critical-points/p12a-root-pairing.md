# Nearest critical points of Weyl polynomials

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r043.md)

For iid real or complex coefficients with $0<\mathbb E|X-\mathbb E X|^2<\infty$ write
$$
 P_n(z)=\sum_{k=0}^n X_k(\sqrt n z)^k/\sqrt{k!}.
$$
At each root $z$ let $c$ be its nearest critical point, breaking ties measurably. With $U$ uniform on the unit disk and $V$ independent of $U$ with planar density
$$
 \frac{4}{\pi(1+2|v|^2)^3},
$$
we have weakly in probability
$$
 \frac1n\sum_{P_n(z)=0}\delta_{(z,\sqrt n(1/[n(z-c)]-\bar z))}
 \longrightarrow \mathcal L(U,V).
$$
Count roots with multiplicity, ignore identically zero polynomials and assign arbitrary marks to undefined expressions. Even the fraction of multiple roots tends to zero, as seen below.

This proves the Weyl case of [Kabluchko and Seidel, Conjecture 4.1](https://arxiv.org/abs/1807.02140v1), since the unscaled reciprocal displacement converges empirically to the law of $\bar U$. It also identifies the heavy-tailed limit suggested after their Conjecture 4.2. With $\sqrt n$ in place of $\sqrt{n/\log n}$ in their (13), the marks are
$$
 |z|^2\sqrt n\big(n(z-c)-1/\bar z\big),
$$
with limiting law $-U V/\bar U$, equal in distribution to $V$ by rotation invariance. These consequences follow by continuous mapping away from $U=0$.

## Statement and scope

Kabluchko and Seidel (arXiv:1807.02140v1, §4, pp. 7–9) consider three models with zeros asymptotically uniform on the unit disk: (a) $n$ independent uniform roots, (b) the Weyl polynomial above, (c) $\det(A_n-z\sqrt n)$ for an $n\times n$ matrix with iid entries. For each zero $Z_{k,n}$ let $\zeta_{k,n}$ be a nearest critical point. Their Conjecture 4.1 states that, "for all three models, under appropriate moment conditions", the measure $\nu_n$ with atoms $1/(n(Z_{k,n}-\zeta_{k,n}))$, normalised to a probability measure, converges in probability (in the weak topology) to the uniform law on the unit disk. Their Conjecture 4.2 is the Gaussian law of the marks $d_{k,n}$ of their (13) for model (a) only; after it they report that simulations suggest a heavy-tailed, non-normal limit for Weyl polynomials.

What is established for P12a:

- **Model (b), this file.** The theorem displayed at the top, for iid real or complex coefficients with $0<\mathbb E|X-\mathbb EX|^2<\infty$ (no other moment, density or mean condition). It gives Conjecture 4.1 for model (b) in the stronger joint form $(z,1/[n(z-c)])\to(U,\bar U)$, and the $\sqrt n$-scale fluctuation law $V$; explicitly $\Pr(|V|>r)=(1+2r^2)^{-2}$, so $\mathbb E|V|^2=1/2$ and $\mathbb E|V|^4=\infty$.
- **Model (c), [companion note](supporting/weyl/char.md).** Conjecture 4.1 in the joint form $(z,R(z))\to(U,\bar U)$ for real iid entries, or complex iid entries with independent symmetric real and imaginary parts of variance $1/2$, in both cases centered with finite moments of all orders. This uses the bulk universality theorems of Maltsev–Osman (arXiv:2310.11429v5, Thm 2.2, (2.18)) and Osman (arXiv:2402.04071v3, Thm 2.2, (2.15)) as black boxes. No fluctuation law is claimed for model (c) here; for complex Ginibre see [P12b](p12b-ginibre-fluctuations.md).
- **Model (a).** Conjectures 4.1 and 4.2 follow directly from O'Rourke and Williams (arXiv:1810.06781v1, Theorem 2.9; Theorem 2.8 in v3) by the short argument in the [companion note](supporting/weyl/char.md); no novelty is claimed for this case.

## Local fields

By scaling we may assume unit variance. We first give the local argument for mean zero. Fix a nonreal $u$ inside the disk. In the compact-open topology
$$
 f_{n,u}(w)=e^{-n|u|^2/2-\sqrt n\bar u w}P_n(u+w/\sqrt n)
  \Rightarrow F(w)=\sum_{k\ge0}G_kw^k/\sqrt{k!},
$$
where the $G_k$ are independent standard circular complex Gaussians of second moment one. At two such centers $u,v$ with $u\ne v,\bar v$ the limits are independent.

Indeed the squared coefficient magnitudes multiplying $X_k$ at $w$ are $e^{|w|^2}$ times Poisson masses of mean $|\sqrt n u+w|^2$. The maximum tends to zero by Stirling, and the sum beyond $n$ is exponentially small for bounded $w$. Thus Lindeberg holds for every fixed real linear combination of evaluations by the finite second moment. By Cauchy-Schwarz, extending covariance sums to infinity costs exponentially little. The full Hermitian covariance at the same center equals $e^{w\bar t}$ by the exponential series. Between centers its modulus is
$$
 e^{(|w|^2+|t|^2)/2-|\sqrt n (u-v)+w-t|^2/2}.
$$
The unconjugated covariance modulus has the same formula with $v,t$ conjugated and factor $|\mathbb E X^2|$, so tends to zero even at the same nonreal center. This proves finite-dimensional convergence. Bounded second moments on compacts give tightness by the disk mean-value inequality on slightly larger disks and Montel's theorem.

For nonzero mean, apply this result to the centered coefficients. The deterministic mean contribution vanishes locally uniformly. Indeed, up to a common factor of bounded modulus it is a sum of the coefficient magnitudes above times $\exp(ik\arg(\sqrt n u+w))$. The magnitudes are unimodal with maximum $O_u(n^{-1/4})$ on each fixed compact set by the Poisson estimate. The geometric partial sums are uniformly bounded there for large $n$ since $u$ is nonreal. Summation by parts gives $o(1)$.

## Local marks

Realize convergence almost surely by Skorokhod representation, jointly for two centers when needed. In $|w|<1$ the limiting zeros are a.s. simple, with none on the boundary. Indeed the constant Gaussian coefficient is independent of the others and has a density, and both the critical values and the image of the boundary for the nonconstant part have zero planar area. For each such zero $w$ there is exactly one nearby simple zero $w_n\to w$ of $f_{n,u}$, exhausting the window for large $n$. Similarly the critical points of the original polynomial in local coordinates are zeros of
$$
 f_{n,u}+f_{n,u}'/(\sqrt n\bar u).
$$
This has precisely one zero $t_n\to w$ in a small disk around $w$, again by locally uniform convergence. Hence this is the unique nearest critical point to $w_n$ for large $n$. Write $f_{n,u}(x)=(x-w_n)g_n(x)$. By Cauchy's formula $g_n$ and its derivative converge near $w$ to $F(x)/(x-w)$ and its derivative. With $z=u+w_n/\sqrt n$, $c=u+t_n/\sqrt n$, the critical equation gives exactly
$$
 \sqrt n\big(1/[n(z-c)]-\bar z\big)
 =g_n'(t_n)/g_n(t_n)-\bar w_n
 \to F''(w)/(2F'(w))-\bar w.
$$

For a bounded continuous real test function $\phi$ let $S_n(u)$ be the sum of its values on the original marked roots in this window. Its limit $S(u)$ is the sum of $\phi(u,F''(w)/(2F'(w))-\bar w)$ over limiting zeros in the window. By the marked Kac-Rice formula
$$
 \mathbb E S(u)=\int_{|w|<1}\frac{dA(w)}{\pi}
 \mathbb E\left[|G_1|^2\phi\left(u,G_2/(\sqrt2 G_1)\right)\right]
 =\mathbb E\phi(u,V).
$$
Indeed $x\mapsto e^{-|w|^2/2-\bar w x}F(w+x)$ has the same Gaussian law as $F$ by its covariance. At $x=0$ conditioning its value to vanish leaves derivatives $G_1,\sqrt2 G_2$ independent, with the Jacobian factor $|G_1|^2$ and value density $1/\pi$. The exponential multiplier subtracts $\bar w$ in the derivative ratio and cancels in the product of Jacobian with value density. Equivalently this Kac-Rice step follows by integrating the independent Gaussian constant coefficient against the area formula for the negative nonconstant part. Under the displayed size bias $|G_1|^2$ has density $se^{-s}$ on $s>0$, so mixing densities $2se^{-2s|v|^2}/\pi$ gives the stated density. In particular the mean window count is one.

## Averaging without any moment bound on local counts

Choose $u,v$ independently uniformly in the unit disk, independently of the polynomial. Joint convergence in distribution of the two test sums and their window counts $C_n(u), C_n(v)$ now follows by integrating the fixed-center convergence against bounded continuous tests. The limiting windows are independent. Deterministically given the polynomial,
$$
 B_n=\mathbb E_u C_n(u)\le1,
$$
because each of at most $n$ roots is covered with probability at most $1/n$. Thus the counts and their product, whose expectation is $\mathbb E B_n^2\le1$, are uniformly integrable. Indeed each nonnegative variable converges in law to a variable of expectation one, forcing convergence of first moments by truncation. Consequently $\mathbb E B_n\to1$. By domination the test sums and their product converge in expectation. Hence $\mathbb E_u S_n(u)$ converges in mean square to $\mathbb E\phi(U,V)$ by the two independent limiting windows. The difference between this average and the desired normalized empirical integral is at most $\|\phi\|_\infty(1-B_n)$, tending to zero in mean. The same count argument applied to the multiple-root count in the window, which tends locally to zero, proves the negligible fraction assertion. A countable convergence-determining class gives weak convergence in probability.

See the companion proofs for [iid matrices and independent roots](supporting/weyl/char.md) and [complex Ginibre fluctuations](p12b-ginibre-fluctuations.md).

## Prior work and what is new

- **Source of the question.** [Kabluchko and Seidel](https://arxiv.org/abs/1807.02140v1), §4: Conjecture 4.1 (all three models), Conjecture 4.2 (independent roots) and the remark after it on a heavy-tailed Weyl limit. Their Theorem 2.2 gives the fluctuation of the critical point next to one prescribed root in model (a).
- **Independent roots.** [O'Rourke and Williams](https://arxiv.org/abs/1810.06781v1), Theorem 2.9 (Theorem 2.8 in v3), locate and give joint Gaussian fluctuations for the critical points next to several prescribed roots; model (a) of both conjectures follows from it.
- **Pairing heuristics and conditional pairing.** [Dennis and Hannay](https://arxiv.org/abs/nlin/0209056) derive by a mean-field electrostatic argument, ignoring fluctuations, that in the chaotic analytic function and the Ginibre characteristic polynomial each zero far from the origin has a saddle at distance about $1/|z|$ radially inwards (unscaled coordinates); this is the leading-order content of Conjecture 4.1 for models (b), (c), without proof. [Hanin](https://arxiv.org/abs/1207.4734v1) computes zero–critical point correlations for Hermitian Gaussian (Shiffman–Zelditch) polynomials, and [Hanin](https://arxiv.org/abs/1305.6105v1) proves pairing for random polynomials and random meromorphic functions conditioned to vanish at a fixed point.
- **Closest global result.** [Feng, arXiv:2606.09712](https://arxiv.org/abs/2606.09712) (June 2026) proves an empirical law of nearest zero–critical point distances for the Gaussian SU(2) polynomial, at leading order only and for a different model; it does not treat Weyl polynomials or random matrices.
- **Tools.** Local convergence to the Gaussian entire function, Hurwitz's theorem and the (marked) Kac–Rice formula for Gaussian analytic functions are standard (see Hough, Krishnapur, Peres and Virág, *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, AMS 2009). Model (c) rests on the bulk universality of [Maltsev and Osman](https://arxiv.org/abs/2310.11429v5) and [Osman](https://arxiv.org/abs/2402.04071v3) and on the circular law (Tao–Vu).

**What this writeup adds.** A proof of Conjecture 4.1 for Weyl polynomials under a finite second moment only, in the joint form with the root position, together with the identification of the $\sqrt n$-scale limit $V$ with density $4/(\pi(1+2|v|^2)^3)$ of the marks that Kabluchko and Seidel observed numerically to be heavy-tailed; and, in the companion note, a proof of Conjecture 4.1 for characteristic polynomials of iid matrices with all moments finite (complex case: independent symmetric components). The averaging step (uniform integrability from $B_n\le1$) avoids any moment bound on local zero counts. No earlier proof of either case was found (searches listed in the [review report](../../review/reports/r043.md)); this is a negative search result, not a priority claim.

## Reproducibility

The proof uses no computation, and nothing is bundled. Role: none.
