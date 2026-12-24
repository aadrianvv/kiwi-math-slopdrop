# A divergence criterion for Beurling's closure theorem without logarithmic convexity

Research draft. Proposed proof, pending independent review.

## 1. Statement

Take Beurling's setting from [*A critical topology in harmonic analysis on semigroups* (1964), pp.215–217, 223 and 226](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5985-11511_2006_Article_BF02391771.pdf). Thus $S$ is a discrete cancellative Abelian semigroup with identity $0$, and $x+y=0$ forces $x=y=0$. Write $y\le x$ if $x=y+z$ for some $z\in S$. Suppose $\omega>0$ satisfies
$$
 y\le2x\ \Longrightarrow\ \omega(y)\le2\omega(x),
 \qquad \sum_{x\in S}e^{-\lambda_0\omega(x)}\le1
 \quad\text{for some }\lambda_0>0.                                \tag{1}
$$
There is an additive $\nu:S\to[0,\infty)$, positive away from $0$ and with finite sublevel sets, such that
$$
 \omega(x)\asymp\psi(\nu(x)),\qquad
 \psi>0\text{ increasing},\qquad
 c\log r\le\psi(r)=o(r)\quad(r\to\infty).                            \tag{2}
$$
The space $A$ consists of functions with $|f(x)|\le C e^{\lambda\omega(x)}$ for some $C,\lambda>0$, with the topology in Beurling p.216. Its dual under bilinear pairing consists of $b$ with
$$
 \sum_x |b(x)|e^{\lambda\omega(x)}<\infty\qquad(\lambda>0).            \tag{3}
$$
A character is a member $\xi$ of the dual with $\xi(0)=1$ and $\xi(x+y)=\xi(x)\xi(y)$. The closure theorem says that each $f\in A$ with $\sum f(x)\xi(x)\ne0$ at every character has shifts spanning a dense subspace of $A$. Shifts are by elements of $S$, with zero extension.

**Theorem.** Under (1) and (2), the closure theorem holds if and only if
$$
 \sum_{n\ge1}\frac{\omega(nx)}{n^{3/2}}=\infty
 \qquad\text{for every nonzero }x\in S.                              \tag{4}
$$

Necessity is [Beurling, Theorem I, pp.217–220](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5985-11511_2006_Article_BF02391771.pdf#page=3), under (1) alone. His Theorem II gives sufficiency when $\psi$ is convex in $\log r$, by approximation of the convolution unit by polynomial functions on $S$. The [separation example](PROOF.md) precludes that argument in general. We prove sufficiency without that convexity, using approximate Fourier bandwidth for powers of $f$. The logarithm on the compact group of characters used below is based on Beurling's Lemma II; the scale-dependent estimates are important when (4) diverges slowly.

## 2. A uniqueness lemma

Suppose a continuous $2\pi$-periodic $H$ vanishes on a nonempty open interval and has uniform trigonometric polynomial approximants of degrees at most $k_j$ with errors $\le C e^{-w_j}$. Assume the positive integers $k_j$ grow by factors at least $1+\epsilon$ eventually, $0<w_j\le C_1 k_j$, and
$$
 \sum_j w_j/k_j=\infty.
$$
Then $H=0$.

Here is a proof of this interval uniqueness criterion. By translation arrange that $H$ is supported within $[-\pi+\eta,\pi-\eta]$ in one period for some $0<\eta<\pi$. Set
$$
 T(z)=\int_{-\pi}^\pi H(u)e^{-izu}\,du.
$$
At integers $|m|>k_j$ we have $|T(m)|\le 2\pi C e^{-w_j}$. For large real $x>0$, use a cutoff $a$ obtained by convolving the indicator of $[-\pi+\eta/2,\pi-\eta/2]$ with $l=\lfloor\alpha x\rfloor$ copies of normalized Lebesgue measure on $[-\eta/(4l),\eta/(4l)]$. It vanishes near the endpoints and equals one on the support of $H$. The Fourier series of $a(u)e^{-ixu}$ in modes $e^{-imu}$ has coefficients bounded by
$$
 C \min(1,4l/(\eta |x-m|))^l.
$$
For fixed sufficiently small $\alpha>0$ the sum for $|x-m|\ge x/2$ is $O(e^{-c_2 x})$, by comparison with the integral of an inverse power. The series is absolutely convergent and represents the cutoff product. Pair it with $H$. If $x\ge 3k_j$, the other terms all have $m>k_j$, so
$$
 |T(x)|\le C'\big(x e^{-w_j}+e^{-c_2 x}\big).
$$
Hence $\log|T(x)|\le O(\log x)-c_3 w_j$ on $[3k_j,3k_{j+1}]$ for some $c_3>0$. Integrating against $(1+x^2)^{-1}$ gives a divergent negative logarithmic integral. But $e^{i\pi z}T(z)$ is bounded analytic in the upper half-plane. Unless identically zero, its negative log part on the boundary is integrable against $(1+x^2)^{-1}$: map the disk conformally to that half-plane with center sent to a nonzero-value point and apply Jensen's formula and Fatou's lemma, noting that the resulting harmonic measure has density comparable to $(1+x^2)^{-1}$. Thus $T=0$ and $H=0$.

## 3. Normalizing the scales

Assume $S\ne\{0\}$, the other case being immediate. Fix $x_0\ne0$. By rescaling $\nu$ and adjusting $\psi$, take $\nu(x_0)=1$. Write
$$
 n_j=2^j,\quad
 w_j=\sup_{k\ge j}2^{j-k}\psi(n_k),\quad
 \theta_j=w_j/\sqrt{n_j}\qquad(j\ge0).
$$
By (1) on the multiples $n_k x_0$ and (2), $w_j\asymp\psi(n_j)$. By monotonicity of $\psi$ and the definition, $w_j\le w_{j+1}\le2w_j$. In particular $w_j=o(n_j)$, and for absolute-in-$j$ constants,
$$
 \omega(x)\le C w_j(1+\nu(x)/n_j),\qquad
 \omega(x)\ge c w_j\quad\text{if }\nu(x)\ge n_j.                      \tag{5}
$$
For the upper bound when $\nu(x)>n_j$ round $\nu(x)$ up to the next dyadic scale. On dyadic blocks of multiples of $x_0$, (4) gives $\sum_j\theta_j=\infty$.

Put
$$
 A_j=10\theta_0+\sum_{i=0}^j\theta_i,\qquad
 \delta_j=D\,A_j/\sqrt{n_j},
$$
where $D$ is a sufficiently large fixed constant to be specified. Because $\theta_{j+1}/\theta_j\in[1/\sqrt2,\sqrt2]$, we have $A_j\ge\theta_j/(1-1/\sqrt2)$ by summing the backwards geometric bound including the initial extra term. Thus $A_{j+1}/A_j\le\sqrt2$, so
$$
 \delta_j/\sqrt2\le\delta_{j+1}\le\delta_j,\qquad \delta_j\to0.
$$
The limit follows by writing $A_j/\sqrt{n_j}$ as a vanishing initial term plus $\sum_{i\le j}2^{(i-j)/2}(w_i/n_i)$.

## 4. Powers of a zero-free transform

Assume $f$ satisfies the nonvanishing hypothesis. Since the point mass at $0$ is a character, we may normalize $f(0)=1$; denote the convolution unit by $e$. Let $\chi$ range over the compact dual of the discrete group completion of $S$, into which $S$ embeds by cancellation. With respect to its normalized Haar measure write
$$
 F_\chi(s)=\sum_x f(x)\chi(x)e^{-s\nu(x)},\qquad
 h_\chi(s)=\log F_\chi(s),\qquad \Re s>0.
$$
The series is absolutely and locally uniformly convergent in that half-plane uniformly in $\chi$, by (1), (2); similarly $\chi e^{-s\nu}$ satisfies (3). Thus $F_\chi$ is zero-free. Normalize the logarithm to tend to $0$ as $\Re s\to+\infty$. It is jointly continuous in $\chi,s$: start with the uniform logarithmic series far to the right, then integrate $F_\chi'/F_\chi$ along horizontal segments, with compact-uniform convergence of the differentiated series.

Define formally
$$
 f^t=\sum_{m\ge0}\binom{t}{m}(f-e)^{*m}.
$$
At each $x$ only finitely many terms contribute because $\nu$ has a positive minimum off $0$. Thus each coefficient is polynomial in complex $t$. For all $\Re s>0$,
$$
 f^t(x)e^{-s\nu(x)}
 =\int e^{t h_\chi(s)}\overline{\chi(x)}\,d\chi.                       \tag{6}
$$
Indeed this holds by absolutely convergent binomial expansion and Haar orthogonality far to the right, then by analyticity everywhere.

By (1) and (5), for constants $c_0,C_0>0$ independent of $j,\chi$,
$$
 \Re h_\chi(s)\le C_0w_j\quad\text{if }\Re s\ge R_j:=c_0 w_j/n_j.     \tag{7}
$$
In fact for $|f(x)|\le C e^{\lambda\omega(x)}$ choose $c_0$ so the exponential damping absorbs the term proportional to $\nu(x)$ in the bound (5) for $(\lambda+\lambda_0)\omega(x)$, then use (1). Taking $s=R_j$ in (6) gives $|f^t(x)|\le e^{Cw_j}$ for $\nu(x)\le n_j$, uniformly in real $0\le t\le2$. By taking the first such $j$ and using (5) at $j-1$ this yields
$$
 |f^t(x)|\le C e^{C\omega(x)}\qquad(0\le t\le2).                     \tag{8}
$$

## 5. An adaptive Harnack estimate

The bound needed for bounded **complex** $t$ is
$$
 \sup_\chi |h_\chi(\delta_j)|\le C A_j\sqrt{n_j}.                    \tag{9}
$$
To prove it let $U_j=\sup_\chi(-\Re h_\chi(\delta_j))^+$. Choose $D$ large enough that $\delta_{j+1}\ge 2R_j$ for all $j$, possible since $R_j/\delta_j=c_0\theta_j/(D A_j)$. Apply Harnack to the nonnegative harmonic function $C_0w_j-\Re h_\chi$ in $\Re s>R_j$. The factor from the positive real point $\delta_j$ to $\delta_{j+1}$ is
$$
 \frac{\delta_j-R_j}{\delta_{j+1}-R_j}
 \le\frac{\delta_j}{\delta_{j+1}}
          \left(1+\frac{C_1\theta_j}{D A_j}\right),
$$
where $C_1$ does not depend on $D$. It follows that
$$
 \delta_{j+1}U_{j+1}
 \le\left(1+\frac{C_1\theta_j}{D A_j}\right)\delta_j U_j
      + C_2D A_j\theta_j.
$$
Since $A_{j+1}^2-A_j^2\ge\sqrt2 A_j\theta_j$, choose $D$ with $C_1/D<1$ and then $K$ large. Induction gives $\delta_j U_j\le K A_j^2$, starting from the finite initial supremum by compactness. Together with (7) this controls the real part in (9).

On $[\delta_{j+1},\delta_j]$ the same Harnack comparison bounds $C_0w_j-\Re h_\chi(s)$ by $O(A_j\sqrt{n_j})$. For real $s$ there, the analytic half-plane derivative bound gives
$$
 |h_\chi'(s)|\le
 \frac{C_0w_j-\Re h_\chi(s)}{s-R_j}
$$
by Schwarz–Pick (the constant case is immediate). Integrating along that interval costs $O(A_j\sqrt{n_j})$ since $\delta_j/\delta_{j+1}\le\sqrt2$ and $R_j\le\delta_{j+1}/2$. Sum these costs, using $\sum_{i\le j} A_i\sqrt{n_i}\ll A_j\sqrt{n_j}$ and the fixed initial bound, to obtain (9).

## 6. Recovering the unit

Let $b$ satisfy (3) and annihilate every shift of $f$. Define the continuous periodic function
$$
 H(u)=\sum_x b(x) f^{\,2\sin^2u}(x)\qquad(u\in\mathbb R).
$$
This converges uniformly by (8). For $1\le t\le2$ the binomial identity gives $f^t=f*f^{t-1}$. Pairing this with $b$ gives zero, by summing over the shifts of $f$. Indeed the absolute inner sum at $x$ costs at most $C e^{C\omega(x)}$ by (8), because each summand uses two indices $\le x$, with weights at most $2\omega(x)$, and their number is at most $e^{2\lambda_0\omega(x)}$ by (1). Thus $H$ vanishes on an open interval.

Truncate the sum for $H$ to $\nu(x)\le n_j$, obtaining an entire periodic function $H_j$ of $u$. The error on the real axis is $O(e^{-w_j})$ by (3), (5), (8). On $|\Im u|\le1$ the exponent $t=2\sin^2u$ is bounded, so (6) at $s=\delta_j$ and (9) give
$$
 \sup_{|\Im u|\le1}|H_j(u)|\le C\exp(C A_j\sqrt{n_j}).
$$
Shifting the Fourier coefficient integral up or down by $i$ bounds the tail past degree $k$ by $C\exp(C A_j\sqrt{n_j}-k)$. Take $k_j=\lceil C' A_j\sqrt{n_j}\rceil$ for a sufficiently large fixed $C'$; since $w_j\le A_j\sqrt{n_j}$ the resulting total approximation error is $O(e^{-w_j})$. Eventually $k_{j+1}/k_j$ is bounded below by a constant greater than one. Finally
$$
 \sum_j\frac{w_j}{k_j}\gg \sum_j\frac{\theta_j}{A_j}=\infty,
$$
because $A_j\to\infty$ and $A_j/A_{j-1}\le\sqrt2$ make the summands on the right comparable to $\log(A_j/A_{j-1})$ for $j\ge1$.

Section 2 implies $H=0$. Thus $b(0)=H(0)=0$ for every such annihilator. By separation the closed shift span contains $e$; it then contains every point mass by the continuous shifts and hence all of $A$ by finite truncation. This proves sufficiency.
