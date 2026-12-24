# A sharp cyclicity test for monotone coefficient weights

Research draft. Proposed proof, pending independent review.

## 1. Statement and comparison

Suppose $\omega(n)\ge1$ is nondecreasing, tends to infinity and $\log\omega(n)=o(n)$. In the disk put
$$
 X_{\omega,2}=\left\{F=\sum_{n\ge0}a_n z^n:
 \sum_{n\ge0}\frac{|a_n|^2}{\omega(n)^2}<\infty\right\}.
$$
Cyclicity means that polynomial multiples have dense linear span, here in the norm of **one fixed space**.

**Theorem.** Every zero-free bounded holomorphic function is cyclic in $X_{\omega,2}$ if and only if
$$
 \sum_{n\ge1}\frac{\log\omega(n)}{n^{3/2}}=\infty.                     \tag{1}
$$
In the divergent case every zero-free $H^2$ function in the disk is cyclic there as well.

The same bounded-function equivalence holds in the following multivariable coefficient spaces. Let $\Omega$ be the ball or the polydisk in $\mathbb C^d$, let $c_J=\|z^J\|_{H^2(\Omega)}$, and fix $2\le p<\infty$. Use the norm
$$
 \|F\|_{X_{\omega,p}}^p=\sum_{J\in\mathbb N_0^d}
     \left(\frac{|a_J|c_J}{\omega(|J|)}\right)^p,\qquad F=\sum_J a_J z^J .
$$
No log-concavity or doubling is required.

The exponent and the divergent series are classical. See [El-Fallah–Kellay–Seip, Theorem 1 and pp.2–4](https://arxiv.org/pdf/1012.5822#page=1) for Beurling's inductive-limit setting, Nikolski's fixed Hilbert-space result for log-concave $\omega$, and their own sufficient condition $\sum (\log\omega(n))^2/n^2=\infty$ without concavity. For several variables compare [Amar–Thomas, Theorems 9–10](https://arxiv.org/pdf/1702.00729#page=5), which treat more general multivariate weight structures under other growth hypotheses. Here the multivariable statement uses one weight in the **total degree**, relative to Hardy normalization. We make no claim for arbitrary multi-index weights or for nonmonotone sequences. The negative direction uses Beurling's original construction.

Here is a strict separation from the two cited one-variable positive tests, modifying the staircase in El-Fallah–Kellay–Seip, Remark 2. Take $N_j=2^{2^j}$ and set $W(n)=\log\omega(n)=W_j=\sqrt{N_j}/j$ for $N_j\le n<N_{j+1}$, starting at $j=2$ and using zero below. The contributions to (1) are comparable to $1/j$, while the contributions to the square test are $O(1/j^2)$. For a log-concave minorant with logarithm $V$, concavity from $0$ to $N_j-1$ implies
$$
 V(n)\le\min\{W_j,C W_{j-1} n/N_j\}
 \quad(N_j\le n<N_{j+1})
$$
for large $j$, with the fixed value $V(0)$ absorbed. Its positive contribution to (1) on this block is at most $C'\sqrt{W_{j-1}W_j/N_j}$ by splitting where the two bounds agree. These are summable since $N_j=N_{j-1}^2$. The same argument works for a minorant up to a constant factor, by rescaling.

## 2. The coefficient bounds

The Hardy norm uses normalized measure on the unit sphere for the ball and on the distinguished torus for the polydisk. Monomials are orthogonal. In the polydisk $c_J=1$; in the ball $c_J^2=(d-1)!J!/(|J|+d-1)!$, for example by integrating monomials against the standard complex Gaussian and passing to polar coordinates. Thus the coefficient space consists of analytic functions: the degree-$n$ homogeneous sum is bounded in absolute value at $z$ by
$$
 \|F\|_{X_{\omega,p}}\,\omega(n)\,
 \binom{n+d-1}{d-1}^{1/2}
 \left(\sum_{|J|=n}\frac{|z^J|^2}{c_J^2}\right)^{1/2}.
$$
The last factor is at most $\binom{n+d-1}{d-1}^{1/2}\|z\|^n$ for either associated norm of $z$, by the multinomial formula for the ball. Polynomials are dense and the coordinate shifts are contractions since $c_{J+e_i}\le c_J$ and $\omega$ is nondecreasing. In particular it suffices to approximate $1$. Hardy $H^2$ embeds contractively in $X_{\omega,p}$ by $\ell^2\subset\ell^p$.

Normalize a bounded zero-free $F$ to satisfy $|F|\le1$, and fix an analytic logarithm $h$. On every radial complex line the function $-h$ has nonnegative real part, so
$$
 |h(z)|\le C/(1-\|z\|).
$$
For instance each positive-order Taylor coefficient along such a line is bounded by twice $-\Re h(0)$ by integrating the real part on circles. Write $F^s=e^{sh}$ and $P_N$ for truncation through total degree $N$.

For bounded complex $s$, Cauchy's estimate in the radial parameter at $r=1-N^{-1/2}$, $N\ge4$, gives
$$
 \|P_N F^s\|_{X_{\omega,p}}\le \|P_N F^s\|_{H^2}\le C e^{C\sqrt N}.      \tag{2}
$$
Indeed the $n$th homogeneous part on the Hardy boundary has modulus at most $r^{-n}e^{C\sqrt N}$ for $n\le N$. For real $s\ge0$, instead,
$$
 \|(I-P_N) F^s\|_{X_{\omega,p}}\le\omega(N)^{-1},                      \tag{3}
$$
by $\|F^s\|_{H^2}\le1$. This step avoids any regularization of the weight from below.

## 3. An interval of powers

Let $\ell$ be a continuous linear functional annihilating the polynomial multiples of $F$. For $s\ge1$, $F^s=F F^{s-1}$ is in their closed span: approximate the second factor by polynomials in $H^2$ and use bounded multiplication by $F$ in $H^2$. Thus
$$
 H(u)=\ell(F^{\,2\sin^2u}),\qquad u\in\mathbb R,
$$
vanishes on an open interval. The truncated functions $H_N(u)=\ell(P_N F^{2\sin^2u})$ are entire and $2\pi$-periodic, and by (3) converge uniformly on the real line to $H$. By (2), on the strip $|\Im u|\le1$ their moduli are bounded by $C e^{C\sqrt N}$. Shifting the Fourier integrals to the strip edges therefore gives an approximation to $H$ by trigonometric polynomials of degrees $k_j=\lceil C_1\sqrt{2^j}\rceil$ with errors $O(e^{-w_j})$, where
$$
 w_j=\min\{\log\omega(2^j),\sqrt{2^j}\},
$$
by using $N=2^j$ and taking $C_1$ sufficiently large. By dyadic condensation (1) yields $\sum_j w_j/k_j=\infty$: capping the nonnegative terms of a divergent series at one preserves divergence.

We spell out the interval uniqueness step. Translate $H$ to have support in $[-\pi+\eta,\pi-\eta]$ within one period. The transform $T(z)=\int_{-\pi}^{\pi} H(u)e^{-izu}\,du$ satisfies $|T(m)|\le C e^{-w_j}$ at integers $|m|>k_j$. For large real $x>0$ introduce a cutoff equal to one on the support, obtained by convolving the indicator of $[-\pi+\eta/2,\pi-\eta/2]$ with $l=\lfloor\gamma x\rfloor$ copies of uniform probability on $[-\eta/(4l),\eta/(4l)]$. Multiply this cutoff by $e^{-ixu}$. Its Fourier coefficients in modes $e^{-imu}$ are bounded by
$C\min(1,4l/(\eta|x-m|))^l$.
The sum over $|x-m|\ge x/2$ is $O(e^{-c x})$ for sufficiently small $\gamma>0$ by summing inverse powers. Pairing the absolutely convergent Fourier series with $H$ gives
$$
 |T(x)|\ll x e^{-w_j}+e^{-cx}\qquad (3k_j\le x\le 3k_{j+1}).
$$
As $k_{j+1}/k_j\to\sqrt2$ and $w_j\le k_j$, the integral of the negative log part over the real line with weight $(1+x^2)^{-1}$ diverges. But $e^{i\pi z}T(z)$ is bounded analytic in the upper half-plane. Unless it is zero, this is impossible by Jensen's formula and Fatou's lemma after mapping the disk center to a nonzero-value point (the resulting harmonic measure is comparable to that weight). Thus $H=0$ and $\ell(1)=0$. By Hahn–Banach this proves the positive direction.

For the disk extension, if $F\in H^2$ is zero-free, choose a bounded zero-free $g$ such that $gF$ is bounded; for example take $g=e^{-G}$ with $\Re G$ a positive harmonic majorant of $\log^+|F|$ obtained from the $H^2$ boundary values. Then $gF$ is in the closed polynomial span of $F$ in $H^2$ by bounded radial dilation of $g$, boundary dominated convergence and uniform polynomial approximation of the dilates. Its cyclicity in $X_{\omega,2}$ proves the assertion.

## 4. Reduction of necessity to Beurling's example

Suppose (1) converges. Put $W(n)=\log\omega(n)$ and
$$
 v(n)=1+\log(n+1)+2\sum_{j\ge0} W(2^j)\min(1,n/2^j).
$$
This is a finite-valued nondecreasing concave weight, with $v(n)\ge W(n)$ for $n\ge1$ by rounding up to the next dyadic index. It satisfies
$$
 \sum_{n\ge1}v(n)n^{-3/2}<\infty
$$
by interchanging sums, since the $j$th minimum contributes $O(2^{-j/2})$ before multiplication by $W(2^j)$, and $\sum_j 2^{-j/2}W(2^j)<\infty$ by monotonicity and (1) in the convergent case. Also $v(2n)\le2v(n)$ and $\sum e^{-\lambda_0 v(n)}\le1$ for large $\lambda_0$.

The construction in [Beurling, Theorem I, pp.217–220, with $S=\mathbb Z_{\ge0}$, $x_0=1$](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5985-11511_2006_Article_BF02391771.pdf#page=3) gives a nonzero sequence $b$ with $\sum |b_n|e^{\lambda v(n)}<\infty$ for all $\lambda>0$ annihilating, by coefficient pairing, all shifts of the bounded zero-free function $S_0(z)=\exp(-(1+z)/(1-z))$. This is precisely the example in the proof of that theorem, not just an unspecified noncyclic element. In each present space the functional
$$
 F\longmapsto\sum_n b_n a_{ne_1}
$$
is nonzero and continuous: individual coefficients are bounded by $\|F\|_{X_{\omega,p}}\omega(n)/c_{ne_1}$, and $1/c_{ne_1}$ grows at most polynomially. It annihilates all polynomial multiples of $S_0(z_1)$. This proves necessity.
