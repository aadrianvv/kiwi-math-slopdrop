# Asymptotically sharp complex Markov–Bernstein comparison on the half-line

Research draft. This concerns [Protasov, *Generalized Markov-Bernstein inequalities and stability of dynamical systems*, Definition 1 and Conjecture 1](https://arxiv.org/pdf/2209.12250#page=5), not the distinct Protasov–Jungers discretization bound.

## 1. Statement

Take a multiset of $n$ complex numbers $h_j$ with $|h_j|\le1$ and $\operatorname{Re} h_j>0$. Use the complex span of $t^k e^{-ht}$, one block $0\le k<$ multiplicity for each distinct $h$. Let $M_{\ell,n}$ denote the supremum of $\|p^{(\ell)}\|_\infty/\|p\|_\infty$ for nonzero functions in such spaces on $[0,\infty)$, allowing all these multisets. Let $m_{\ell,n}$ denote the analogue with real parameters and real coefficients. Then
$$
 \boxed{\displaystyle
 M_{\ell,n}\sim m_{\ell,n}\sim
 \frac{8^\ell \ell!}{(2\ell)!}n^\ell
 \qquad \left(1\le\ell=o((n/\log n)^{2/3})\right).}
 \tag{1}
$$
This is a ratio result as $n\to\infty$, not the conjectured finite equality. It includes $M_{1,n}\sim4n$ and $M_{2,n}\sim16n^2/3$. It concerns the complex span as defined, not a separate operation of taking all real parts and normalizing their real sup norms.

The real lower bound is extracted from the Sklyarov and Protasov estimates below. For the complex upper bound, taking a square root in the time variable allows an entire-function estimate. A common imaginary shift eliminates one error in the Laplace expansion; its cost is paid by the loss in the sum of the real parts.

## 2. An angular bound

Normalize $|p(t)|\le1$ on the positive half-line. The spaces are invariant under forward translation, so a bound at zero suffices. Put
$$
 P(z)=p(z^2/n),\quad
 R=n^{2/3}(\log n)^{1/3},\qquad
 \eta=(\log n/n)^{2/3}.
$$
For all sufficiently large $n$ we claim
$$
 |P(z)|\le \exp\left((2\sqrt2+C\eta)|\operatorname{Im}z|\right),
 \qquad |z|\le R/2 ,
 \tag{2}
$$
with an absolute constant $C$. Write $h_j=a_j+i b_j$, $\delta=1/n$, $S_0=\sum a_j$, $S=S_0+1$, and set
$$
 \beta=\frac{\sum_j(a_j+\delta)b_j}{S},\qquad
 \mu_j=h_j+\delta-i\beta,\qquad
 q(t)=e^{(-\delta+i\beta)t}p(t).
$$
We have $\|q\|_{L^2(0,\infty)}\le\sqrt{n/2}$, $|\mu_j|\le3$, $\sum\operatorname{Re}\mu_j=S$, and $\sum\operatorname{Im}(\mu_j^2)=0$.

The Laplace transform is rational:
$$
 F(s)=\int_0^\infty q(t)e^{-st}\,dt=\frac{U(s)}{\prod_j(s+\mu_j)},\qquad \deg U<n .
$$
Define
$$
 B(s)=\prod_j\frac{s-\bar\mu_j}{s+\mu_j},\qquad
 G(s)=B(s)\overline{F(-\bar s)} .
$$
The latter has the same denominator as $F$ and numerator degree less than $n$, so is the transform of a function on the positive half-line, of the same $L^2$ norm as $q$ by Plancherel. By Cauchy–Schwarz, in the right half-plane both transforms are bounded by $C\sqrt{n/\operatorname{Re}s}$. In the left half-plane use $F(s)=B(s)\overline{G(-\bar s)}$.

Uniformly for $|s|\ge6$,
$$
 \log B(s)=-2S/s+O(S/|s|^3).
$$
Indeed the second coefficient vanishes by the choice of $\beta$. For $k\ge3$ the numerator in each degree-$k$ term of the log expansion is a difference between the $k$th powers of $\bar\mu_j$ and $-\mu_j$, at most $2k\,3^{k-1}\operatorname{Re}\mu_j$ in absolute value, before division by $k$. Thus on $|s|=r\ge6$, off the imaginary axis,
$$
 |F(s)|\le C\sqrt{\frac{n}{|\operatorname{Re}s|}}\,
 \exp\big(\max(0,\operatorname{Re}(-2S/s))+C S/r^3\big).
 \tag{3}
$$

By residues, also for complex $t$,
$$
 q(t)=\frac{1}{2\pi i}\int_{|s|=r}F(s)e^{st}\,ds.
$$
This follows termwise from partial fractions and includes repeated poles. For $|z|=R$, $t=z^2/n$, choose $r=\max(6,\sqrt{2nS}/R)$. When $r=\sqrt{2nS}/R$, the maximum on the contour of $\operatorname{Re}(st-2S/s)$ is $2\sqrt{2S/n}|\operatorname{Im}z|$. Indeed writing $s=re^{i\theta}$, $z=Re^{i\phi}$ gives a constant times $\cos(\theta+2\phi)-\cos\theta$. If $r=6$ due to clipping, both terms are instead $O(R^2/n)$.

There is a distinction between (3) and the full exponent $st-2S/s$: the latter is used in the **left** half of the contour. To avoid a positive term of order $R$ near the real diameter, retain only the arc with $\operatorname{Re}s\le 1/n$ and close by the vertical chord $\operatorname{Re}s=1/n$. All poles remain inside. On the piece $0\le\operatorname{Re}s\le 1/n$ of the arc the difference from the full exponent is at most $2S/(nr^2)=O(1)$. On the chord the right-half-plane bound is $O(n)$, and
$$
 \operatorname{Re}(st)\le R^2/n^2 + r |\operatorname{Im}t|
 \le R^2/n^2 + 2\sqrt{2S/n}|\operatorname{Im}z|
$$
in the unclipped case, and $O(R^2/n)$ in the clipped case. All prefactors after integration are polynomial in $n$ (the $|\cos\theta|^{-1/2}$ singularity is integrable).

On restoring the factor $e^{(\delta-i\beta)t}$ we have proved, on $|z|=R$,
$$
 \log |P(z)|\le
 \left(2\sqrt{2S/n}+2|\beta|R/n\right)|\operatorname{Im}z|
 +\begin{cases}
 O(\log n+R^3/n^2),& S\ge n/2,\\
 O(\log n+R^2/n),& S<n/2 .
 \end{cases}
 \tag{4}
$$
Indeed in the first case $r$ is unclipped and $S/r^3=O(R^3/n^2)$, while always $S/r^3=O(R^2/n)$.

On the real diameter $|P|\le1$. By the maximum principle applied to $\log|P|$ in each half disk, a bound $c|\operatorname{Im}z|+E$ on the outer arc becomes $(c+C E/R)|\operatorname{Im}z|$ for $|z|\le R/2$: the harmonic measure of the upper semicircle is $(2/\pi)\arg((R+z)/(R-z))$ in the upper half disk, and analogously below. For $S<n/2$ the resulting coefficient is at most $2+o(1)$, since $|\beta|\le1$. For $S\ge n/2$, put $u=1-S_0/n\in[0,1]$. Then $|\beta|^2\lesssim u$ by weighted Cauchy–Schwarz and $b_j^2\le2(1-a_j)$. Thus
$$
 2\sqrt{2S/n}+2|\beta|R/n
 \le 2\sqrt2-\sqrt2 u+O(1/n)+O(\sqrt u\,R/n)
 \le 2\sqrt2+O(\eta).
$$
Finally $(\log n+R^3/n^2)/R=O(\eta)$, proving (2).

## 3. Local Bernstein estimate

Here is a finite-contour version to keep track of the derivative order. Suppose $f$ is holomorphic near the square $|\operatorname{Re} w|,|\operatorname{Im} w|\le L$ and $|f(w)|\le e^{|\operatorname{Im}w|}$ there, where $L=(j+1/2)\pi$ for some positive integer $j$. For integers $1\le k\le L/4$,
$$
 |f^{(2k)}(0)|\le 1+O(k/L).
 \tag{5}
$$
To see this integrate
$$
 f(w)\frac{T(w)}{w^{2k+1}\sin w},\qquad
 T(w)=\sum_{l=0}^{k-1}\frac{(-1)^l w^{2l+1}}{(2l+1)!}
$$
around the square. The integral divided by $2\pi i$ is $O(1/((2k-1)!L))$: $f/\sin$ is bounded on the contour and the terms in $T$ are dominated by a geometric series back from the last term. The residue at zero is
$$
 \frac{f^{(2k)}(0)}{(2k)!}-\frac{(-1)^k f(0)}{(2k+1)!}.
$$
At $w=m\pi\ne0$ it is $(-1)^m f(m\pi)T(m\pi)/(m\pi)^{2k+1}$. The quotient $T(m\pi)/(m\pi)^{2k+1}$ has sign $(-1)^{k-1}$: the Taylor remainders of sine on the positive axis have alternating signs, starting from $x-\sin x\ge0$ and integrating twice at each step, and the quotient is even. Thus when the residue equation is solved for $f^{(2k)}(0)/(2k)!$, the total absolute weight of the real samples, including zero, is achieved by $f(w)=\cos w$. Applying the same contour estimate to cosine shows that this weight is at most $1/(2k)!+O(1/((2k-1)!L))$. This proves (5).

Apply (5) to $f(w)=P(w/\tau)$ with $\tau=2\sqrt2+C\eta$ from (2), choosing $L\asymp R$ with $\sqrt2 L\le\tau R/2$. Then for $\ell$ in the asserted range,
$$
 |p^{(\ell)}(0)|=\frac{n^\ell \ell!}{(2\ell)!}|P^{(2\ell)}(0)|
 \le\frac{n^\ell \ell!}{(2\ell)!}\tau^{2\ell}\big(1+O(\ell/R)\big)
 =(1+o(1))\frac{8^\ell\ell!}{(2\ell)!}n^\ell .
$$

## 4. The real lower bound in the growing-order range

Use [Protasov, p. 10, Theorem 3, (9)](https://arxiv.org/pdf/2209.12250#page=10), based on [Sklyarov's Laguerre-weight estimates](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=4525&wshow=paper). The lower bound there, for $\ell<n$, is
$$
 m_{\ell,n}\ge\sum_{j=0}^\ell
 \left(1-\frac{j}{2(n-1)}\right)
 \frac{8^j \binom{n-1}{j}\binom{\ell}{j}}{\binom{2j}{j}} .
$$
For growing $\ell$, keeping only the last term can lose the leading asymptotic. Divide by $8^\ell\ell!\,n^\ell/(2\ell)!$, put $d=\ell-j$ and $\Lambda=\ell^2/(2n)$. The resulting lower bound is
$$
 \sum_{d=0}^\ell \frac{\Lambda^d}{d!}
 \left(1-\frac{\ell-d}{2(n-1)}\right)
 \prod_{i=0}^{2d-1}\left(1-\frac{i}{2\ell}\right)
 \prod_{i=1}^{\ell-d}\left(1-\frac{i}{n}\right).
$$
The last product is at least $\exp(-\Lambda-O(\ell/n+\ell^3/n^2))$ uniformly in $d$, by using the product up to $\ell$ and expanding its logarithm. The first product is at least $1-d^2/\ell$ by the elementary product inequality, a lower bound still valid when we declare that product zero for $d>\ell$. For $D$ Poisson of mean $\Lambda$, $\mathbb E D^2/\ell=(\Lambda+\Lambda^2)/\ell=O(\ell/n+\ell^3/n^2)$. Thus the sum is at least $1-O(\ell/n+\ell^3/n^2)$ whenever this error tends to zero. This proves the matching lower bound, and (1) follows since $m_{\ell,n}\le M_{\ell,n}$.
