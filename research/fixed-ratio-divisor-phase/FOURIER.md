# Fourier control of the fixed-ratio divisor profiles

**Companion to [A phase asymptotic for divisors in a fixed-ratio interval](PROOF.md)** (Part I). Proposed proof, pending independent review. All notation of Part I applies. We bound the possible oscillations in its asymptotic, without assuming that they are present. The positive-hit kernel in §3 is also the kernel of [Green–Sawhney’s 2025 multiplication-table announcement](https://publications.mfo.de/bitstream/handle/mfo/4400/OWR_2025_51.pdf?sequence=1#page=25); its near-constancy there predates this draft. Their [permutation analogue](https://arxiv.org/abs/2604.28116), §10 and Appendix C, studies the same kernel and Fourier mechanism. Here the kernel and its marked analogues are applied to the natural-density profiles of Part I, not claimed for the multiplication table.

For a one-periodic function write $\overline F=\int_0^1 F(t)\,dt$. For every fixed $w>0$ we have
$$
\boxed{\quad
\left|\frac{F_+(t)}{\overline F_+}-1\right|<1.1\cdot10^{-7},
\qquad
\left|\frac{F_1(t)}{\overline F_1}-1\right|<1.9\cdot10^{-6}
\quad(t\in\mathbb R).
}
\tag{1}
$$
In particular, for $p(y)=\varepsilon_1(y,w)/\varepsilon_+(y,w)$,
$$
\frac{\limsup_{y\to\infty}p(y)}{\liminf_{y\to\infty}p(y)}<1.0000041 .
$$
All the profiles $F_\alpha$ are real analytic. These estimates do **not** decide whether the ratio has a limit, in particular for $w=\log2$.

## 1. Removing the two ceilings

Recall from Part I (4)–(5) that the bridge with ceiling $m$ and endpoint $s$ has limiting end law which factors into independent bottom and top laws. Define finite measures $\mathcal L_m$ and $\mathcal T_l$, $m,l\ge0$, by multiplying the bottom law by $U_m$ and the top law for $l=m-s$ by $l+1$. The bottom includes $B$ and all bottom primes, the top its scaled locations. The full end law times $\kappa(m-s,m)$ is thus
$$
\frac1{\sqrt{2\pi}}\mathcal L_m\otimes\mathcal T_{m-s}.
$$
Both families are increasing as measures. Indeed on a finite bottom prefix with centered count sum $A$, its density relative to the independent mean-one Poisson counts and the usual conditional data is $U_{m-A}$ times the indicator of staying below or at $m$. The sequence $U_d$ is nondecreasing: $q_n(a+1,d+1)\ge q_n(a,d)$, so $(a+2)U_{d+1}\ge(a+1)U_d$ by Part I (4), and then let the integer $a\to\infty$. The top prefix with centered count sum $C$ has density $l+1+C$ times the indicator that all top prefix sums are at least $-l$. Monotonicity on cylinder events extends to the generated sigma algebra by the monotone class theorem.

Put
$$
\mathcal M=\lim_{n\to\infty}\frac{\mathcal L_n\otimes\mathcal T_n}{\sqrt{2\pi}}
$$
as an increasing limit of measures. All integrations against it can be read as increasing limits for nonnegative integrands; we do not exchange integrations by invoking any unproved finiteness of this measure. For fixed $s$ the same limit is obtained using indices $(m,m-s)$ as $m\to\infty$ by sandwiching them between equal indices. In particular null sets common to all finite measures are still null. The functions $R,L_a,\ell_a,W_\infty$ of Part I are defined on the bottom, and $f_\theta$ on the top. Versions of the latter for any fixed $\theta$ can be taken common to all top measures by almost sure convergence of the smoothing along a single subsequence for countably many finite measures, using the convergence in probability in Part I, §5. All identities below need only finitely many $\theta$ at a time.

Let $p_a=\ell_a/L_1$ if $L_1>0$, and otherwise take any fixed probability vector $p$. Define
$$
g_+(u;p)=1-e^{-u},\qquad
g_r(u;p)=\sum_{k=1}^r p^{*k}(r)\,e^{-u}u^k/k!\quad (r\ge1),
$$
where $p^{*k}$ is the $k$-fold convolution. These are the probabilities for the compound Poisson law with mean number $u$ of jumps and jump distribution $p$. The summands in Part I (21) are nonnegative. Telescope first in $m$ for fixed $s$; using the preceding increasing limits gives
$$
\Phi_\alpha(\theta)=
\int W_\infty\sum_{s\in\mathbb Z} b^s
g_\alpha(2^s R L_1 f_\theta;p)\,d\mathcal M.
\tag{2}
$$

## 2. The fractional shell

In coordinates $v=-\log_{(2)} x$ the top points form a path on $[0,\infty)$, read in increasing $v$. Under the independent mean-one Poisson reference law for the counts, with the within-shell densities of Part I (9), this is a rate-one Poisson process. We may forget sampling order within each shell, since the subsum probabilities are invariant under permutations. Let $N(v)$ be its count up to time $v$, ignoring null boundary events.

For $0\le t\le1$ let $\mathcal Q_l$ denote the independent product of the unweighted rate-one Poisson law through time $t$ with a fresh $\mathcal T_l$ starting at $t$. Then
$$
\lim_{l\to\infty}\mathcal T_l=\lim_{l\to\infty}\mathcal Q_l ,
\tag{3}
$$
and this comparison also holds after taking products with the increasing bottom measures in §1. To prove it, on $N(t)=k$ we have the measure inequalities
$$
\mathcal T_l\le\mathcal Q_{l+k},
\qquad \mathcal Q_l\le\mathcal T_{l+1}.
$$
For the first, test a nonnegative cylinder function determined by time $n$, $n$ a positive integer. The weight for $\mathcal T_l$ under the Poisson reference law is $l+1+N(n)-n$ with barriers $N(j)-j\ge-l$ for $1\le j\le n$. For $\mathcal Q_{l+k}$ use the weight $l+1+N(t+n)-n$ and barriers $N(t+j)-j\ge-l$ on $N(t)=k$. The latter conditions are weaker and the weight is larger. For the second comparison test through $t+n$. The $\mathcal Q_l$ conditions are $N(t+j)-k-j\ge-l$ through $n$, implying $N(j+1)-(j+1)\ge-l-1$ there; time 1 satisfies the latter bound automatically. The $\mathcal T_{l+1}$ weight at $n+1$ is $l+1+N(n+1)-n$, at least $l+1+N(t+n)-k-n$. Extend both comparisons from cylinders by monotone class. Passing to increasing limits on each $N(t)=k$ and summing over $k$ proves (3). Fixed shifts of either index in the product limit do not affect it.

Write $c=2^{-t}\in[1/2,1]$, so $\theta=c/2$. On the right of (3), the first $k=N(t)$ locations are at least $c$. A subsum in $(c/2,c/2+h]$ for $h<c/2$ omits all of them. Scaling the remaining locations by $1/c$ therefore gives
$$
f_{c/2}=2^{-k}c^{-1} f'_{1/2},
$$
where the prime denotes the fresh tail. This equality holds for the smoothed probabilities with widths $h,h/c$ and then for their limits: for the specified $c$, take a common almost surely convergent subsequence under all the finite measures, using the comparisons just proved for the original top function. In particular no uniform-in-phase density assertion is required.

Set $T=R L_1 f_{1/2}$. In (2), apply (3) and shift the summation index from $s$ to $s-k$. This produces the factor $\mathbb E b^{N(t)}=\exp((b-1)t)=c^{1/b-1}$, since $N(t)$ for the initial segment in $\mathcal Q_l$ is Poisson of mean $t$. The calculation may be performed on each finite product on the right of (3), then passed to the limit by monotone convergence. Hence
$$
\Phi_\alpha(c/2)=c^{1/b-1}
\int W_\infty\sum_{s\in\mathbb Z} b^s g_\alpha(2^s T/c;p)\,d\mathcal M .
\tag{4}
$$

## 3. Positive mixtures and their harmonics

Put $a=-\log b/b=0.52876\ldots\in(1/2,1)$, so $\eta+1/b-1=a$. For a function $g$ write
$$
\mathcal P_g(v)=\sum_{s\in\mathbb Z}2^{-a(s+v)}g(2^{s+v}).
$$
This is continuous one-periodic for $g(u)=1-e^{-u}$ and $g(u)=e^{-u}u^k/k!$, $k\ge1$, by geometric bounds at both ends. By Part I (22) and (4), defining
$$
d\nu=b^{3/2}2^{-\eta}W_\infty T^a\,d\mathcal M
\quad\text{on }0<T<\infty,
$$
we obtain
$$
F_\alpha(v)=\int \mathcal P_{g_\alpha(\cdot;p)}
           \big(\log_{(2)}T-v\big)\,d\nu.
\tag{5}
$$
Indeed choose $c=2^{v-\lfloor v\rfloor-1}$ and use periodicity. Configurations with $T=0$ contribute zero in (4). The measure $\nu$ is finite and nonzero since $\mathcal P_{g_+}$ is continuous strictly positive on the circle and $0<F_+(v)<\infty$. Thus (5) gives positive mixtures of translates with finite weights. In particular $\alpha=1$ uses the kernel for $k=1$ weighted by $p_1$.

Use Fourier coefficients with factor $e^{-2\pi i jv}$, and put $\omega_j=2\pi j/b$. Unfolding the sum and substituting $u=2^v$ gives
$$
\widehat{\mathcal P}_{g_+}(j)=
\frac{\Gamma(1-a-i\omega_j)}{b(a+i\omega_j)},\qquad
\widehat{\mathcal P}_{e^{-u}u^k/k!}(j)=
\frac{\Gamma(k-a-i\omega_j)}{b\,k!}.
$$
The first identity uses integration by parts with vanishing endpoint terms. Euler's gamma product gives, for $0<x\le1/2$,
$$
\frac{|\Gamma(x+it)|}{\Gamma(x)}
=\prod_{n\ge0}\left(1+\frac{t^2}{(n+x)^2}\right)^{-1/2}
\le(\cosh\pi t)^{-1/2}\le\sqrt2 e^{-\pi|t|/2},
$$
where the middle expression is the value at $x=1/2$ by the reflection formula. Apply this with $x=1-a$ and use the gamma recurrence for each higher $k$. The coefficients decay exponentially times a fixed polynomial for each profile, also after mixing, proving real analyticity.

For $q=\exp(-\pi^2/b)<6.6\cdot10^{-7}$, the sum of the absolute nonconstant coefficients divided by the constant coefficient is at most $2\sqrt2 q/(1-q)$ for the $k=1$ kernel and at most that bound times $ab/(2\pi)$ for the positive-hit kernel. Positive mixtures of translates have the same relative bounds. The displayed numerical inequalities follow for example from $0.6931<b<0.6932$, $a<0.53$, $\pi>3.1415$ and the exponential series. This proves (1). Taking upper and lower quotients of these two estimates and using Part I (1) gives the claimed bound for $p(y)$.
