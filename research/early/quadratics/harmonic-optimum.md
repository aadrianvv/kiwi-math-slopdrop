# The optimum of the nonnegative harmonic-weight estimates

Here we find the optimal logarithmic powers in the joint use of the collision bound and the Parseval bound in [the selection proof](harmonics.md). This is an optimization of those estimates. It does not impose a lower bound on discrepancy losses achievable by other arguments. In particular it says nothing against cancellations in the actual covariances.

Let $w$ be any probability vector on $[1,H]\cap\mathbb Z$, $g=(h,k), a=h/g,b=k/g$, and write
$$
 E_M(w)=\sum_{h,k\le H}\frac{w_h w_k}{\sqrt{ab}}\,W_M(a)W_M(b),
 \qquad W_1(n)=1,\quad W_2(n)=\tau(n).
$$
With $L=\log H$ and $M=1,2$, define
$$
 Q(c)=1-c+c\log c,\quad z=z(c)=(\sqrt{M^2+4c}-M)/2,\quad
 f_M(c)=2c\log(M+z)-z^2,\quad V_M(c)=\max(Q(c),f_M(c))
$$
on $0\le c\le1$, taking $Q(0)=1$. Then
$$
 \begin{split}
 \inf_w H E_M(w)&=L^{\min_c V_M(c)+o(1)},\\
 \inf_w H^2\|w\|_\infty E_M(w)&=L^{\min_c (Q(c)+V_M(c))+o(1)} .              \tag{1}
 \end{split}
$$
For $M=1$ the first assertion to this precision is [de la Bretèche, Munsch and Tenenbaum, Theorem 1.1](https://arxiv.org/abs/1906.12203). Their $T_N$ is exactly the first infimum for $M=1$. The lower bound below adapts their harmonic Cauchy–Schwarz argument to divisor weights. The second assertion reflects a cost that is absent when bounding the variance alone.

## Upper bounds

Apply the construction of the selection proof at any fixed $0<c<1$ with $z=z(c)$, allowing either sign of the strict inequality there. The same proof bounds the dyadic contribution for $R\le\sqrt H$ by
$$
 H L^{-Q(c)+o(1)} (\log(2R))^{f_M(c)-Q(c)-1},
$$
using $c=z(M+z)$ and the uniform errors there. Its sum is at most $H L^{V_M(c)-2Q(c)+o(1)}$, and this same bound holds for the remaining ranges by the last estimate in the selection lemma. The sum applies also to $W_2$, since on the selected set the reduced factors are squarefree. The uniform weights on that set therefore satisfy
$$
 H\|w\|_\infty\le L^{Q(c)+o(1)},\qquad H E_M(w)\le L^{V_M(c)+o(1)}.          \tag{2}
$$
This proves the upper bounds by continuity.

## Lower bounds

Use only primes $p> M^2+1$ and write $\omega_*(n)$ for their count among the distinct prime divisors of $n$. Let $c$ be a weighted median of $\omega_*(h)/\log L$, capped at one. Then
$$
 H\|w\|_\infty\gg L^{Q(c)},\qquad H E_M(w)\gg L^{Q(c)} .                     \tag{3}
$$
Indeed if $c=1$ these are immediate by averaging and the diagonal, respectively. Otherwise at least half the mass lies on $O(H L^{-Q(c)})$ integers. To check this, for $0<c<1$ use the majorant $c^{\omega_*(h)-c\log L}$ for the corresponding lower tail. The mean-value bound $\sum_{h\le H} c^{\omega_*(h)}\ll H L^{c-1}$ is uniform by the same logarithmic argument as in the selection proof, this time factoring off one entire prime power. Indeed $\sum_{p^k\le x} k\log p\ll x$, and the terms beyond the first powers in the Euler product cost a bounded factor. The case $c=0$ follows by continuity. Now use averaging and diagonal Cauchy–Schwarz to get (3).

For the other tail define a nonnegative multiplicative weight $B(d)$ supported on numbers whose prime factors exceed $M^2+1$, by
$$
 B(p^j)=p^j(1-M^2/(p-1))\quad (p>M^2+1,\ j\ge1).
$$
Then
$$
 \sum_{d\mid(h,k)} B(d) M^{\omega_*(h/d)+\omega_*(k/d)}
 \le (h,k)M^{\omega_*(a)+\omega_*(b)}.                                     \tag{4}
$$
Indeed at a retained prime with smaller valuation $u>0$, the contributions below valuation $u$ are at most $M^2\sum_{j<u}p^j\le p^uM^2/(p-1)$. The last term is $B(p^u)$ for equal valuations, and $M B(p^u)$ otherwise. At valuation zero or an omitted prime the inequality is immediate.

Let $X_d=\sum_{h\le H,d\mid h} w_h M^{\omega_*(h/d)}/\sqrt h$. From (4), $\sum_d B(d) X_d^2\le E_M(w)$. With $d$ restricted to the support of the weight,
$$
 \sum_{d\le H}z^{\omega(d)}X_d
 \ge \sum_{h\le H}\frac{w_h}{\sqrt h}(M+z)^{\omega_*(h)}
 \ge \frac{(M+z)^{c\log L}}{2\sqrt H}.
$$
In the first inequality select entire prime powers in the divisors. The second uses the median, still valid after capping. Meanwhile $\sum_{d\le H}z^{2\omega(d)}/B(d)\ll L^{z^2}$ by the Euler product, since the local factors are $1+z^2/p+O(p^{-2})$ uniformly. Cauchy–Schwarz gives
$$
 H E_M(w)\gg L^{f_M(c)}.
$$
Together with (3), this proves (1).

## Consequences

The function $Q$ is strictly decreasing and $f_M$ strictly increasing with derivative $2\log(M+z)$ in the interior. Let $c_0$ denote their unique intersection. The first minimum is $Q(c_0)$. For the second, the minimum is attained at $c_*=\max(c_0,c_1)$, where $z(c_1)(M+z(c_1))^3=1$, since $(Q+f_M)'=\log(z(M+z)^3)$. The resulting exponents in the discrepancy denominator are
$$
 \frac{1+Q(c_*)+V_M(c_*)}{2}
  \approx
  \begin{cases}
 0.66525019 & M=1,\\
 0.88344847 & M=2.
 \end{cases}
$$
Indeed the variance for the probability-weighted mean is bounded by $O(Y^2 j^{M-1} E_M(w))$, and Parseval gives $(N D_N)^2\gg X/(H^2\|w\|_\infty)$ once the weighted mean is at least a constant times $X$. Thus at the selected $c$ take $H=\lceil j^M(\log j)^{1+V_M(c)+\epsilon}\rceil$ in the same argument. Every strictly larger exponent than the indicated minimum works. For instance one can use $c=0.525$ for $M=1$ to get $0.6653$ in place of $0.6666$.
