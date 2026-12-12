# One random quadratic coefficient with an arbitrary fixed perturbation

Fix any real sequence $(c_n)$. For almost every $\alpha$, the discrepancy over intervals of $x_n=\alpha n^2+c_n\bmod1$ satisfies, for every sufficiently large $N$,
$$
 \frac{\sqrt N}{\log N\,(\log\log N)^{3/2+\epsilon}}
 \ll ND_N\ll \sqrt N\log N \qquad(\epsilon>0).
$$
This variant of [the two-coefficient argument](perturbation.md) has a different lower bound. It also gives the two-coefficient conclusion with this weaker lower rate when conditioning on any fixed linear term. The exceptional set can depend on the entire perturbation. For the unperturbed case, [Aistleitner and Yesha, Theorem 1.1](https://arxiv.org/abs/2504.00708) already implies an all-index lower bound with a larger logarithmic loss via number variance.

Write $S_I(h)=\sum_{n\in I}e(hx_n)$ for an interval of $Y$ consecutive positive integers. For a finite set $\mathcal H$ of positive frequencies write
$$
 T_I(\mathcal H)=\frac1{|\mathcal H|}\sum_{h\in\mathcal H}|S_I(h)|^2 .
$$
It has expectation $Y$. We establish the following bounds when $2\le H\le Y$,
$$
 \operatorname{Var}T_I(\mathcal H)\ll
 \frac{Y^2\log(2Y)}H
 \begin{cases}
 (\log(2H))^3 & \mathcal H=[1,H]\cap\mathbb Z,\\
 \log(2H) &\mathcal H=\{p\text{ prime}:H/2<p\le H\}.
 \end{cases} \tag{1}
$$

## Multiplicative collisions

For two positive integer intervals of lengths at most $U,V$ with $U,V\ge1$, the number of ordered pairs of representations of equal products using one factor from each interval is $O(UV\log(2+U+V))$, uniformly in both translations. Write $xy=x'y'$. The $x=x'$ case contributes at most $O(UV)$. Suppose $x>x'$ and write $x-x'=a r$, $y'-y=b r$ with $a,b$ coprime, $r\ge1$. Then $a y=b x'$, so $x'=a k$, $y=b k$. The number of choices of $r$ is at most $\min(U/a,V/b)$ and $k$ lies in an interval of length at most that quantity. When any $r$ is possible the quantity is at least one, absorbing rounding. The sum of $\min(U/a,V/b)^2$ is $O(UV\log(2+U+V))$ since for each dyadic $A\ge1$ at most $UV/A^2$ pairs have $\min(U/a,V/b)\ge A$. The other ordering is symmetric, proving the bound.

For $h,k\le H$ a frequency collision after subtracting the mean has
$$
 h(n^2-m^2)=k(n'^2-m'^2)\ne0.
$$
Write $h=ga,k=gb$ in lowest ratio, and consider positive differences first. Putting $x=n-m$, $y=n+m$ and likewise $x',y'$, we have $a x y=b x'y'$. There is a factorization $b=b_1 b_2$ with $b_1\mid x,b_2\mid y$, and likewise $a=a_1a_2$ dividing the primed factors. After division the two products are equal. The two unprimed intervals now have lengths at most $O(Y/b_1),O(Y/b_2)$, with rounding absorbed since $b_i\le H\le Y$. Similarly the primed intervals have lengths $O(Y/a_1),O(Y/a_2)$. Cauchy–Schwarz on the representation counts and the product estimate above bound the number of collisions by
$$
 C Y^2\log(2Y)\,\frac{\tau(a)\tau(b)}{\sqrt{ab}},
$$
including all factor choices and both signs. The phases from $c_n$ have modulus one. In particular $h=k$ also gives $\mathbf E|S_I(h)|^4\ll Y^2\log(2Y)$ for every $h$, independently of $H$.

Summing the factor $\tau(a)\tau(b)/\sqrt{ab}$ over $h,k\le H$ costs
$$
 \le H\sum_{a,b\le H}\frac{\tau(a)\tau(b)}{\max(a,b)\sqrt{ab}}
 \ll H(\log(2H))^3
$$
by grouping $\max(a,b)$ dyadically and using $\sum_{a\le U}\tau(a)/\sqrt a\ll\sqrt U\log(2U)$. For primes between $H/2$ and $H$ the factor is $1$ on the diagonal and $O(1/H)$ otherwise. The prime number theorem gives $|\mathcal H|\gg H/\log(2H)$ for large $H$. This proves (1).

## Maximal bounds

Take $X=2^j$. The dyadic chaining argument in [the two-coefficient proof](perturbation.md) applies using (1) at all interval lengths $Y\ge H$. More explicitly, on dyadic intervals $I$ of length $Y=X2^{-r}\ge H$, require $|T_I-Y|\le X2^{-r/4}$. The exceptional probability by summing $O(2^{-r/2})$ times the variance factor from (1) is at most
$$
 C j\,(\log(2H))^b/H,
$$
where $b=3$ or $1$ respectively. Then $\sup_{N\le X}\sqrt{T_{[1,N]}}\ll\sqrt X+H$ by the norm triangle inequality, stopping before the first unused dyadic level, since the total ignored suffix length is at most $2H$.

For the lower bound use primes with $H=\lceil j^2 (\log j)^{2+2\epsilon}\rceil$. Require also the estimate $|T_{[1,N']}-N'|\le X/8$ at the bounded number of grid points $N'\ge X/2$ which are multiples of $2^{-r_0}X$ for a large fixed $r_0$, costing the same exceptional probability up to a constant. These probabilities are summable. Rounding $N$ down to this grid and controlling the suffix as in the two-coefficient proof, the additional error $2H=o(\sqrt X)$ is negligible. Hence $T_{[1,N]}\gg X$ on $X/2\le N\le X$ eventually almost surely. Parseval for the count in a translated interval of length $1/(2H)$ gives
$$
 (ND_N)^2\gg H^{-2}\sum_{h\in\mathcal H}|S_{[1,N]}(h)|^2\gg X/(H\log(2H)),
$$
as required.

For the upper bound apply Erdős–Turán with cutoff $\lceil\sqrt X\rceil$. Use all frequencies through $H$ for dyadic $j^4\le H\le 4\sqrt X$. The exceptional probabilities summed over such $H$ are $O(j^{-3}(\log j)^3)$ and hence summable. Each dyadic frequency block $H/2<h\le H$ in this range contributes $O(\sqrt X)$ by Cauchy–Schwarz. For the remaining $O(j^4)$ low frequencies use the fourth-moment estimate above. At depth $r$ the maximum over dyadic subintervals has fourth norm $O(2^{-r/4}\sqrt X j^{1/4})$, so the prefix maximum has fourth norm $O(\sqrt X j^{1/4})$. Summing with weights $1/h$ over low frequencies gives fourth norm $O(\sqrt X j^{1/4}\log j)$. The probability of exceeding $j\sqrt X$ is summable. This finishes the proof.
