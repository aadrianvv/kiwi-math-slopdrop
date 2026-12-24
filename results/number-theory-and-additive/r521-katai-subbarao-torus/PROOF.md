# A non-subgroup joint difference set for the Kátai–Subbarao conjecture

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r521.md). This is not peer review or formal verification.



## 1. Statement and scope

Write $\mathbb T=\mathbb R/\mathbb Z$ additively, and use the maximum of the coordinate distances $\|x\|=\operatorname{dist}(x,\mathbb Z)$ on its powers. For a completely additive function $f$ (so $f(mn)=f(m)+f(n)$ with no coprimality condition), put
$$
U(f)=\bigcap_{M\ge1}\overline{\{f(n+1)-f(n):n\ge M\}} .
$$

**Theorem.** There exists a completely additive $f:\mathbb N\to\mathbb T^4$ for which
$$
U(f)=\bigcup_{j=1}^4 H_j,\qquad
H_j=\{x\in\mathbb T^4:x_j=0\}.
\tag{1}
$$
Moreover for **every** continuous homomorphism $\Phi:(\mathbb R_{>0},\times)\to\mathbb T^4$, the set of limit points of $(f(n)-\Phi(n))_{n\ge1}$ is $\mathbb T^4$.

Taking $\Phi=0$ verifies both density of the range and the stronger tail-density hypothesis. The union in (1) is not a subgroup (sum two points with complementary nonempty supports and all supported coordinates $1/2$). Even just the inclusion $f(\mathbb N)-\Phi(\cdot)\subseteq U(f)$, meaning $f(n)-\Phi(n)\in U(f)$ for all $n$, is impossible. This refutes the compact-group conjecture of Kátai and Subbarao, as printed in [Kátai, *Research problems in number theory III* (2006), §2.1, Conjecture 1](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1511-15.pdf#page=2) and [Kátai, *Algebra and Discrete Mathematics* 3 (2007), p.94, Conjecture 6](https://admjournal.luguniv.edu.ua/index.php/adm/article/download/860/390#page=8).

In contrast, [Klurman–Mangerel, Theorem 1.6](https://arxiv.org/pdf/1707.07817#page=4) proves the **scalar** Kátai–Subbarao result. Indeed every nonzero integer character of our torus takes $U(f)$ onto the entire circle: on some $H_j$ the character is still nontrivial. The example is also consistent with simultaneous recurrence to zero; see [Leung, pp.1–2](https://arxiv.org/pdf/2608.27418#page=2) for the distinction between simultaneous recurrence and a scalar limit-set theorem for linear fractional arguments.

The construction uses the prime-block approximation idea of [Matomäki–Radziwiłł–Tao, Appendix B](https://arxiv.org/pdf/1503.05121#page=29). Here we must cover **every** sufficiently large integer, including those with large prime powers, not just most integers at selected scales. We rotate four coordinates with a quantitative time bound, and fit three extra test ratios at each stage to give equality in (1).

## 2. Quantitative fitting

Let $\alpha_1,\ldots,\alpha_r$ be multiplicatively independent positive rationals greater than $1$, and $A_j$ the log of the numerator in lowest terms. Given $0<\delta<1/4$ and targets $b\in\mathbb T^r$, set
$$
H=\left\lceil 16r\delta^{-r-1}\right\rceil,\qquad
D=1+1.4\cdot30^{r+3} r^{4.5}(1+\log H)\prod_{j=1}^r A_j .
$$
There is a real $t\ge0$ with
$$
\|t\log\alpha_j-b_j\|<\delta\quad(1\le j\le r),\qquad
t\le 8e^D\delta^{-r}.
\tag{2}
$$

Indeed, for $0\ne h\in\mathbb Z^r$ with $\|h\|_\infty\le H$, let $u=\sum h_j\log\alpha_j$. Matveev's estimate in [Bugeaud–Mignotte–Siksek, Theorem 9.4, real-field clause](https://arxiv.org/pdf/math/0403046#page=16) gives $\log|e^u-1|>-(D-1)$. We use degree one; each $A_j$ equals the absolute logarithmic height, dominates $|\log\alpha_j|$ and exceeds $0.16$. The integer coefficients may be zero as in that statement; independence gives $e^u\ne1$. Thus $|u|\ge e^{-D}$, using $|e^u-1|\le e|u|$ when $|u|\le1$.

The periodic tent $\psi(x)=\max(1-\|x\|/\delta,0)$ has nonnegative Fourier coefficients $\delta(\sin(\pi h\delta)/(\pi h\delta))^2$, interpreted by continuity at zero. They sum to one, and their sum over $|h|>H$ is at most $2/(\delta H)$. Average $\prod_j\psi(t\log\alpha_j-b_j)$ over $0\le t\le T=8e^D\delta^{-r}$. The constant term is $\delta^r$, and all frequencies outside the box have total contribution in absolute value at most $2r/(\delta H)\le\delta^r/8$. The nonconstant frequencies inside the box contribute in absolute value at most $e^D/T$, by integrating $e^{2\pi i t u}$ and using total absolute coefficient mass at most one. This gives a positive average and proves (2).

## 3. The rotating scales

Take $L_0=10^4$ and recursively set
$$
L_i=\exp(\sqrt{L_{i-1}}),\quad N_i=\lfloor e^{L_i}\rfloor
\qquad(i\ge1),
$$
with $N_0=\lfloor e^{L_0}\rfloor$ as well. Let $c(i)=1+((i-1)\bmod4)$ for $i\ge1$. Choose a prime
$$
N_{i-1}<P_i<2N_{i-1}\le N_i
$$
by Bertrand's postulate, and a vector $y_i\in H_{c(i)}$ so that for each $j$ the sequence of targets at stages $c(i)=j$ is dense in $H_j$ on every tail. Cycling through successively finer finite nets suffices.

Choose $v\in\mathbb T^4$ such that $1$ and its four representatives are linearly independent over $\mathbb Q$. Set $f(2)=v$, and $f(p)=0$ for all other primes $p\le N_0$. Values on all other primes will be filled in one coordinate at a time. Complete additivity determines all composite values.

At stage $i$, only coordinate $c=c(i)$ is changed, by extending its assignment to new primes. Its old primes are exactly the primes through
$$
M=N_{\max(0,i-4)}.
$$
Use (2) with $\delta_i=L_i^{-2}$ on the list
$$
p\quad(p\le M\text{ prime}),\qquad
\frac{P_j}{P_j-1}\quad (\max(1,i-3)\le j<i).
\tag{3}
$$
The targets are $f_c(p)$ for old primes and $(y_j)_c$ for ratios. This list is multiplicatively independent. Indeed every listed $P_j$ exceeds $M$, and the largest-index ratio occurring with nonzero exponent in a putative relation contributes its numerator prime nowhere else among the participating terms. The remaining primes are independent by unique factorization.

With $t_i$ supplied by (2), put
$$
 f_c(p)=t_i\log p\bmod1\qquad(M<p\le N_i).
$$
Each prime-coordinate pair is assigned exactly once. In particular for every $1\le m\le N_i$,
$$
 \|f_c(m)-t_i\log m\|
 \le\delta_i\Omega(m)\le\frac1{L_i\log2}
 \tag{4}
$$
where $\Omega$ counts prime factors **with multiplicity**.

The crucial uniform estimate is
$$
 \log(1+t_i)\le L_{i-1}^{1/2+o(1)}\qquad(i\to\infty).
 \tag{5}
$$
To check it put $L=L_{i-1}$. For $i\ge4$ we have
$$
L_{i-2}=(\log L)^2,\qquad L_{i-3}=4(\log\log L)^2,\qquad
L_{i-4}=4(\log(2\log\log L))^2 .
$$
Thus $M\le\exp(4(\log(2\log\log L))^2)=(\log L)^{o(1)}$. In (3), $r\le M+3$; the old prime heights have product at most $(\log M)^M$, and the up to three additional heights have product at most $(L_{i-2}+\log2)^3$. Consequently
$$
 30^{r+3}r^{4.5}\prod A_j\le L^{o(1)},\qquad
 1+\log H=O((r+1)\sqrt L)
$$
since $\log(1/\delta_i)=2\sqrt L$. Substitution into (2) gives (5). No bound independent of the number of fitted primes is assumed.

## 4. Exact cluster set

If $N_{i-1}\le n<N_i$, then both $n$ and $n+1$ are covered by (4). Hence
$$
 \|f_{c(i)}(n+1)-f_{c(i)}(n)\|
 \le\frac2{L_i\log2}+\frac{t_i}{N_{i-1}}=o(1)
$$
uniformly by (5). The union on the right of (1) is closed, proving the inclusion into it.

Conversely consider the increment at $n=P_i-1$. Coordinate $c(i)$ is $o(1)$ from zero by the preceding bound, since $N_{i-1}\le P_i-1<N_i$. For each of the other three coordinates use its stage $s\in\{i+1,i+2,i+3\}$. The ratio $P_i/(P_i-1)$ was fitted at stage $s$, and $P_i\le N_s$. Thus (4) at that stage gives
$$
 \|f_{c(s)}(P_i)-f_{c(s)}(P_i-1)-(y_i)_{c(s)}\|
 \le 2/(L_s\log2)+\delta_s.
$$
It follows that $f(P_i)-f(P_i-1)-y_i\to0$. The tail-density of the targets gives the other inclusion in (1).

Finally every continuous homomorphism under consideration is $\Phi(x)=\tau\log x\bmod1$ for some $\tau\in\mathbb R^4$, by the description of continuous characters of $\mathbb R$. For $g=f-\Phi$, the values $g(2),g(3),g(5)$ have no common nonzero annihilating integer character: if $h\in\mathbb Z^4$ annihilates all three, then $(h\cdot\tau)\log3$ and $(h\cdot\tau)\log5$ are integers. Irrationality of $\log3/\log5$ forces $h\cdot\tau=0$, so $h\cdot v=0\bmod1$ forces $h=0$. Hence the values $g(2^a3^b5^c)$, $1\le a,b,c\le B$, become Haar distributed as $B\to\infty$: each nonconstant character average factors into three geometric means, at least one tending to zero. This proves tail-density and completes the proof.
