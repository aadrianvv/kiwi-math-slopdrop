# Divisor words and gaps between ultrafriable integers

**Research draft, 12 December 2026.** This strengthens [Wave 60.8](../../partials/wave-60-8-mo372973-divisor-word-growth/PROOF.md) on [Törmä's question, MathOverflow 372973](https://mathoverflow.net/q/372973). The exact growth rates remain open. We give a larger leading constant in both lower bounds and identify the growth problem, including the almost-sure version, with a single question on short intervals.

For a binary word $w$ of length $m$, let $N(w)$ be the least positive integer $n$ such that at some $k\ge 1$,
$$
w_i=\mathbf 1_{k+i\mid n}\qquad(0\le i<m).
$$
Write $M(m)$ and $A(m)$ for the maximum and arithmetic mean of $N(w)$ over all such words. Let $W_m$ be the length-$m$ prefix of a sequence of independent bits, each equal to one with fixed probability $p\in(0,1)$.

## Theorem

Each of the quantities
$$
B(m)=\log M(m),\quad \log A(m),\quad p^{-1}\log N(W_m)
$$
satisfies
$$
\liminf_{m\to\infty}\frac{B(m)}{m\log m}
\ \ge\ \frac{1549}{1273}=1.2168\ldots,
$$
almost surely for the random sequence. The previous constants in this normalization were $1$ for the maximum and mean, and $1$ in probability for the fair-bit version.

For the more precise result let $L_m=\operatorname{lcm}(1,\ldots,m)$. A positive integer is [$m$-ultrafriable](https://arxiv.org/abs/2001.04435) if each prime power dividing it is at most $m$, equivalently if it divides $L_m$. Define
$$
G(m)=\min\{k\ge1:\ [k,k+m)\text{ contains no divisor of }L_m\}.
$$
For each of the three choices of $B$ and for either
$$
F(m)=\log m\qquad\text{or}\qquad F(m)=\frac{(\log m)^2}{\log\log m},
$$
we have the exact identities
$$
\underset{m\to\infty}{\operatorname{liminf}}\frac{B(m)}{mF(m)}
=\underset{m\to\infty}{\operatorname{liminf}}\frac{\log(G(m)/m)}{F(m)},
\qquad
\underset{m\to\infty}{\operatorname{limsup}}\frac{B(m)}{mF(m)}
=\underset{m\to\infty}{\operatorname{limsup}}\frac{\log(G(m)/m)}{F(m)}.
\tag{1}
$$
In particular, $\log M(m)/(m\log m)\to\infty$ holds **if and only if** for every $\epsilon>0$ and all sufficiently large integers $x$, the interval $[x,x+x^\epsilon)$ contains an integer all of whose **prime factors** are at most $x^\epsilon$. This existence statement is a weak form of [Laishram and Murty, Conjecture 1.1](https://arxiv.org/abs/1306.0765), which asks for positive density. The same equivalence holds for the mean and almost surely for the random words. The second scale in (1) is the scale of [Bowles's upper bound](https://sulayman-bowles.dev/research/math-2026-10-19/harder/Divisor_Word_Growth.pdf).

## The first gap and the cost of a shift

We need only $m<G(m)\le \exp(O(\log^2 m))$. The lower bound follows because $1,\ldots,m$ all divide $L_m$. For the upper bound put $s=1-1/\log m$. For large $m$ the count of divisors of $L_m$ up to $X$ is at most
$$
X^s\prod_{q\le m,\ q\ \mathrm{prime}}(1-q^{-s})^{-1}
\le X^s\exp(O(\log m)).
$$
Indeed $s\ge1/2$ and $q^{-s}\le e/q$. Taking $X=\exp(C\log^2 m)$ with $C$ sufficiently large makes this count less than $\lfloor X/m\rfloor$, so one of the disjoint blocks of length $m$ is empty.

Let $I$ be the one positions and $D_I(k)=\operatorname{lcm}_{i\in I}(k+i)$, with empty lcm one. At any valid shift the least witness there equals $D_I(k)$. Put
$$
a_i(k)=\log\frac{k+i}{\gcd(k+i,L_m)}.
$$
Prime powers exceeding $m$ occur at most once in the window. Thus the residual factors in these logarithms are pairwise coprime, their product over $I$ divides $D_I(k)$, and
$$
\sum_{i\in I}a_i(k)\le \log D_I(k)\le \sum_{i\in I}a_i(k)+\log L_m.
\tag{2}
$$
At $k=G(m)$ every position has a prime power exceeding $m$. That power divides no other position, so **every word** is valid there.

Uniformly for $k\ge m$ we have
$$
\sum_{0\le i<m}a_i(k)=m\log(k/m)+O(m).
\tag{3}
$$
Indeed, the sum of the subtracted log gcds is between $\log(m!)$ and $\log(m!)+\log L_m$, since each prime power $q^j\le m$ occurs either $\lfloor m/q^j\rfloor$ or $\lceil m/q^j\rceil$ times. Now use $\log L_m=O(m)$ by Chebyshev and $k\le k+i<2k$.

We also use $D_I(k)\ge k^{|I|}/m!$. At each prime-power level the number of excess incidences after retaining one maximum is at most $\lfloor m/q^j\rfloor$. This is the familiar interval lcm argument used in Wave 60.8 and Bowles's Lemma 3.

## A deterministic obstruction and a random one

Take $r=\lfloor m/(\log m)^4\rfloor$. We prove simultaneously
$$
m\log(G(r)/m)-O(m)\ \le\ B(m)\ \le\ m\log(G(m)/m)+O(m).
\tag{4}
$$
For the maximum, the upper bound follows from (2) and (3) at $G(m)$. For the lower bound use the single word $0^r1^{m-r}$. At any valid shift the consecutive ones force the witness to be a multiple of $L_r$, since $m-r\ge r$. The initial zeros therefore require $k\ge G(r)$. Hence
$$
\log N(0^r1^{m-r})\ge(m-r)\log G(r)-\log(m!),
$$
which suffices since $r\log G(r)=O(m)$. The arithmetic mean follows from $2^{-m}M(m)\le A(m)\le M(m)$.

For the random words, almost surely the following properties hold for every sufficiently large $m$.

1. For each integer $q\le r$, every residue class modulo $q$ contains a one among the positions. The failure probability is at most $r^2(1-p)^{\lfloor m/r\rfloor}$.
2. Every shift $1\le k<G(r)-m$ has a zero at some position whose value divides $L_r$. For each such shift the $\lfloor m/r\rfloor$ consecutive disjoint blocks of length $r$ each contain a divisor of $L_r$ by the definition of $G(r)$. The failure probability is at most $G(r)p^{\lfloor m/r\rfloor}$.
3. For all $1\le k\le H=\lceil\exp((\log m)^3)\rceil$,
$$
\left|\sum_{i\in I} a_i(k)-p\sum_{i<m}a_i(k)\right|\le m,
$$
and $|I|\ge pm/2$. By Hoeffding the failure probability is at most $2H\exp(-2m/\log^2(H+m))+\exp(-p^2m/2)$.

All these bounds are summable, so Borel–Cantelli applies. The first property forces every witness at any shift to be divisible by $L_r$. The second therefore forces $k\ge G(r)-m$. Below we prove $G(r)\gg r^{2}$, so for large $m$ this implies $k\ge G(r)/2\ge m$. The third property and (2)–(3) give the lower bound of (4) up to $H$ and its upper bound at $G(m)$. For $k>H$, use $\log D_I(k)\ge (pm/2)\log H-\log(m!)$, which exceeds the required lower bound.

To deduce (1), $r$ visits every sufficiently large integer because the function inside the floor eventually has derivative strictly between zero and one and tends to infinity. Also $F(r)/F(m)\to1$ and $\log(m/r)=o(F(m))$. Thus the lower and upper sides of (4), divided by $mF(m)$, have identical lower limits and identical upper limits, allowing infinity. This argument requires no continuity assumption on $G$.

Finally $\log G(m)/\log m\to\infty$ implies the interval property even for prime powers by taking $m=\lfloor x^\epsilon\rfloor$. Conversely, if $G(m)\le m^C$ infinitely often, take $x=G(m)$ and $0<\epsilon<1/C$. A divisor of $L_{\lfloor x^\epsilon\rfloor}$ in that interval would contradict the gap.

To pass from ordinary smoothness to the prime-power property, fix $0<\epsilon<1$ and apply the ordinary existence statement with $\delta=\epsilon/3$. Split $[x,x+x^\epsilon)$ into disjoint integer blocks of length $\lceil(2x)^\delta\rceil$, dropping any remainder. Every block contains a number with all prime factors at most $(2x)^\delta$, by applying the statement at its left endpoint. This gives $\gg x^{2\delta}$ distinct candidates. For each prime $q\le(2x)^\delta$, the least power of $q$ exceeding $x^\epsilon$ has at most one multiple in the entire interval. Discarding all those multiples loses only $O(x^\delta)$ candidates. A surviving integer has the required prime-power bound. Larger $\epsilon$ follow by inclusion.

## Unconditional exponent

We give details because the smoothness condition here is on **prime powers**. For any fixed
$$
\frac{1273}{2822}<\gamma<\frac12,
$$
every sufficiently large integer $x$ has $\gg_\gamma x^\gamma$ integers in $(x,x+x^\gamma]$ with every prime factor at most $x^\gamma$. Indeed [Harman, Acta Arith. 91 (1999), Theorem 2, p. 280](https://matwbn.icm.edu.pl/ksiazki/aa/aa91/aa9137.pdf) gives this whenever $3/7<\gamma<1/2$ and an exponent pair $(\kappa,\lambda)$ with $\lambda>\kappa$ satisfies
$$
\frac{1+4\lambda-2\kappa-(3+4\lambda-2\kappa)\gamma}{4\lambda-4\kappa}<\gamma.
$$
In Harman's notation this ensures $\theta(\gamma)<\gamma$, so $u=x^\gamma$ exceeds his required $x^{e^{-1/2}\theta+\epsilon}$ for small fixed $\epsilon$. The inequality rearranges to
$$
\gamma>\frac{1+4\lambda-2\kappa}{3+8\lambda-6\kappa}.
$$
Use $(89/1282,997/1282)$ from [Tao, Trudgian and Yang, Theorem 20](https://arxiv.org/abs/2501.16779), allowing arbitrarily small losses by strictness. This gives $1273/2822$. Even the classical pair $(1/14,11/14)$ from two A-processes on $(1/2,1/2)$ gives $14/31$, hence the slightly weaker final constant $17/14$.

Put $y=x^\gamma$. For each prime $q\le y$ the least power of $q$ exceeding $y$ has at most one multiple in the interval. Discarding all these multiples costs at most $\pi(y)=o(y)$, leaving a divisor of $L_{\lfloor y\rfloor}$. At $x=G(m)$ this is impossible if $x^\gamma\le m-1$, since the resulting integer would lie in $[G(m),G(m)+m)$. Thus $G(m)>(m-1)^{1/\gamma}$ for all sufficiently large $m$. This supplies the estimate used above and yields $2822/1273-1=1549/1273$ in (1) by taking $\gamma$ down to its endpoint.

The smooth-number input is classical in method. [Laishram and Murty, Lemma 2.3 and §3](https://arxiv.org/abs/1306.0765) use the same type of short-interval result to obstruct distinct prime representatives in Grimm's problem. The contribution here is the transfer to divisor words, including both directions in (1) and the almost-sure version. No claim is made that the optimal short-interval exponent is known.
