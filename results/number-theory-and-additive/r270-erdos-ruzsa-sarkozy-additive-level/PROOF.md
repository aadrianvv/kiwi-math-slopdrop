# The largest nonzero level of an additive function

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

**Problem.** [P. Erdős, I. Ruzsa, Jr., and A. Sárközi, *On the number of solutions of $f(n)=a$ for additive functions*, Acta Arith. 24 (1973), 1–9](https://doi.org/10.4064/aa-24-1-1-9), [p. 5, (7)](https://users.renyi.hu/~p_erdos/1973-16.pdf#page=5), ask whether the extremum over nonzero levels of real additive functions agrees asymptotically with the extremum for exactly $k$ prime hits. They suggest $k=1$. Theorem 5 and Theorem 6 of that paper bracket the former between a constant strictly exceeding $\log 2$ and a constant strictly below one. [Halász (1975)](https://doi.org/10.4064/aa-27-1-143-152) proves a different concentration bound in terms of the reciprocal mass of primes where the function is nonzero, not the sharp uniform constant in (7).

Here additive means $F(uv)=F(u)+F(v)$ **required only for coprime** $u,v$. For a set $P$ of primes put $\omega_P(n)=\#\{p\in P:p\mid n\}$, counting distinct primes. Write
$$
B_N=\max_{F,\ c\ne0}\#\{n\le N:F(n)=c\},\qquad
C_N=\max_{P,\ k\ge1}\#\{n\le N:\omega_P(n)=k\},
$$
where $F$ is real additive, $P\subseteq\{p:p\le N\}$, $k$ is a positive integer, and all choices may depend on $N$. The positive-$k$ convention is necessary for the comparison with nonzero levels in the paper’s (7); allowing $k=0$ would make the prime extremum trivial.

Set
$$
\theta=\frac1{1+\sqrt e},\qquad
d=2\log(1+\sqrt e)-1-4\int_1^{\sqrt e}\frac{\log t}{t+1}\,dt
=0.656999\ldots,\qquad
\alpha=\frac{1+d}2 .
$$

**Theorem.** Both $B_N/N$ and $C_N/N$ tend to $\alpha$. Moreover, for any sequence of choices $F=F_N,c=c_N\ne0$, one has
$$
\#\{n\le N:F(n)=c\}=(\alpha+o(1))N
\quad\Longleftrightarrow\quad
\sum_{\substack{p^a\le N,\ a\ge1\\
 F(p^a)\ne a c\,\mathbf 1_{p>N^\theta}}}\frac1{p^a}=o(1).
\tag{1}
$$
In particular all asymptotically extremizing pairs $(P,k)$ have $k=1$ eventually, and $P$ differs from $(N^\theta,N]$ restricted to the primes by reciprocal mass $o(1)$. This is an asymptotic statement, not an exact formula at each $N$.

The lower construction is the familiar large-prime block of Hall and Montgomery in the real-sign extremal problem, used by [T. Tao in the discussion of Erdős #786](https://www.erdosproblems.com/forum/thread/786) for equal product lengths. We use the sign descent and bounded-mass avoidance ideas of the [companion on the sharp finite density for distinct products](../r199-erdos-786-finite-product-density/PROOF.md). The distinction here is genuine: the level set of an additive but not completely additive function need not satisfy the distinct-product hypothesis. For instance $F(n)=\mathbf 1_{2\mid n}$ has $2,4,8$ in its level one, with $2\cdot4=8$. We give the argument in full, including the treatment of arbitrary prime-power values.

For the small-prime comparison we use [Granville–Soundararajan](https://arxiv.org/pdf/math/9909190#page=22) on the **completely** multiplicative function only; compare [Chan, p. 6](https://arxiv.org/pdf/2303.01168#page=6) on the general multiplicative case. The prime-power correction is kept explicitly below.

## 1. Large means and prime values

Write $M_f(X)=X^{-1}\sum_{n\le X}f(n)$. For any multiplicative $f$ of modulus one let $f^{\ast}$ be the completely multiplicative function agreeing with $f$ at primes. The Dirichlet convolution $f=f^{\ast}\ast b$ (that is, $f(n)=\sum_{m\mid n}b(m)f^{\ast}(n/m)$) has multiplicative coefficients
$$
b(p^a)=f(p^a)-f(p)f(p^{a-1}),\qquad b(p)=0,\qquad |b(p^a)|\le2 .
$$
Thus $\sum_m|b(m)|/m^{3/4}\ll1$ uniformly by the Euler product. If $|M_f(N)|\ge c_0>0$, then
$$
M_f(N)=\sum_{m\le N}\frac{b(m)}m M_{f^{\ast}}(N/m)
$$
implies $|M_{f^{\ast}}(N/m)|\gg_{c_0}1$ for some $m\ll_{c_0}1$ by truncation, since the tail above $D$ is $O(D^{-1/4})$.

Consequently, for some real $t$,
$$
|t|\ll_{c_0}1,\qquad
\mathbb D(f,n^{it})^2 :=
\sum_{p\le N}\frac{1-\Re(f(p)p^{-it})}{p}\ll_{c_0}1 .
\tag{2}
$$
Indeed, for $X=N/m$ and $s=1+1/\log X$, [Granville–Harper–Soundararajan, Corollary 1.2](https://arxiv.org/pdf/1706.03749#page=2) with parameter $1$ yields $|\sum_{n\ge1}f^{\ast}(n)n^{-s-it}|\gg_{c_0}|s+it|\log X$. The left side is at most $\zeta(s)\ll\log X$. Comparing log absolute values in the Euler products gives (2) up to $X$, since $p^{-s}\ge e^{-1}/p$ there, and extending to $N$ costs $O_{c_0}(1)$.

For unit phases $\mathbb D(f,g)$ is the weighted Euclidean distance of the prime values with weights $1/(2p)$. In particular it satisfies the triangle inequality. If $u$ is bounded and $\mathbb D(n^{iu},1)\ll1$, then $|u|\ll1/\log N$: with $s=1+1/\log N$, Euler products imply $|\zeta(s+iu)|\gg\log N$, using $\sum_{p>N}p^{-s}\ll1$ by partial summation and Chebyshev. Now use the simple pole at one. Conversely $|u|\ll1/\log N$ gives $\mathbb D(n^{iu},1)\ll1$ by $\sum_{p\le N}(\log p)^2/p\ll\log^2N$.

Suppose $|M_{f^j}(N)|\ge c_0$ for every positive integer $j$. For the corresponding $t_j$ from (2) we have $|t_{2j}-2t_j|\ll_{c_0}1/\log N$ by the preceding observation and the triangle inequality. Iterating and using their common bound gives $t_j\ll_{c_0}1/\log N$. Hence $\mathbb D(f^j,1)\ll_{c_0}1$ for every $j$; averaging over $1\le j\le J$ and sending $J\to\infty$ at fixed $N$ yields
$$
\sum_{p\le N:f(p)\ne1}\frac1p\ll_{c_0}1.
\tag{3}
$$
This applies to a real multiplicative sign $h$ with $|M_h(N)|\ge c_0$, since its even powers are one. It also shows that whenever $F(n)=c$ on at least $(\alpha-o(1))N$ integers $n\le N$,
$$
\sum_{p\le N:F(p)\ne0}\frac1p\le C
\tag{4}
$$
for some absolute $C\ge1$ and large $N$. Indeed choose $\xi\in\mathbb R$ avoiding $\xi F(p)\in\mathbb Z$ for all such nonzero prime values; the forbidden set is countable. Then $f(n)=e^{2\pi i\xi F(n)}$ is multiplicative, and the triangle inequality gives $|M_{f^j}(N)|\ge d-o(1)$ for every $j$.

## 2. Two real-sign estimates with unrestricted prime powers

For a multiplicative sign $h$, set
$$
q_{p,a}=\frac{1-1/p}{p^a},\qquad
w_p=\sum_{a\ge1:h(p^a)=-1}q_{p,a},\qquad
W=\sum_{p\le N}w_p .
$$
We will use:
1. Uniformly $M_h(N)\ge -d-o(1)$. If $M_h(N)=-d+o(1)$ then $h$ agrees on all but $o(N)$ integers up to $N$ with the completely multiplicative sign $h_*$ negative just at primes $>N^\theta$.
2. For every fixed $\Delta>0$, $M_h(N)\ge d+\Delta$ implies $W<1/3$ for all sufficiently large $N$.

For both assertions it suffices to work with $|M_h(N)|\ge d/2$. In particular (3) applies. We use [Granville and Soundararajan, *The spectrum of multiplicative functions*](https://annals.math.princeton.edu/2001/153-2/p04), abbreviated GS, with [preprint numbering](https://arxiv.org/pdf/math/9909190). With $u=h^{\ast}$, GS [Proposition 4.1](https://arxiv.org/pdf/math/9909190#page=22) gives, for fixed $m$,
$$
|M_u(N/m)-M_u(N)|\ll
\frac{\log(2m)}{\log N}\exp\left(\sum_{p\le N}\frac{|1-u(p)|}p\right)=o(1)
$$
uniformly by (3). The convolution and tail bound of §1 then give
$$
M_h(N)=M_u(N)\prod_p
\left(1-\frac{u(p)}p\right)\left(\sum_{a\ge0}\frac{h(p^a)}{p^a}\right)+o(1).
$$
Each local multiplier is $1+O(p^{-2})$ and the convergence is uniform; truncating the product at $y=\exp((\log N)^{2/3})$ changes this by $o(1)$.

Put $v=\log N/\log y$. Applying the [GS deduction of Corollary 1 following Theorem 5.1](https://arxiv.org/pdf/math/9909190#page=29) to $u$ yields
$$
M_u(N)=\prod_{p\le y}\frac{1-1/p}{1-u(p)/p}\cdot\sigma(v)+o(1).
$$
Thus
$$
M_h(N)=\prod_{p\le y}(1-2w_p)\cdot\sigma(v)+o(1).
\tag{5}
$$
Here $\sigma$ is the solution in GS (1.5) with prime averages $\chi(t)=1$ for $0\le t\le1$ and $\chi(t)=\sum_{p\le y^t}u_1(p)\log p/\vartheta(y^t)$ for $t>1$, where $u_1(p)=1$ up to $y$ and equals $u(p)$ thereafter, and $\vartheta(x)=\sum_{p\le x}\log p$. Write
$$
I=\int_0^v(1-\chi(t))\,\frac{dt}t=2\sum_{y<p\le N}w_p+o(1).
$$
Indeed each $p>y$ up to $N$ with $u(p)=-1$ contributes $2\log p\int_p^N dx/(x\log x\,\vartheta(x))=2/p+O(1/(p\log p)+\log p/(N\log N))$ by the prime number theorem. The summed error is $o(1)$, as is the cost of replacing $\mathbf1_{u(p)=-1}/p$ by $w_p$ here, since the per-prime discrepancy is $O(p^{-2})$.

By GS Theorem 5.1, $\sigma(v)\ge0$ if $I<1$, and $|\sigma(v)|\le d$ if $I\ge1$. Since $0\le w_p\le1/p\le1/2$, (5) gives the desired negative bound. Equality up to $o(1)$ forces $\sum_{p\le y}w_p=o(1)$ and $\sigma(v)=-d+o(1)$. Then $\sum_{p\le y:u(p)=-1}1/p=o(1)$ since $q_{p,1}\ge1/(2p)$; consequently $M_u(N)=-d+o(1)$. [GS Corollary 1](https://arxiv.org/pdf/math/9909190#page=3) gives $\sum_{p\le N:u(p)\ne h_*(p)}1/p=o(1)$, so $u$ agrees with $h_*$ except on $o(N)$ integers. Also $h$ agrees with $u$ outside $o(N)$ exceptions: up to $y$ the fraction with a negative $h(p^a)$ at an exact prime-power factor is at most $2\sum_{p\le y}w_p$, and the negative primes of $u$ there cost $o(1)$ as well; above $y$ disagreements require a square factor, costing $o(1)$.

For $M_h(N)\ge d+\Delta$, necessarily $I<1$ by (5). By [GS Proposition 3.6](https://arxiv.org/pdf/math/9909190#page=21),
$$
\sigma(v)\le1-I+I^2/2\le2^{-I};
$$
drop the simplex condition in their second inclusion-exclusion integral, then use convexity of $\log(1-I+I^2/2)$ on $[0,1]$ and its endpoint chord. Bounding the product in (5) by $\exp(-2\sum_{p\le y}w_p)$ gives $d+\Delta\le2^{-2W}+o(1)$. This implies $W<1/3$ since $d>2^{-2/3}$; for example $1+t\ge2\sqrt t$ in its defining integral gives $d\ge 2\log(1+\sqrt e)-9+6e^{1/4}>0.64$.

## 3. Uniform squarefree avoidance

Given a fixed $C'\ge1$ there is a constant $\kappa(C')>0$ such that for every sufficiently large real $X$ and every set $\mathcal S$ of primes $\le X$ with reciprocal mass $\le C'$, at least $\kappa(C')X$ integers up to $X$ are squarefree and avoid all primes of $\mathcal S$.

Use the pairwise coprime forbidden moduli $\mathcal Q=\mathcal S\cup\{p^2:p\notin\mathcal S,\ p^2\le X\}$, of total reciprocal mass at most $D=C'+1$. Write $\rho=e^{-2D}$. Choose an odd $K$ so $\sum_{k>K}D^k/k!<\rho/8$, integers $U>\max(16,4K)$ and $L>8D/\rho$. For one of $b=U^{-i}$, $0\le i<L$, the moduli in $(X^{b/U},X^b]$ have reciprocal mass $<\rho/8$, since the bands are disjoint.

For any $X^{b/2}\le T\le X^b$ there are at least $\rho T/2$ integers up to $T$ avoiding $\mathcal Q$. Indeed the moduli $\mathcal Q_0$ up to $X^{b/U}$ leave a fraction with denominator $T$ at least
$$
\prod_{q\in\mathcal Q_0}(1-1/q)-\sum_{k>K}\frac{D^k}{k!}-O_K(X^{bK/U}/T)
$$
by odd Bonferroni truncation and coprimality. The floor error is $o(1)$ as $K/U<1/4$ and $b$ belongs to a fixed finite set. The product is at least $\rho$ by $\log(1-1/q)\ge-2/q$, while the remaining moduli up to $T$ cost at most $\rho/8$ by the choice of band.

Primes outside $\mathcal S$ with $\log p/\log X\in(b/8,b/4]$ have reciprocal mass at least $1/2$ by Mertens's theorem and the band bound. Partition that exponent range into $\lceil13/b\rceil\le14/b$ equal half-open intervals of length $w\le b^2/100$. Some interval $(t,t+w]$ carries unmarked prime reciprocal mass $\ge b/28$. Take $k=\lceil(1-7b/8)/t\rceil$, so $1\le k\le8/b$. For any ordered tuple of $k$ distinct unmarked primes there, their product $l$ satisfies $X^{b/2}\le X/l\le X^b$ since $1-7b/8\le kt\le1-5b/8$ and $kw\le0.08b$. The sum of $1/l$ over such tuples is at least $(b/28)^k/2$ eventually: allowing repetitions gives at least $(b/28)^k$, and repeats cost $o(1)$ by $\sum_{p>X^{b/8}}1/p^2=o(1)$ and bounded reciprocal mass in the range.

At least $\rho X/(4l)$ integers up to $X/l$ avoid both $\mathcal Q$ and these $k$ primes, since the extra exclusions cost fraction at most $kX^{-b/8}=o(1)$. Their products with $l$ are squarefree and avoid $\mathcal S$. An integer up to $X$ has at most $8/b$ prime factors above $X^{b/8}$ and therefore at most $(8/b)^k$ such representations. The minimum of $\frac\rho8(b^2/224)^k$ over the stated finite ranges of $b,k$ gives the asserted $\kappa(C')$.

## 4. Reduction to signs via exact valuations

It is enough to consider any sequence with $A=\{n\le N:F(n)=c\}$ of size $\ge(\alpha-o(1))N$ and show both the upper bound and the necessity in (1). All estimates to follow are uniform along such sequences.

The subgroup of $\mathbb R$ generated by the finitely many $F(p^a)$, $p^a\le N$, and $c$ is free abelian of finite rank. Choose any basis coordinate in which $c$ has a nonzero integer coordinate $m_0$, and put $r=1+v_2(|m_0|)$. Sending that basis element to $e^{2\pi i/2^r}$ and all others to $1$ gives a character $\psi$ into the $2^r$-th roots of unity with $\psi(c)=-1$. Define the multiplicative function $g$ by $g(p^a)=\psi(F(p^a))$ for $p^a\le N$, and $1$ at larger prime powers. Then $g(n)=-1$ on $A$.

Let $\mathcal U_j$ be the $2^j$-th roots of unity. For $1\le j\le r$ write
$$
\mathcal B_j=\{(p,a):p^a\le N,\ a\ge1,\ g(p^a)\notin\mathcal U_j\},
\qquad \lambda_j=\sum_{(p,a)\in\mathcal B_j}q_{p,a}.
$$
For uniform $n\le N$, let $Z_j$ count the pairs in $\mathcal B_j$ with **exact** valuation $v_p(n)=a$. Uniformly for all these sets,
$$
\Pr(Z_j=1)\ge\lambda_j-\lambda_j^2-o(1),\qquad
\Pr(Z_j\ge2)\le\tfrac12\lambda_j^2+o(1).
\tag{6}
$$
In fact a single event has probability $q_{p,a}+O(1/N)$. Two events at different primes $p,q$ have intersection probability $q_{p,a}q_{q,b}+O(1/N)$ when $p^aq^b\le N$, and zero otherwise. Distinct events at the same prime are disjoint. The number of prime powers up to $X$ satisfies $\pi_*(X)\ll X/\log X$ by Chebyshev and the elementary bound $O(\sqrt X\log X)$ for higher powers. There are only
$$
O\left(\sum_{p^a\le\sqrt N}\pi_*(N/p^a)\right)
=O(N\log\log N/\log N)=o(N)
$$
ordered pairs with product $\le N$. Thus $\mathbb E Z_j=\lambda_j+o(1)$ and $\mathbb E[Z_j(Z_j-1)]\le\lambda_j^2+o(1)$, proving (6). A singleton $Z_j=1$ makes $g(n)=-1$ impossible, since precisely one factor lies outside the subgroup $\mathcal U_j$.

By (4) and §3, a fraction $\ge\kappa(C)$ of integers up to $N$ are squarefree and avoid all primes with $F(p)\ne0$. All their prime labels are $1$, so $g(n)=1$ and $Z_j=0$ at every level.

We show $\lambda_j<1/3$ descending from $\lambda_r=0$. Given $j\ge2$ with this bound, set $h(p^a)=g(p^a)^{2^{j-1}}$ outside $\mathcal B_j$, and choose independent fair signs on the exceptional prime powers. This gives a multiplicative real sign. When $Z_j=0$, $g(n)=-1$ implies $h(n)=1$, and the squarefree avoidance set gives an additional disjoint contribution to $h(n)=1$. On $Z_j=1$ the sign $h(n)$ is fair since every other exact prime-power factor has been powered to a real sign. On $Z_j\ge2$ allow a total loss. By (6), some choice gives
$$
\Pr(h(n)=1)\ge\Pr(g(n)=-1)+\kappa(C)+\tfrac12\lambda_j-\lambda_j^2-o(1)
\ge\alpha+\kappa(C)-o(1).
$$
Hence $M_h(N)\ge d+\kappa(C)$ eventually. Every entry of $\mathcal B_{j-1}\setminus\mathcal B_j$ is forced to have sign $-1$: its order is exactly $2^j$. In particular at $j=2$ the labels $\pm i$ are squared to $-1$, $\pm1$ to $1$, with higher orders randomized together. By §2, $\lambda_{j-1}-\lambda_j<1/3$, so $\lambda_{j-1}<2/3$. If $\lambda_{j-1}\ge1/3$, the singleton obstruction and (6) would give
$$
\Pr(g(n)\ne-1)\ge 2/9-o(1)>1-\alpha,
$$
a contradiction. This proves the induction. There is no accumulation of errors even when $r$ varies: each test uses the same $g$, and the constants in the tests are uniform.

At $j=1$ leave all real labels unchanged and assign independent fair signs to the other prime powers. The same three cases with target $-1$ and without the avoidance contribution give some real multiplicative $h$ with
$$
\alpha+o(1)\ge\Pr(h(n)=-1)\ge
\Pr(g(n)=-1)+\tfrac12\lambda_1-\lambda_1^2-o(1)
\ge |A|/N+\lambda_1/6-o(1)
$$
by §2 and $\lambda_1<1/3$. This includes $r=1$, when the earlier induction is empty. It gives the upper bound and $\lambda_1=o(1)$. Thus $h$ agrees with $g$ except on $o(N)$ integers by the first moment estimate for $Z_1$. Its mean is $-d+o(1)$, so §2 shows that $A$ differs by $o(N)$ integers from
$$
E_N=\{n\le N:\ \textstyle\sum_{p>N^\theta}v_p(n)=1\}.
$$
Indeed $h_*$ has exactly this negative set since $3\theta>1$, and $|E_N|=(\alpha+o(1))N$ by GS (1.2) and Corollary 1. In particular $A\subseteq\{g=-1\}$, the latter fiber has size $(\alpha+o(1))N$ and differs by $o(N)$ integers from $E_N$, proving the assertion on $A$. This also supplies the lower bounds for $B_N$ and $C_N$: take the completely additive count for the former and the count $\omega_P$ with $P$ all primes in $(N^\theta,N]$ for the latter. The two counts disagree only on a set of size $o(N)$ since $\sum_{p>N^\theta}p^{-2}=o(1)$.

## 5. Recovering the actual values, not just their characters

The character may hide many different real labels. We now recover the necessity of (1) from $|A\triangle E_N|=o(N)$ and (4).

Fix $0<\delta<\theta/4$. For each prime
$$
N^{1-\theta+\delta}<p\le N^{1-\theta+2\delta}
$$
all multiples $pm\le N$ belong to $E_N$, since $T=N/p<N^\theta<p$. These families are disjoint across $p$, and the primes in question have reciprocal mass tending to a positive constant by Mertens's theorem. Consequently some $p$ in this range has
$$
\#\{m\le T:F(m)=c-F(p)\}=(1-o(1))T.
$$
This follows by summing the misses in $E_N\setminus A$ and using $\sum_p T\gg_\delta N$. Here $T\ge N^{\theta-2\delta}\to\infty$. The upper bound for $B_{\lfloor T\rfloor}$, already proved uniformly in the function and nonzero target, forces $F(p)=c$. Thus $F(m)=0$ apart from $o(T)$ exceptions up to this $T$.

For each prime power $q^a\le N^{\theta-3\delta}$ with $F(q^a)\ne0$, consider integers $q^a l\le T$ where $l$ is squarefree and avoids $q$ and all primes $p$ with $F(p)\ne0$. There are $\ge\kappa(C+1)T/q^a$ such integers by (4) and §3, uniformly because $T/q^a\ge N^\delta$. Each is an exception, since $F(q^a l)=F(q^a)\ne0$. Different $q^a$ give disjoint sets: $q^a$ is the only exact prime-power factor with nonzero value. Therefore
$$
\sum_{\substack{q^a\le N^{\theta-3\delta}\\F(q^a)\ne0}}q^{-a}=o(1).
$$
The sum of reciprocals over all higher prime powers converges. Thus Mertens's theorem and then $\delta\downarrow0$ extend the last bound to $q^a\le N^\theta$.

For $N^\theta<p\le N^{1-\delta}$ with $F(p)\ne c$, take $l\le N/p$ squarefree avoiding all primes $>N^\theta$ and those $q$ with $F(q)\ne0$. The total forbidden prime reciprocal mass up to $N$ is $\le C+2$ eventually. By §3 there are $\ge\kappa(C+2)N/p$ such $l$. Each $pl$ belongs to $E_N\setminus A$, with $p$ uniquely identifiable as the only prime factor above $N^\theta$. Hence the indicated primes with $F(p)\ne c$ have reciprocal mass $o(1)$. Again Mertens's theorem and $\delta\downarrow0$ handle the remaining range up to $N$. The higher prime powers above $N^\theta$ have reciprocal mass $o(1)$ as before. This proves necessity in (1).

Conversely, (1)'s reciprocal condition and a union bound over the exceptional prime powers give $F(n)=c\sum_{p>N^\theta}v_p(n)$ for all but $o(N)$ integers. This proves sufficiency. For $F=\omega_P$ and $c=k$, if $k\ge2$ then $F(p)\in\{0,1\}$ cannot equal $k$ at *any* prime $p>N^\theta$, a reciprocal loss tending to $\log(1/\theta)>0$. Thus $k=1$ eventually in any asymptotically extremizing sequence, and (1) gives the claimed description of $P$.
