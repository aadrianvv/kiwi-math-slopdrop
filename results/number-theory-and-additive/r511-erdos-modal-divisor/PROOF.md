# Modal mass of the kth divisor: the next logarithmic term and the scale of the mode

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r511.md). This is not peer review or formal verification.

*Research manuscript, 14 December 2026. Complete argument for the stated refinements; not independently refereed. See [source and scope notes](PRIOR-ART.md).*

Write $d_1(n)<\cdots<d_{\tau(n)}(n)$ for the positive divisors, including $1$. Put
$$
 \Lambda_j(d)=\mathbf d\{n:d_j(n)=d\},\quad
 M_k=\max_d\Lambda_k(d),\qquad
 \tau(n,d)=\#\{e:e\mid n,\ e\le d\},
$$
where $\mathbf d$ is natural density and a nonexistent divisor does not count. These densities exist: $d_j(n)=d$ iff $d\mid n$ and $\tau(n,d)=j$, a periodic condition. Since $\Lambda_j(d)\le 1/d$, a positive supremum is attained.

All logarithms are natural. As $k\to\infty$, use
$$
 b=\log 2,\quad L=\frac{\log k}{b},\quad U=\log L,\quad
 V=\log U,\quad W=\log V,
$$
$$
 E=U+\frac{V+W}{2}-1-\frac32 b,\qquad
 \alpha_d=V\left(\frac{\log d}{LU}-\frac12\right),\qquad
 I(\alpha)=\alpha-\frac12-\frac12\log(2\alpha)\quad(\alpha>0).
$$

**Theorem 1 (exact rank).** One has
$$
 \boxed{\displaystyle -\log M_k
 =L\left(U+\frac{V+W}{2}+O(1)\right).} \tag{1}
$$
More precisely $E-o(1)\le -L^{-1}\log M_k\le E+b+o(1)$. Every maximizing $d$ satisfies
$$
 0<c_0\le \alpha_d\le C_0<\infty,\qquad
 \log\tau(d)=b\,\frac{\log d}{U+V}+O(L/U). \tag{2}
$$
The constants here are absolute. In particular the displacement above $\frac12 LU$ in $\log d$ has order $LU/V$, with a definite sign.

**Theorem 2 (rank windows).** For integers $1\le H\le k/2$ such that $\log(k/H)=o(L)$, put
$$
 R_{k,H}(d)=\sum_{k-H<j\le k}\Lambda_j(d).
$$
Then
$$
 \boxed{\displaystyle -\log\max_d R_{k,H}(d)=L(E+o(1)),} \qquad
 \alpha_d\to\frac12 \quad\text{at every maximum}. \tag{3}
$$
More precisely, whenever $\alpha_d\to\alpha>0$,
$$
 -\log R_{k,H}(d)\ \ge\ L(E+I(\alpha)+o(1)), \tag{4}
$$
and for every fixed $\alpha>0$ there are $d=d(k)$ approaching that parameter and attaining equality to $o(L)$. If $\alpha_d$ tends to a nonpositive number or to either infinity, $-L^{-1}\log R_{k,H}(d)-E\to+\infty$, with the convention $-\log 0=+\infty$.

**Uniform-in-rank version.** For every $1\le H\le k/2$, including $H=1$, one divisor value $d$ can be used simultaneously throughout a dyadic block. In fact
$$
 -\log\max_d \min_{k\le q\le2k} R_{q,H}(d)
 =LE+\log(k/H)+o(L),\qquad
 \alpha_d\to\frac12\quad\text{at every maximum}. \tag{3a}
$$
Here $R_{q,H}$ uses the ranks $q-H<j\le q$. In particular for single ranks the cost of requiring a common $d$, in this max-min sense, is determined to $o(L)$ even though the pointwise linear term is not.

**Theorem 3 (a distinction between the two problems).** For each fixed $\eta>0$, outside a set of $k$ of natural density zero,
$$
 -\log M_k\ \ge\ L\left(E+\frac12\log(4/\pi)-\eta\right). \tag{5}
$$
Thus the $o(L)$ precision of (3) cannot simply be carried over to the single-rank maximum with the same main term.

### Background and scope

[Erdős, Astérisque 61 (1979), p. 75](https://www.numdam.org/item/AST_1979__61__73_0.pdf#page=4) described the modal problem and asserted a location estimate; the assertion was not correct. See also [Erdős and Tenenbaum, PLMS 59 (1989), 417–438](https://www.renyi.hu/~p_erdos/1989-36.pdf) and [Tenenbaum's survey, pp. 12–13](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=12). The decisive earlier result is [de la Bretèche and Tenenbaum, PLMS 84 (2002), 289–323, Theorems 1.1 and 1.2](https://tenenb.perso.math.cnrs.fr/PPP/d_k%28n%29.pdf#page=4) (authors' corrected text; [DOI](https://doi.org/10.1112/plms/84.2.289)). In our notation their bounds imply
$$
 U+V/2-W/2-O(1)\le -L^{-1}\log M_k\le U+V/2+W+O(1),
$$
and they proved $\log d=(1/2+o(1))LU$ with explicit one-sided errors, as well as a large-divisor-count conclusion for any mode. Their (3·44) concerns the wider window $k/2<j\le 2k$. Our argument for (3) applies there too by taking the lower bound from $k/2<j\le k$ and the upper bound from the tail $j>k/2$.

We do **not** claim the original leading location, an exact linear term in (1), or a limiting value of $\alpha_d$ for single-rank modes. The construction by a primorial, a harmonic family of auxiliary products and recursive correction of the rank is due to de la Bretèche and Tenenbaum, §3.4. For (1)'s lower bound on mass, retaining the precise number of auxiliary primes in that idea matters. We give a different short-interval argument by deleting or exchanging factors, and use a tilted auxiliary-prime distribution for (3)–(4). For upper bounds we keep the divisor cutoff inside a tilted multiplicative moment and separate the costs at forced and unforced prime powers.

## 1. The tilted upper bound

Set
$$
 T_k(d)=\mathbf d\{n:d\mid n,\ \tau(n,d)\ge k\}.
$$
We prove for every **fixed** $c>0$, uniformly in $d\le\exp(2LU)$,
$$
 \log T_k(d)\le -L\left(E+\frac12\log c-(c-1)\alpha_d+o_c(1)\right). \tag{6}
$$
Larger $d$ are harmless by $T_k(d)\le 1/d$.

Use parameters $A,B\in\mathbb R$ fixed for now. Define
$$
 a=\frac{cV-W+B}{U},\qquad
 \lambda b=U+\frac{cV+W}{2}+A,\qquad t=a/\lambda,\qquad
 \delta=\frac{(c-1)V}{U}.
$$
In particular $a,t>0$ eventually. Write $G_j(p)=1+p^{-t}+\cdots+p^{-jt}$, $F(m)=\sum_{e\mid m} e^{-t}=\prod_{p^j\parallel m}G_j(p)$. Conditional on $d\mid n$, the exponents of $m=n/d$ at primes $p\le d$ have independent geometric laws $\Pr(v_p(m)=j)=(1-1/p)p^{-j}$ in natural density, by CRT and truncation. Let $m_0$ be the part supported on those primes. Since $\tau(n,d)\le d^t F(dm_0)$ and $F(dm_0)\le F(d)F(m_0)$, the moment of order $\lambda$ gives
$$
 T_k(d)\le k^{-\lambda} d^\delta D(d)\,\mathcal P(d),
 \qquad D(d)=d^{-(1-a+\delta)} F(d)^\lambda,\qquad
 \mathcal P(d)=\prod_{p\le d}\left(\sum_{j\ge0}\frac{G_j(p)^\lambda}{p^j}\right). \tag{7}
$$
We dropped factors $1-1/p\le1$. Only a finite number of primes occur at each $d$.

The estimates needed are
$$
 \log\mathcal P(d)\le (2e^{A-B/2}/c+o(1))L,\qquad
 \log D(d)\le(e^{A+B/2}+o(1))L. \tag{8}
$$
Here and below the fixed parameters may enter the errors. We include details because the two costs are of the same order.

**Free exponents.** For $p\le L^{9/10}$, the log of a local factor is $O(UV)$ by $G_j\le j+1$ and $\sum_{j\ge0}(j+1)^\lambda 2^{-j}=\exp(O(\lambda\log(2\lambda)))$. The latter follows by maximizing $(j+1)^\lambda 2^{-j/2}$ and summing the remaining geometric series. These primes together cost $o(L)$. For larger primes the $j\ge2$ tail contributes at most
$$
 O\left(3^\lambda\sum_{n>L^{9/10}} n^{-2}\right)=o(L),
$$
since successive summands have ratio at most $(4/3)^\lambda/p=o(1)$ and $\log 3/b-9/10<1$.

Put $Q(x)=(1+x^{-t})^\lambda$ for $x\ge1$. For each fixed $D_0>1$, Taylor's formula gives uniformly up to $L^{D_0}$
$$
 \log Q(x)=\lambda b-\frac{a}{2}\log x+O_{D_0}(V^2/U). \tag{9}
$$
In particular $Q(L)\sim LV e^{A-B/2}$. For $L^{9/10}<p\le L$ the remaining cost per prime $\log(1+Q(p)/p)$ is $O(1+\log V+\log(L/p))$ by (9). The sum is $o(L)$ by the prime number theorem. For $L<p\le L^{D_0}$ bound the logarithm by $Q(p)/p$. By Mertens' prime sum and partial summation,
$$
 \sum_{L<p\le L^{D_0}}\frac{(p/L)^{-a/2}}{p}
 = \int_0^{(D_0-1)U}\frac{\exp(-az/2)}{U+z}\,dz+O(1/U)
 \sim\frac{2}{cV}.
$$
Indeed $aU\sim cV$ and rescaling by $a$ gives the equivalence. Lastly, take $D_0>1+4/c$. For $p>L^{D_0}$ use monotonicity to bound $Q(p)$ by $Q(L^{D_0})=LV U^{-(D_0-1)c/2+o(1)}$ and $\sum_{p\le d}1/p\ll U$. This proves the first estimate of (8).

**Forced exponents.** Write
$$
 \gamma_j(p)=\lambda\log\big(G_j(p)/G_{j-1}(p)\big)-(1-a+\delta)\log p
 \quad(j\ge1).
$$
The log of $D(d)$ is the sum of the selected increments. The total of the positive increments for $j\ge2$ is $o(L)$. Indeed $G_j/G_{j-1}\le1+1/j$, so they are nonpositive for $p>L^{9/10}$, and at smaller primes their positive parts sum to $O(UV)$ per prime (only $j\ll U$ can be positive). As a function of $\log p$, the first increment has derivative $-1+O(V/U)$ uniformly. By (9) its unique zero occurs at
$$
 y=(e^{A+B/2}+o(1))LU.
$$
Thus $\sum_p\gamma_1(p)^+=(1+o(1))\sum_{p\le y}\log(y/p)\sim y/\log y$ by the prime number theorem. This proves (8).

Substitute into (7). Since
$\delta\log d/L=(c-1)V/2+(c-1)\alpha_d$, taking
$$
 e^{A+B/2}=\frac12,\qquad \frac{2}{c}e^{A-B/2}=\frac12
 \quad\left(A=\frac12\log c-\frac32 b,\ B=b-\log c\right)
$$
proves (6).

For $1\le H\le k/2$, we may upper bound $R_{k,H}$ by $T_{\lceil k/2\rceil}$: changing $k$ by a factor between $1/2$ and $2$ costs $o(L)$ in (6), uniformly for $\log d=O(LU)$, and the cutoff $2LU$ there may be replaced by $3LU$ by the same proof. At fixed $\alpha>0$ optimize (6) by $c=1/(2\alpha)$. For $\alpha_d\to0$ or a negative limit take arbitrarily large fixed $c$; for $\alpha_d\to+\infty$ take $c=1/2$ and for $\alpha_d\to-\infty$ take $c=2$. This proves all upper bounds on mass in (1), (3), (4), including escape from the positive range.

### Structure at a one-rank near-maximum

If $\log\Lambda_k(d)\ge-L(E+C)$ with fixed $C$, (6) forces $\alpha_d$ into a compact subinterval of $(0,\infty)$. With $c=1$ and the above optimum, the loss between the sum of all positive increments and the selected sum for $D(d)$ is $O_C(L)$ by (7)–(8). In particular,
$$
 \sum_{p\mid d,\ p>y}\log(p/y)=O_C(L),\qquad
 \sum_{p\mid d,\ p\le y}\log(y/p)\le\sum_{p\le y}\log(y/p)=O(L).
$$
For $p>L^{9/10}$ and $j\ge2$ one has $\gamma_j(p)\le-c'\log p$ for an absolute $c'>0$. For smaller primes the same bound holds once $j\ge C'U$ with a sufficiently large absolute $C'$; the remaining increments at these primes account for at most $O(L^{9/10}U^2)=o(L)$ in $\log d$. Hence $\sum_{p^e\parallel d}(e-1)\log p=O_C(L)$. We obtain
$$
 \log d=\omega(d)(U+V)+O_C(L),
 \qquad \log\tau(d)=b\,\omega(d)+O_C(L/U).
$$
Here $\omega(d)=O_C(L)$ follows first using $\log y$ in place of $U+V$; in the second equality repeated exponents at larger primes cost $O_C(L/U)$ and the smaller primes together contribute $O(L^{9/10}U)$. This proves the structure conclusion once (1) has been established.

## 2. Auxiliary products with a prescribed logarithmic budget

Fix $\alpha>0$. Put
$$
 j=\left\lfloor L\left(\frac12+\frac{\alpha}{V}\right)\right\rfloor,
 \qquad \ell=\lfloor L\rfloor-j,
 \qquad d=\prod_{i\le j}p_i
$$
with $p_i$ the $i$th prime. The prime number theorem (or partial summation of $\log p_i=\log i+\log\log i+o(1)$) gives
$$
 \log d=j(U+V-1+\log(j/L))+o(L),\qquad \alpha_d\to\alpha. \tag{10}
$$

For any fixed $\epsilon>0$ there are a fixed $\kappa>0$ and a family of squarefree $m$ having exactly $\ell$ prime factors, all in
$(LU^2,\exp(U^3))$, with
$$
 \log m\le \log d-\kappa LU/V,\qquad
 \log\sum_m\frac1m
 \ \ge\ -\log(\ell!)+\ell(1+\log(4\alpha)-W-\epsilon)+o(L). \tag{11}
$$
In particular $m$ is coprime to $d$.

To prove (11), assign each eligible prime the coordinate
$v(p)=V(\log p/U-1)$ and restrict to $0\le v(p)\le R$ for a large fixed $R$. On this interval the measures $V\sum_{p>LU^2}p^{-1}\delta_{v(p)}$ converge weakly to Lebesgue measure by Mertens' prime sum with error $O(1/U)$ before multiplication by $V$; the lower cutoff in $v$ is $2V^2/U=o(1)$. Choose $\theta<4\alpha$ positive and close to $4\alpha$. Take $\ell$ independent samples with probabilities proportional to $p^{-1}\exp(-v(p)/\theta)$. The normalizer is $(C+o(1))/V$ with $C=\int_0^R e^{-v/\theta}\,dv$. The mean coordinate tends to $\mu=C^{-1}\int_0^R v e^{-v/\theta}\,dv<\theta$.

The largest sampling probability is $O(V/(LU^2))=o(1/L)$, so the samples are all distinct with probability at least $\exp(-o(L))$ by sequential conditioning. The probability that the empirical mean differs from $\mu$ by more than any fixed $\eta>0$ is $\exp(-\Omega_\eta(L))$ or less, by the bounded-variable exponential inequality. Thus the intersection of distinctness and the mean constraint still has probability at least $\exp(-o(L))$. Choose $\mu+\eta<4\alpha$. On this event
$$
 \log m\le \ell U\left(1+\frac{\mu+\eta}{V}\right)
 \le \log d-\kappa LU/V
$$
for some $\kappa>0$, since $(j-\ell)U=(2\alpha+o(1))LU/V$. Removing the tilt and dividing by $\ell!$ gives a lower bound on the log harmonic sum of
$$
 -\log(\ell!)+\ell\big(\log C-W+(\mu-\eta)/\theta\big)+o(L).
$$
By taking $\theta$ close enough to $4\alpha$, $R$ large and $\eta$ small, we get (11).

Combining (10) and (11) by Stirling, using $j+\ell=L+O(1)$, yields
$$
 \log\left(\frac1d\sum_m\frac1m\right)
 \ge -L\big(E+I(\alpha)+\epsilon+o(1)\big). \tag{12}
$$
For clarity, without the $\epsilon$ the cost per $L$ here is
$U+(V+W)/2+\alpha-3/2-b-\frac12\log(4\alpha)+o(1)$.

## 3. Calibrating to an integer rank

Uniformly for every $m$ in (11) and $1\le H\le k/2$, there is a family of squarefree corrections $r$ supported on primes in $(P,d]$, $P=\exp(U^3)$, such that
$$
 k-H<\tau(dmr,d)\le k,\qquad
 \log\sum_r\frac1r\ge-\log(k/H)-o(L). \tag{13}
$$
The fixed parameters in (11) are held constant. To make the quantifiers explicit, we may take all $r$ giving the stipulated ranks, and for each fixed $\epsilon'>0$ the error on the right is at most $\epsilon'L$ once $k$ is sufficiently large.

**Elementary short-window estimates.** Suppose $D$ is squarefree, contains $d$ as a factor, and has at most $2L$ prime factors. Write $s=\tau(D,x)$ and put
$$
 N(D,x,\Delta)=\#\{u\mid D:x/(1+\Delta)<u\le x\}.
$$
We use two bounds. For each fixed positive integer $a_0$ we have
$$
\begin{aligned}
 s\ge\exp(L/V)&\quad\Longrightarrow\quad
 N\big(D,x,(LU^2)^{-a_0}\big)\ \le\ s L^{-a_0+o(1)},\\
 s\ge\exp(L^{2/5})&\quad\Longrightarrow\quad
 N\big(D,x,L^{-2}\big)\ \ll\ s L^{-1/3}.
\end{aligned} \tag{14}
$$

Call the $j$ primes dividing $d$ small; each is $O(LU)$ and each other prime of $D$ is larger than all of them. In the first case set $f=a_0$, $h=\lceil L/V^2\rceil$; in the second set $f=1$, $h=\lceil L^{1/3}\rceil$. In both cases $\Delta$ times the largest product of $f$ small primes is $o(1)$.

For each $u$ in the window having at least $h$ small factors, remove any product $q$ of $f$ of them, to get $v=u/q$. The map $(u,q)\mapsto v$ is injective: for fixed $v$ the allowable $q$ lie in an interval of relative width $\Delta$, hence of length $o(1)$ when it contains such a product. This bounds their count of $u$ by $s/\binom h f$.

If $u$ has fewer than $h$ small but at least $h$ other factors, replace a product $p$ of $f$ of the latter by a product $q$ of $f$ small primes absent from $u$. There are at least $\binom h f\binom{j-h}f$ choices, with $v=uq/p\mid D$ and $v\le x$. Given $v$ there are at most $\binom{\lfloor 2L\rfloor}f$ possibilities for $p$ and at most one for $q$ per $p$, by the same width argument applied to $u=vp/q$. This again gives $O_f(s/\binom h f)$ possibilities for $u$. Finally the divisors with fewer than $2h$ factors are at most $\exp(O(h\log(eL/h)))$ in number, negligible compared with $s/\binom h f$ under the respective hypotheses. This proves (14).

**Initialization.** Start with $D=dm$ and deficit $s=k-\tau(D,d)\ge0$, since $\tau(dm)=2^{\lfloor L\rfloor}\le k$. We arrange
$$
 0\le s\le \tau(D,d/P). \tag{15}
$$
If this fails append one fixed prime $p_0\in(P,2P]$, updating $D$ and $s$. The increment in $\tau(D,d)$ is $\tau(dm,d/p_0)\le\tau(dm,d/P)<s$, so there is no overshoot. We have $d/P\ge\sqrt{dm p_0}$ by the slack in (11), hence the new $\tau(D,d/P)$ is at least $\tau(D)/2=2^{\lfloor L\rfloor}>k/2$ by pairing divisors. Also $\tau(D,d)\ge\tau(D,d/P)>k/2$, so the updated deficit is below $k/2$. This establishes (15), which persists because each step only decreases $s$ and increases the right hand side. The harmonic cost for $p_0$ is at most $O(U^3)=o(L)$ in the logarithm.

**Greedy step.** Stop if $s<H$. Otherwise let $x$ be the $s$th divisor of the current $D$. Then $\tau(D,x)=s$ and $x\le d/P$. Whenever $s\ge\exp(L^{2/5})$ choose $\Delta$ from (14), using the first line if $s\ge\exp(L/V)$ and the second otherwise. Append any fresh prime
$$
 d/x<p\le(1+\Delta)d/x.
$$
We have $p>P$, $p\le d$ (as $x\ge s$), and
$$
 \tau(Dp,d)-\tau(D,d)=\tau(D,d/p)\le s .
$$
The new deficit is at most $N(D,x,\Delta)$. Uniformly over nodes, the sum of $1/p$ over eligible primes is $\gg \Delta/\log d$. Indeed the classical prime number theorem with error $O(Xe^{-c\sqrt{\log X}})$ suffices since $X=d/x\ge P$ and $a_0$ is fixed; removal of at most $2L$ primes costs at most $2L/P$.

There are at most
$$
 J_1=1+\frac{\log(k/H)}{(a_0-o(1))U}
$$
steps using the first bound, by (14) and the stopping condition. There are $J_2=O(1+L/(VU))$ further greedy steps, since on entering the second range $\log s<L/V$ and the shrink factor is at most $L^{-1/4}$. These upper bounds may be rounded up. Including initialization and a possible final step, there are always at most $2L$ prime factors in $D$: the indicated number of steps is $o(L)$, which also justifies (14) inductively.

**Terminal correction.** If $H\le s<\exp(L^{2/5})$, put $x=d_s(D)$ as above. We have $x\le\exp(4 L^{2/5})$. In fact choose $h'=\lfloor 3L^{2/5}/U\rfloor$ small prime factors of $d$ in every possible way. The products are at most $\exp(4L^{2/5})$, and their number is $\binom{j}{h'}\ge(j/h')^{h'}>\exp(L^{2/5})$. Choose any fresh prime
$$
 d/(x+1)<p\le d/x .
$$
These primes exceed $P$ for large $L$, and give $\tau(D,d/p)=s$ exactly. Their harmonic sum is at least $\exp(-O(L^{2/5}))$, since the relative width is $1/(x+1)$ and $\log(d/x)\asymp LU$; the same prime number theorem applies and discarding $2L$ used primes is harmless. This ends the construction.

**Summing the paths.** Each first-range greedy choice has total harmonic weight at least $\exp(-(a_0+1+o(1))U)$, and each second-range choice has weight at least $\exp(-O(U))$. Multiply the weight bounds down the tree, padding stopped paths by unit choices, and using the terminal and initial costs only once. The negative log cost of all ordered paths together is at most
$$
 (a_0+1+o(1))U J_1 + O(U J_2+U^3+L^{2/5}).
$$
A fixed product $r$ comes from at most $(J_1+J_2+2)!$ orderings by unique factorization. The log of this factor is at most $(J_1+J_2+2)(U+O(1))$. Thus the total log cost is bounded by
$$
 (1+2/a_0)\log(k/H)+o_{a_0}(L).
$$
Since $\log(k/H)\le bL$, taking $a_0$ arbitrarily large **after** taking the limsup in $k$ proves (13), including immediate stopping ($r=1$).

Finally, for fixed $d$, the events that the part of $n$ supported on primes $\le d$ is **exactly** $dmr$ are disjoint for different $(m,r)$: their two auxiliary prime ranges do not overlap. Each event has density
$$
 \frac{1}{dmr}\prod_{p\le d}(1-1/p),
$$
and this product of local probabilities after the factor $1/(dmr)$ costs $O(\log\log d)=o(L)$ in the logarithm. All these events force $d$ to occupy one of the required ranks. By (12) and (13), letting $\epsilon\downarrow0$ (the integer $d$ from (10) does not depend on it), we obtain for this $d$
$$
 -\log R_{k,H}(d)\le L(E+I(\alpha))+\log(k/H)+o(L). \tag{15a}
$$
This gives the lower bound on $M_k$ by taking $H=1$, $\alpha=1/2$. It also gives the sharpness assertion of (4) whenever $\log(k/H)=o(L)$. Since $I$ vanishes only at $1/2$, the escape statement and (4) give (3), including localization.

For (3a), use the **same** $d$ of (10) with $\alpha=1/2$ throughout the block. For rank $q\in[k,2k]$, take $\ell_q=\lfloor(\log q)/b\rfloor-j$. Then $\ell_q=\ell+O(1)$ and $j=(\frac12+\alpha/V)L+O(1)$ remains true with $L,U,V,W$ evaluated at $q$ (by the mean value theorem). All estimates of §§2–3 are uniform under these bounded changes, since the slack in (11) is a fixed multiple of $LU/V$ and the initial total number of divisors is now $2^{\lfloor(\log q)/b\rfloor}\in(q/2,q]$. Thus (15a) applies simultaneously to the individual densities for every $q$ with the same right hand side up to $o(L)$. In reverse, for every $d$,
$$
 (k+1)\min_{k\le q\le2k}R_{q,H}(d)
 \le \sum_{q=k}^{2k}R_{q,H}(d)\le H T_{\lceil k/2\rceil}(d),
$$
since each rank occurs in at most $H$ windows. By (6) this proves (3a), with localization by the same strict minimum of $I$. This completes Theorems 1 and 2.

## 4. A penalty at typical exact ranks

For (5) we estimate the square-sum of the tails, not just their maximum. In (7) take $c=1$, so $\delta=0$, and temporarily leave $A,B$ arbitrary. We claim
$$
 \frac12\log\sum_{d\ge1}D(d)^2
 =\left(\frac{\pi}{2}e^{A+B/2}+o(1)\right)L. \tag{16}
$$
The Euler product converges since $2(1-a)>1$ and the parameters are fixed at each $k$. Small primes $p\le L^{9/10}$ cost $o(L)$ in its log by the same geometric-moment estimate as in (8). For $p>L^{9/10}$ successive forced factors beyond the first are bounded by $(3/2)^\lambda/p^{1-a}=o(1)$. Thus dropping exponents $\ge2$ costs in the log at most
$$
 O\left((3/2)^{2\lambda}\sum_{n>L^{9/10}} n^{-2(1-a)}\right)=o(L).
$$
Reinstating the $j=1$ terms of the smaller primes costs $o(L)$ as well.

It remains to sum $\log(1+\exp(2\gamma_1(p)))$. The root $y$ and derivative estimate following (9) show that for $p/y$ in any fixed compact subinterval of $(0,\infty)$ the summand is $\log(1+(p/y)^{-2})+o(1)$ uniformly. By the prime number theorem the sum, divided by $y/\log y$, tends to
$$
 \int_0^\infty\log(1+v^{-2})\,dv=\pi
$$
by integration by parts. To justify truncation, the summand for $p\le y$ is $O(1+\log(y/p))$ and that for $p>y$ is $O((y/p)^{3/2})$; the normalized tails at $y/R,Ry$ have limsups $O((1+\log R)/R)$ and $O(1/\sqrt R)$ respectively by partial summation. This proves (16).

Choose $e^{A+B/2}=1/\pi$ and $2e^{A-B/2}=1/2$. Thus $A=-b-\frac12\log\pi$. By (7), (8) and (16),
$$
 \left(\sum_{d\ge1}T_k(d)^2\right)^{1/2}
 \le\exp\left[-L\left(E-\frac12\log(\pi/2)+o(1)\right)\right]. \tag{17}
$$
For the omitted tail $d>\exp(2LU)$ one must not just use $1/d$ at that cutoff: instead apply the same proof of (8) up to $\exp(3LU)$, after which the square-sum norm from $1/d$ is $O(\exp(-3LU/2))$.

Now
$$
 \sum_{k\le j\le 2k} M_j^2\le
 \sum_d\sum_{k\le j\le 2k}\Lambda_j(d)^2
 \le \sum_d T_k(d)^2.
$$
Over this dyadic block, replacing $L,E$ by the corresponding $L_j,E_j$ changes $LE$ by $o(L)$ uniformly. Since $k=\exp(bL)$, (17) bounds the proportion of failures in (5) by $\exp(-2\eta L+o(L))$. Summing over dyadic blocks proves Theorem 3.
