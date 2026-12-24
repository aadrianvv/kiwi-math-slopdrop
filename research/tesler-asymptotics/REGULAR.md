# The second term for ordinary Tesler matrices and bounded-step profiles

Research draft. Proposed proof, pending external review.

For $s=(s_1,\ldots,s_n)\in\mathbb Z_{\ge0}^n$ put
$$
 L[s]=\log\#\left\{(x_I)_{I\subseteq[1,n]\text{ nonempty interval}}:
 x_I\in\mathbb Z_{\ge0},\quad\sum_{I\ni i}x_I=s_i\quad(1\le i\le n)\right\}.
$$
These heights are the **integral** hook sums; the ordinary hook sums are the successive differences starting at zero. Indeed $x_{[i,j]}$ represents flow from $i-1$ to $j$. Thus $s_i=i$ counts ordinary Tesler matrices with every hook sum one. All logarithms are natural.

**Theorem.** For fixed $A\ge1$, if $|s_{i+1}-s_i|\le A$ for all $1\le i<n$, and $H=\max_i s_i$, then
$$
 \boxed{\displaystyle
 L[s]=\sum_{i=1}^n\left(\pi\sqrt{2s_i/3}-\tfrac34\log(1+s_i)\right)
       +O_A(n+H).}                                                 \tag{1}
$$
There is no monotonicity condition. In particular, the ordinary count satisfies
$$
 \boxed{\displaystyle
 \log T(1^n)=\pi\sqrt{8/27}\ n^{3/2}-\tfrac34 n\log n+O(n).}           \tag{2}
$$

The first-order asymptotic in (2) is [Balashov–Bulavenko–Molybog, *Tesler matrices and Lusztig data*, Corollary 37, p. 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p25/pdf/#page=17); see their Theorem 36 for growing profiles and [Leake–Morales, introduction](https://arxiv.org/pdf/2406.07838#page=2) for preceding work and the problems of O'Neill and Pak. The refinement here is the logarithmic correction with a linear error for $H=O(n)$, not a claim to the leading constant. This proof needs neither the flat critical limit nor the transfer-matrix spectrum.

## 1. Geometric estimates

Set $a=\pi/\sqrt6$. For $u>0$ let
$$
 K(u)=-\log(1-e^{-u}),\qquad m(u)=\frac1{e^u-1},\qquad
 g(u)=K(u)+u m(u).
$$
The geometric variable with mass $(1-e^{-u})e^{-uk}$ at $k\ge0$ has mean $m(u)$, standard deviation $v(u)=\sqrt{m(u)(1+m(u))}=1/(2\sinh(u/2))$, and entropy $g(u)$. We use
$$
 |K'(u)|+|g'(u)|\le C u^{-1}e^{-u/4},\qquad
 |m'(u)|\le C u^{-2} e^{-u/2}.                                  \tag{3}
$$
Indeed $K'=-m$, $m'=-v^2$, $g'=um'$. As $b\downarrow0$,
$$
\begin{aligned}
 \sum_{\ell\ge2} K(\ell b)&=a^2/b+\tfrac32\log b+O(1),\\
 \sum_{\ell\ge2}\ell m(\ell b)&=a^2/b^2+O(1/b),\\
 \sum_{\ell\ge2}g(\ell b)&=2a^2/b+\tfrac32\log b+O(1).
\end{aligned}                                                       \tag{4}
$$
For the first formula, $K(x)+1_{x\le1}\log x$ has finite variation and integral $a^2-1$ on the positive half-line, so the sum over positive multiples of $b$ equals $(a^2-1)/b+O(1)$. Stirling's formula gives $\sum_{\ell\le1/b}-\log(\ell b)=1/b+\frac12\log b+O(1)$. Remove $K(b)$. The second follows by decreasing integral comparison for $x m(x)$, of integral $a^2$, removing $m(b)$. Both integral evaluations use positive exponential series. The third formula follows by addition.

A useful local comparison is as follows. For an interval $I$ of length $\ell$ containing $i$, write $S=s_i$. In the upper bound choose $b(x)=a/\sqrt{1+x}$; in the lower bound choose $b(x)=a/\sqrt{x}+B/x$ on $x\ge s_0$, with $B\ge1$ and $s_0$ large enough that $B/\sqrt{s_0}\le a/4$. Only intervals in this domain are used. Put $\beta_I=\sum_{j\in I} b(s_j)$. For $S\ge1$ and $\ell\le S/(2A)$, the heights on $I$ are comparable to $S$, whence
$$
 |\beta_I-\ell b(S)|\le C_A\ell^2/S^{3/2},\qquad
 \min\{\beta_I,\ell b(S)\}\ge c\ell/\sqrt S.
$$
By (3), replacing $\beta_I$ by $\ell b(S)$ costs at most
$$
 C_A e^{-c\ell/\sqrt S}
 \begin{cases}
 \ell/S &\text{for }K,g,\\
 1/\sqrt S &\text{for }m.
 \end{cases}                                                     \tag{5}
$$
For $\ell>S/(2A)$ both arguments are at least $c_A\sqrt\ell$ since $s_j\le S+A\ell$, giving exponentially summable errors even with a factor $\ell$. These estimates have constants independent of $B,s_0$.

## 2. Singleton slack, means and entropy

After choosing all nonsingleton intervals, the singleton values are forced, and exist exactly when the nonsingleton loads $N_i$ satisfy $N_i\le s_i$. Thus with the upper choice of rates
$$
 L[s]\le\sum_i s_i b(s_i)+\sum_{|I|\ge2}K(\beta_I).
$$
Group intervals by their left endpoint $i$ and extend the uniform-rate sums to infinity. The cost of (5) is $O_A(1)$ per site. Now (4) gives the upper bound in (1), even with error $O_A(n)$.

For the lower bound take the second choice of rates. Call a site low if $s_i<s_0$; freeze to zero all nonsingletons meeting a low site. Additional nonsingletons to be discarded below will also be frozen to zero. On each remaining nonsingleton take an independent geometric with rate $\beta_I$. For $S=s_i\ge s_0$, since at most $\ell$ intervals of length $\ell$ cover $i$, (5) and (4) yield
$$
 \mathbf E N_i
 \le\sum_{\ell\ge2}\ell m(\ell b(S))+O_A(\sqrt S)
 \le S-(B/a-C_A)\sqrt S.                                        \tag{6}
$$
Here $(1+x)^{-2}\le1-x$ on $[0,1/4]$ and $C_A$ is independent of $B,s_0$.

Before additional discards, the sum of geometric entropies is at least the main sum in (1) minus $O_{A,B,s_0}(n+H)$. To see this, omit low starting sites at bounded cost per site. At each other starting site use (5) for the available intervals and compare with the infinite sum in (4). A missing interval meeting a low site has $S\le s_0+A\ell$, so the omitted uniform-rate entropies of this kind sum to $O_{A,s_0}(1)$ per start. Intervals extending past the right end cost at most
$$
 \sum_{\ell\ge2}\ell g(a\ell/\sqrt H)=O(H)                          \tag{7}
$$
for $H\ge1$, by $g(x)=O(1+|\log x|)$ near zero and exponential decay at infinity. Finally $2a^2/b(S)=2a\sqrt S+O(B)$ and $\log b(S)=-\frac12\log S+O(1)$.

We will make additional discards costing at most $O_{A,s_0}(n+H)$ in entropy, and prove that with probability at least $\exp(-C_A n)$
$$
 |N_i-\mathbf E N_i|\le D_A\sqrt{s_i}\qquad(s_i\ge s_0)              \tag{8}
$$
simultaneously, with $D_A$ independent of $B,s_0$. Choose $B$ large and then $s_0$ large in (6), so this ensures feasibility. Every outcome has log probability
$$
 -\sum_{I\ {\rm retained}}g(\beta_I)
 -\sum_{i:\,s_i\ge s_0} b(s_i)(N_i-\mathbf E N_i).
$$
On (8) the second term is $O_A(n)$. Dividing the probability lower bound by the upper bound for the mass of one such outcome proves (1). It remains to establish the discards and (8).

## 3. Dyadic endpoint squares

Write $I=[p,q]$. Handle $q=p+1$ separately. For $q-p\ge2$, partition the positive integer line into successive dyadic blocks of size $L$, starting at $1$. Choose the largest dyadic $L$ for which the blocks containing $p,q$ differ in index by at least two. At scale $2L$ the parent blocks are consecutive, so the two $L$-blocks differ in index by two or three. The whole Cartesian square of the two blocks uses this same rule. This partitions the endpoint pairs into disjoint squares (cut off at $n$), each with
$$
 L\le |I|\le4L.
$$
At a scale $L$ there are $O(n/L)$ nonempty squares and any site belongs to the span from the first to the last endpoint of at most a constant number. Discard incomplete squares at the right end. There are $O(1)$ per scale, with total entropy cost bounded by
$\sum_{L\ {\rm dyadic}}O(L^2 g(aL/\sqrt H))=O(H)$ as in (7).
Also discard squares whose span contains a low site. For a remaining-to-be-frozen interval in one, every height on the interval is at most $s_0+4AL$, so this costs
$$
 O\left(n\sum_{L\ {\rm dyadic}} L g(aL/\sqrt{s_0+4AL})\right)
 =O_{A,s_0}(n).
$$
If $H=0$ there is nothing to prove.

For the adjacent pairs and full retained squares with $L<L_0(A)$, impose separately on each variable $|X-\mathbf E X|\le4(1+\mathbf E X)$. By Markov these events cost at most $\exp(O_A(n))$ in reciprocal probability. For a cut $i$ in such an interval, $m(\beta_I)\le1/\beta_I\le\sqrt{S+4AL_0}/a$. There are $O_A(1)$ such intervals per site, giving $O_A(\sqrt S)$ total error. The scale threshold $L_0$ will only depend on $A$.

For $L\ge L_0$ subdivide both endpoint blocks into groups of size
$$
 d=2^{\lfloor(15/16)\log_2 L\rfloor},\qquad M=L/d\asymp L^{1/16}.
$$
This gives $M^2$ tiles of $d^2$ intervals per square. Discard a tile if every rate in it exceeds $(17/16)\log L$. By $g(u)=O((1+u)e^{-u})$ for $u\ge1$, this loses at most $O(n L^{-1/16}\log L)$ per scale, summable over dyadic scales.

For any retained tile, an interval witnessing a rate at most $(17/16)\log L$ has some site of height $\gtrsim L^2/\log^2 L$. Throughout the square span heights therefore have this lower bound and are comparable, since their variation is at most $4AL$. All individual site rates on the span are comparable. Two intervals in that tile differ at $O(d)$ sites, hence their rates differ by $O(d/L)$ relatively and $O((d/L)\log L)=o(1)$ absolutely. Thus all geometric means on a tile are comparable to a common $m$, with $m\gtrsim L^{-9/8}$ since rates are at most $(9/8)\log L$. Their standard deviations are comparable to $v=\sqrt{m(1+m)}$. The standard deviation $\sigma$ of the tile total satisfies
$$
 \sigma\asymp dv,\qquad
 \frac{1+m}{\sigma}\lesssim L^{-3/8},\qquad
 \sigma\lesssim_A (d/L)\sqrt{s_i}
 \quad\text{for every }i\text{ in the square span}.             \tag{9}
$$
The last inequality uses $v(u)\le1/u$ and the height comparison.

## 4. A conditioned tile

Let $X$ be the centered tile total. Impose the event
$$
 E=\{|X|\le\sigma L^{-5/64}\}.
$$
The Berry–Esseen inequality for sums of independent variables gives
$\Pr(E)\gtrsim L^{-5/64}$, since the error is $O((1+m)/\sigma)=O(L^{-3/8})$: each third centered absolute moment is $O(m(1+m)^2)$ by the geometric moment formula.

For the sum $Y$ of **any** subset of the centered entries in the tile, we claim
$$
 |\mathbf E(Y\mid E)|\lesssim\sigma L^{-1/64},\qquad
 \Pr(|Y|>u\sigma\mid E)\lesssim L^{5/64} e^{-cu}\quad (u\ge1).     \tag{10}
$$
For the tail, before conditioning, the log moment-generating function of each centered entry has second derivative $v(\beta_I-z)^2\lesssim v^2$ for $|z|\le c/(1+m)$ with $c>0$ small. This follows from the geometric formula and comparability of the means. At $z=\pm c'/\sigma$, allowed by (9), the log moment-generating function of $Y$ is thus $O(1)$. Use Chernoff and divide by $\Pr(E)$.

For the bias, let $Z=X-Y$, independent of $Y$ before conditioning. If $\operatorname{sd}(Y)\le\sigma L^{-1/8}$, Cauchy–Schwarz gives
$|\mathbf E(Y\mid E)|\lesssim \sigma L^{-1/8+5/128}$. If $\operatorname{sd}(Z)$ is this small, use the same bound for $Z$ and the definition of $E$. Otherwise both separate normal approximation errors in distribution function are $O((1+m)L^{1/8}/\sigma)=O(L^{-1/4})$. For
$$
 \Pr(Y>u\sigma,E),\qquad \Pr(Y<-u\sigma,E)
$$
replace $Y,Z$ one at a time by independent centered normals of the respective variances. Each replacement has error $O(L^{-1/4})$, since fixing the other variable gives an interval condition, possibly empty. For the normals the two probabilities agree by simultaneous reflection. Divide the resulting signed difference by $\Pr(E)$ and integrate over $0\le u\le C\log L$; for larger $u$ use the tail bound in (10), taking $C$ large. The result after dividing the bias by $\sigma$ is $O(L^{-1/4+5/64}\log L+L^{-2})$, proving (10).

## 5. Fringes and completion

In each large square impose $E$ on all retained tiles. The tiles remain independent. For each $i$ in the span, the intervals covering $i$ form all of the square, or a prefix of rows or suffix of columns: the endpoint blocks are disjoint and ordered. Thus the centered contribution at this cut consists of full tiles and at most $M$ fringe subsets, from distinct tiles.

By (9) and the tile events, the full tiles contribute in absolute value at most
$$
 C_A M^2(d/L)\sqrt{s_i}\ L^{-5/64}
 \lesssim_A \sqrt{s_i}\ L^{-1/64}.
$$
By (9)–(10) the sum of the conditional biases of fringe subsets is likewise bounded in absolute value by $C_A\sqrt{s_i}\ L^{-1/64}$. For fixed $i$, truncate each centered fringe variable at absolute value $C_A(d/L)\sqrt{s_i}\log L$. Taking the constant large enough, the probability of changing one such variable is at most $L^{-8}$ and the expected absolute change at most $(d/L)\sqrt{s_i} L^{-8}$, by (10). Conditional Hoeffding for the independent bounded truncations gives for their sum, about its conditional expectation, a probability at most
$$
 2\exp\left(-c_A M L^{-2/64}/\log^2 L\right)
$$
of deviation exceeding $\sqrt{s_i}\ L^{-1/64}$. Since $M\gtrsim L^{4/64}$, a union bound over the at most $4L$ cuts and all truncations gives probability less than $1/2$ of any failure for $L_0(A)$ large.

Consequently each large square has probability at least
$\frac12\exp(-C M^2\log L)$ of giving centered errors at every cut bounded by $C_A\sqrt{s_i}\ L^{-1/64}$. Distinct squares use disjoint variables even across scales. Since
$$
 \sum_{L\ {\rm dyadic},\ L\ge L_0} (n/L) M^2\log L=O(n),
$$
all the desired events together have probability at least $\exp(-O_A(n))$. At a cut only boundedly many squares per scale contribute, and $\sum_{L\ {\rm dyadic}}L^{-1/64}<\infty$. This proves (8) with the asserted independence of constants, hence (1). Finally summing (1) for $s_i=i$ gives (2).
