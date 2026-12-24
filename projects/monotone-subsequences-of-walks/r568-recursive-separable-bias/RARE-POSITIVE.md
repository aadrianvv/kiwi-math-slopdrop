# Rare positive signs: the second exponent term and logistic/Gumbel profiles

This proof uses the fixed-bias exponent and Yule limit from P5f and P5g. See the [overview](README.md) for the relationship to the other bias results.

**Theorem.** For the Féray–Rivera-Lopez recursive separable permutation model, let $`p\in(0,1)`$ be the direct-sum probability and $`\beta(p)=\lim_n\log\mathbb E L_n/\log n`$. As $`p\downarrow0`$, with $`L=\log(1/p)`$,
```math
 \frac{\log2}{\beta(p)}=L+\log(4/\pi^2)+o(1),
 \qquad
 \beta(p)=\frac{\log2}{L}+\frac{\log2\,\log(\pi^2/4)}{L^2}+o(L^{-2}).
```
Let $`V_p`$ be the positive stationary Yule limit of $`e^{-\beta(p)t}L_p(t)`$, and put $`X_p=V_p/\mathbb EV_p`$. Then $`\beta(p)^{-1}\log X_p`$ converges to the standard centered logistic law, with convergence of all positive absolute moments. If $`D_p`$ is the limit of $`n^{-\beta(p)}L_n`$ in the fixed-size model, then $`\beta(p)^{-1}\log(D_p/\mathbb ED_p)`$ converges to a standard Gumbel minus its mean $`\gamma`$, also with convergence of all positive absolute moments.

## 1. Inputs and the stationary equation

Use the rate-one binary Yule process. Its leaf count $`N_t`$ is positive geometric of parameter $`e^{-t}`$, independently of the embedded permutation chain. Apply direct sums at positive branch signs and skew sums at the others; the LIS score at a branch is respectively sum or maximum. Let $`T_t^{(p)}X`$ denote the score when leaves have independent nonnegative weights of law $`X`$. By [P5f §§1–2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5f-ultra-fat-tails.md), $`\mathbb E L_p(t)\asymp_p e^{\beta t}`$, with $`0<\beta\le1`$. [P5g](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5g-separable-permutations.md) supplies the positive $`V_p,D_p`$, with convergence in law and mean. Conditioning on a finite top Yule tree, homogeneity and iid descendant limits give $`T_t^{(p)}X_p\overset d=e^{\beta t}X_p`$. Differentiating its mean at zero by conditioning on zero, one, or more branchings gives
```math
 \beta=1-q h_p,\qquad q=1-p,\qquad h_p=\mathbb E\min(X_p,X_p'),\quad \mathbb E X_p=1.
 \tag{1}
```
Indeed the mean score on one split is $`2p+q(2-h_p)`$, while the contribution from three or more physical leaves is $`O(t^2)`$ after averaging their independent unit-mean weights. Here and below primes denote independent copies.

We will only need $`\beta\to0`$ to start. For fixed $`r\ge1`$, the first-split derivative of $`M_r(t)=\mathbb EL_p(t)^r`$ and the deterministic inequalities $`(x+y)^r\le2^{r-1}(x^r+y^r)`$, $`\max(x,y)^r\le x^r+y^r`$, give $`M_r'\le [1+p(2^r-2)]M_r`$. The derivative follows from the first-split convolution using locally bounded moments of the physical Yule count. By Jensen and the exponent estimate, $`\beta\le [1+p(2^r-2)]/r`$. Taking $`r=L/(2\log2)`$ for large $`L`$ proves $`\beta\to0`$.

One also has the following uniform tail for the normalized $`X_p`$:
```math
 \Pr(X_p>x)\le 2 e^{-cx}\quad(x\ge0),\qquad c=(\log2)/3 .
 \tag{2}
```
Indeed the NBU inequality in P5f §1 holds for the geometric Yule horizon. If $`\mu=\mathbb E L_p(t)\ge1`$, iteration of the NBU tail at $`\lceil2\mu\rceil\le3\mu`$ and Markov's inequality give $`\Pr(L_p(t)/\mu>x)\le 2^{1-x/3}`$. Normalization and passage to the limit on open tails give (2).

Write $`X=X_p`$, $`Y=\beta^{-1}\log X`$, and $`T(y)=\Pr(Y>y)`$. Conditioning the stationary identity on the first physical split, and sending its observation horizon to infinity, gives
```math
 X\overset d=e^{-\beta E}\mathcal A(X',X''),\qquad E\sim\operatorname{Exp}(1),
```
where $`E`$ is independent, and $`\mathcal A`$ is sum with probability $`p`$ and maximum otherwise. In detail, the event that the root never splits before a horizon $`t`$ has probability $`e^{-t}`$; given its first split at time $`s<t`$, the normalized child scores have exactly the two independent $`X`$ laws at the remaining duration by stationarity. Let $`W=\beta^{-1}\log\mathcal A(X',X'')`$; thus $`Y\overset d=W-E`$. Its law is absolutely continuous by the independent exponential, so $`W`$ is also atomless (max and sum preserve this for independent atomless positive variables). For finite $`y`$, $`0<T(y)<1`$: the negative direction follows from $`Y=W-E`$, and the positive direction follows by requiring an arbitrarily large geometrically possible leaf count, all positive signs and all leaf weights greater than some fixed positive number in the stationary identity. The formula
```math
 T(y)=\mathbb E[(1-e^{y-W})\mathbf1_{W>y}]
```
therefore differentiates with continuous derivative and gives the exact equation
```math
 -T'(y)=p\,\Pr(X'+X''>e^{\beta y})+a T(y)-q T(y)^2,
 \qquad a=1-2p .
 \tag{3}
```
In particular $`0\le -T'\le1`$. Since the probability in the first term is at least $`T(y)`$, $`-T'\ge q T(1-T)`$.

## 2. Logistic profile and uniform odds bounds

From (1), independence and $`\mathbb EX=1`$,
```math
 \mathbb E|X-1|\le\mathbb E|X-X'|=2(1-h_p)=\frac{2(\beta-p)}q\le 3\beta
```
for $`p\le1/10`$. For sufficiently small $`p`$, also $`32\beta\le1`$. Then
$`\Pr(Y>32)\le3/32`$ and $`\Pr(Y<-32)\le6/32`$, using $`e^{32\beta}-1\ge32\beta`$ and $`1-e^{-32\beta}\ge16\beta`$. A median $`m_p`$ is therefore in $`[-32,32]`$. Integrate $`(\log(T/(1-T)))'\le-q`$ from the median, where $`T=1/2`$. In particular the bounds, with the absolute constant $`C_0=e^{32}`$, are
```math
 T(y)\le C_0 e^{-q y}\quad(y\ge0),\qquad
 1-T(y)\le C_0 e^{q y}\quad(y\le0).
 \tag{4}
```
For instance, the first bound follows directly for $`y\ge m_p`$ and follows from $`T\le1`$ if $`0\le y<m_p`$. The second is symmetric in the reasoning, not an assumption of symmetry of the prelimit law. The exponent $`q`$, not just a fixed number less than one, is important below.

The family $`T`$ is tight by (4) and equicontinuous by (3). Every subsequential locally uniform limit solves $`-T_0'=T_0(1-T_0)`$, by integrating (3) on finite intervals and letting $`p\downarrow0`$; the probability in its first term is bounded by one. The limiting survival functions have the correct limits at both infinities, hence are logistic translates. Also $`\mathbb E e^{\beta Y}=1`$ yields $`\mathbb EY=O(\beta)`$, since
```math
 \left|\frac{e^{\beta Y}-1}{\beta}-Y\right|
 \le \tfrac12\beta\, Y^2 e^{\beta|Y|}
```
and the right-side expectation divided by $`\beta`$ is bounded using (4). Consequently the limiting translate has mean zero. It is unique, with $`T_0(y)=(1+e^y)^{-1}`$. The uniform tails give the stated absolute-moment convergence.

## 3. Tail amplitude and the constant $`\log(4/\pi^2)`$

Now set $`r=a/\beta`$, which tends to infinity. Multiply (3) by $`e^{ay}`$ and integrate the derivative of $`e^{ay}T(y)`$ over the real line. The boundary terms vanish: at minus infinity $`a>0`$, and at plus infinity $`e^{ay}T(y)=x^r\Pr(X>x)`$ with $`x=e^{\beta y}`$, so use (2). The exact matching identity is
```math
 q\int_{\mathbb R}e^{ay}T(y)^2\,dy
 =\frac{p}{a}\,\mathbb E(X'+X'')^r
 =\frac{p\,2^r}{a}\,\mathbb E\left(\frac{X'+X''}{2}\right)^r .
 \tag{5}
```
The factor $`1/a`$ follows by integrating $`e^{ay}`$ up to $`\beta^{-1}\log(X'+X'')`$. The left side tends to
$`\int e^y(1+e^y)^{-2}dy=1`$. On the negative half-line use $`e^{ay}\le e^{y/2}`$ for small $`p`$; on the positive one use (4) and the exact relation $`a-2q=-1`$.

We claim that the last expectation in (5) tends to $`\pi^2/4`$. It is necessary to control the growing power $`r`$, not just use distributional convergence. For $`x\ge1`$, (4) gives $`\Pr(X>x)\le C_0 x^{-q/\beta}`$ and $`q/\beta=r+p/\beta>r`$. With $`B=r^2`$, (2) gives
```math
 \mathbb E X^r
 \le 1+C_0 r\int_1^B \frac{dx}{x}+ 2r\int_B^\infty x^{r-1}e^{-cx}\,dx
 =O(r\log r).
 \tag{6}
```
For the last term, for all $`x\ge r^2`$ and sufficiently large $`r`$ one has $`(r-1)\log x\le cx/2`$, since $`\log x/x`$ decreases and its value at $`r^2`$ suffices.

Let $`G=\{3/4\le X',X''\le5/4\}`$. On its complement at least one of these three possibilities holds:
1. $`\min(X',X'')/\max(X',X'')\le9/10`$. The integrand $`((X'+X'')/2)^r`$ is at most $`(19/20)^r\max(X',X'')^r`$, whose mean is $`O((19/20)^r r\log r)`$.
2. Both coordinates are greater than $`9/8`$. Independence and $`\max(X',X'')^r\le (X')^r+(X'')^r`$ bound the contribution by $`2\mathbb E X^r\,\Pr(X>9/8)\le O(r\log r)(9/8)^{-q/\beta}`$.
3. Both coordinates are less than $`7/8`$, contributing at most $`(7/8)^r`$.

Indeed if a coordinate exceeds $`5/4`$, compare the other with $`9/8`$; if a coordinate is below $`3/4`$, compare the other with $`7/8`$, giving a ratio at most $`6/7`$ in the non-low case. Thus the entire complementary contribution tends to zero.

On $`G`$ put $`Z=\beta^{-1}\log((e^{\beta Y'}+e^{\beta Y''})/2)`$; its derivative in either coordinate is at most $`5/8`$ as long as both exponentials are in $`[3/4,5/4]`$. Increase both negative coordinates to zero and integrate along the segment from $`(0,0)`$ to $`((Y')_+,(Y'')_+)`$, staying within that box. We obtain
```math
 e^{a Z}\mathbf1_G\le
 e^{(5a/8)((Y')_++(Y'')_+)}\mathbf1_G .
```
The left side is bounded in $`L^{4/3}`$, since $`5a/6\le 5/6<9/10\le q`$ and (4) is uniform, with independent $`Y',Y''`$. On every fixed compact set in the $`Y',Y''`$ coordinates, $`Z`$ converges uniformly as a function to $`(Y'+Y'')/2`$. The laws of the pair converge to independent standard logistic variables $`Y_0',Y_0''`$, $`\Pr(G)\to1`$, and $`a\to1`$. Uniform integrability now gives
```math
 \mathbb E[e^{aZ}\mathbf1_G]\longrightarrow
  \big(\mathbb E e^{Y_0/2}\big)^2
 =\left(\int_0^\infty\frac{u^{1/2}}{(1+u)^2}\,du\right)^2
 =\pi^2/4.
```
Together with the complementary split this proves the claim. Equation (5) implies $`p\,2^{a/\beta}\to4/\pi^2`$, or $`a\log2/\beta=L+\log(4/\pi^2)+o(1)`$. First this proves $`\beta\sim \log2/L`$, and then $`p/\beta\to0`$ permits replacing $`a`$ by one in the numerator. Expanding the reciprocal gives the stated second coefficient.

## 4. De-Poissonized Gumbel profile

For each fixed $`p`$, condition on the geometric $`N_t`$ and use the fixed-size law convergence in P5g. Then
```math
 (e^{-t}N_t,\, N_t^{-\beta}L_{N_t})\ \Longrightarrow\ (E_0,D_p)
```
with independent components and $`E_0\sim\operatorname{Exp}(1)`$. To check independence, apply a bounded continuous product test: its expectation factors in the limit because the second conditional expectation at $`N_t=n`$ converges as $`n\to\infty`$, and $`N_t\to\infty`$ in probability. Hence $`V_p\overset d=E_0^\beta D_p`$ and $`\mathbb EV_p=\Gamma(1+\beta)\mathbb E D_p`$. On this product space,
```math
 Y\overset d=\frac{\log(D_p/\mathbb E D_p)}{\beta}
    +\log E_0-\frac{\log\Gamma(1+\beta)}{\beta}.
```
The last two terms are independent of the first. The characteristic function of the centered logistic is $`\Gamma(1+iu)\Gamma(1-iu)`$: the law is $`\log E_1-\log E_2`$ for independent unit exponentials. The characteristic function of the last two terms tends to $`e^{iu\gamma}\Gamma(1+iu)`$, which is nonzero. Division yields limit $`e^{-iu\gamma}\Gamma(1-iu)`$ for the first term by the continuity theorem, the characteristic function of $`-\log E_0-\gamma`$. For moments, the last two terms are in a common bounded interval with probability uniformly bounded below. Independence and (4) then give uniform exponential tails of the first term by restricting to that event, proving convergence of all positive absolute moments.

## Sources and priority scope

The underlying model appears in [Féray–Rivera-Lopez, §1.1 and Proposition 4.2](https://arxiv.org/abs/2306.04278), and the fixed fair-sign walk appears in [Pemantle–Peres, §§2, 4 and 7](https://alea.math.cnrs.fr/articles/v14/14-18.pdf#page=9). The [FACCTS 2025 annual report, printed p. 30 / PDF p. 32](https://bpb-us-w2.wpmucdn.com/voices.uchicago.edu/dist/f/2720/files/2025/07/FCC.AR_.2025.Final_.Compressed.pdf#page=32) describes the Gwynne–Féray project on the recursive separable LIS exponent. It is a public statement of research aims, not a proof or an announcement of the formulas here. [Adhikari–Borga–Budzinski–Da Silva–Sénizergues, Theorem 1.1 and §1.3](https://arxiv.org/pdf/2506.19123#page=8) identify the different exponent for the Brownian separable permuton; their $`\alpha(p)\to1/2`$ at rare positive signs, and they explicitly separate the recursive model as a prospect. Féray–Rivera-Lopez establish singularity of the two permuton laws. Targeted searches of recent primary sources and indexed author publications did not find the recursive endpoint correction or the logistic/Gumbel profiles; this does not certify priority or rule out unpublished concurrent work. The theorem is the successive large-size-then-small-$`p`$ regime, not an assertion for arbitrary joint sequences $`p=p_n`$.
