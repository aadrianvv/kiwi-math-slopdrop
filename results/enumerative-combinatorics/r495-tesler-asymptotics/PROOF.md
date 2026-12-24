# Flat Tesler asymptotics through the transition and arbitrary tall profiles

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r495.md). This is not peer review or formal verification.

Proposed proof, pending external review. [Proof and literature review](../../../review/reports/r495.md).

We give the critical logarithmic asymptotics for the flat count and two auxiliary counts, and resolve the superquadratic staircase case posed in [Balashov–Bulavenko–Molybog, *Tesler matrices and Lusztig data*, §5, p. 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p25/pdf/#page=26) (BBM; see also the [August 2024 preprint, p. 15](https://arxiv.org/pdf/2408.01513v1#page=15)). Logarithms are natural. For integer heights $s_1,\ldots,s_W\ge0$ define
$$
 L[s]=\log\#\left\{(a_{ij})_{1\le i\le j\le W}\in\mathbb Z_{\ge0}^{\binom{W+1}2}:
 \sum_{i\le k\le j}a_{ij}=s_k\quad(1\le k\le W)\right\}.
$$
These are BBM’s **integral hook sums**, not the ordinary hook sums. A constant profile $H$ gives $L[H\times W]$, the logarithm of the number of integral flows on the complete ordered graph on $0,\ldots,W$ with net flow $(H,0,\ldots,0,-H)$, or the logarithm of the Chan–Robbins–Yuen count: entry $a_{ij}$ is flow from $i-1$ to $j$.

**Theorem 1 (flat).** Write $K(x)=-\log(1-e^{-x})$ for $x>0$, $K(0)=\infty$. Define
$$
 F(\theta)=\inf_{\substack{D>0\\\nu\ \mathrm{probability\ on}\ [0,D]}}
 \left\{\theta D+\tfrac12\iint K(|x-y|)\,d\nu(x)d\nu(y)\right\},\qquad \theta>0.
$$
Uniformly for all integers $H,W\ge1$,
$$
 \boxed{\displaystyle L[H\times W]=W^2 F(H/W^2)+O(W\log(H+1)).}        \tag{1}
$$
In particular this gives a relative asymptotic throughout $W\asymp\sqrt H$ as $W\to\infty$, where BBM Theorem A gives order of magnitude ([Theorem 29](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p25/pdf/#page=2)). There is a ratio-dependent constant, not an assumption that $H/W^2$ must converge. The two ends of the same function satisfy
$$
 F(\theta)=\pi\sqrt{2\theta/3}+O(\theta)\quad(\theta\downarrow0),\qquad
 F(\theta)=\tfrac12(1+\log(8\theta))+O(\theta^{-1})\quad(\theta\to\infty).        \tag{2}
$$
The leading logarithmic equivalents off transition are already BBM's, not new claims here. We use [Leake–Morales, Theorem 1.5](https://arxiv.org/html/2406.07838v3) for the discrete entropy estimate.

**Theorem 2 (tall).** Set
$$
 S(s)=\sum_{1\le i<j\le W}\log\left(1+\frac{\min_{i\le k\le j}s_k}{W^2}\right).
$$
For arbitrary profiles,
$$
 L[s]= S(s)+O\left(W^2[1+\log(1+S(s)/W^2)]\right).               \tag{3}
$$
Thus $L[s]\sim S(s)$ whenever $S(s)/W^2\to\infty$, in particular for $s_i=\psi(i)$ with $\psi(i)/i^2\to\infty$, as asked following BBM Theorem 36. No monotonicity or regular variation is needed. This estimate does not determine the leading constant for general quadratic staircases.

Section 4 gives the critical asymptotics of BBM's two auxiliary counts as well.

## 1. The flat energy

Put $g(z)=(z+1)\log(z+1)-z\log z$ for $z\ge0$, with $0\log0=0$. Let $E$ be the maximum of $\sum_{i\le j}g(a_{ij})$ over **real** nonnegative interval multiplicities with all heights $H$. Then
$$
 E-(2W-1)g(H)\le L[H\times W]\le E.                       \tag{4}
$$
For the upper bound take the uniform law on the counted arrays, use entropy subadditivity, and bound each marginal entropy by that of the geometric law of the same mean (equivalently, use relative entropy). For the lower bound all $W$ cut sums in Leake–Morales Theorem 1.5 are $H$; their flow entropy (1.4) contains our sum over edges plus nonnegative terms for slack entries. Their lower bound proves (4). Note $g(H)\le 1+\log(H+1)$.

Writing $u_0=0$, the exact dual is
$$
 E=\inf_{0<u_1<\cdots<u_W}
 \left(Hu_W+\sum_{0\le i<j\le W}K(u_j-u_i)\right).            \tag{5}
$$
Indeed assign prices $\lambda_i>0$ to cuts and put $u_i=\sum_{k=1}^i\lambda_k$. The identity $\sup_{z\ge0}(g(z)-bz)=K(b)$ for $b>0$ gives one direction. The primal compact feasible set has a point positive on every interval: assign a small positive amount to each nonsingleton interval and fill each singleton. Since $g'(0+)=+\infty$, any maximum is positive on every interval by mixing with this point. Lagrange multipliers exist (singleton columns give full row rank); the multiplier on cut $i$ is $g'(a_{ii})>0$, and stationarity gives equality term by term.

Abbreviate $I(\nu)=\iint K(|x-y|)\,d\nu(x)d\nu(y)$. Take $\theta=H/W^2$. Sample $W+1$ independent points of a finite-energy trial law on $[0,D]$, sort and subtract the minimum. Ties have probability zero. The expected cost in (5) is at most
$$
 HD+\tfrac12 W(W+1)I(\nu).
$$
We may take trials tending to the infimum with $I(\nu)=O(1+\log(1+\theta))$: the uniform law on $[0,(1+\theta)^{-1}]$ already has such cost by the integrable logarithmic singularity. This gives the upper comparison in (1).

Conversely, smear each point of any configuration in (5), giving mass $1/(W+1)$ uniformly to $[u_i+i/H,u_i+(i+1)/H]$. Distances between different packets are at least their original distances. The self-energy of a single normalized packet is $O(\log(H+1))$ by scaling. For the resulting law on $[0,u_W+(W+1)/H]$ we have
$$
 W^2 F(\theta)
 \le Hu_W+(W+1)+\frac{W^2}{(W+1)^2}\sum_{i<j}K(u_j-u_i)
 +O(W\log(H+1)).
$$
Together with (4) and (5) this proves (1).

## 2. Interpolation

The function $F$ is finite, concave and nondecreasing. To bound it at zero expand $K(r)=\sum_{m\ge1} e^{-mr}/m$. The uniform law on $[0,D]$ gives $I/2\le\zeta(2)/D$ by integration. For a lower bound, for each $m$ the probability
$$
 \frac{m\,dx+\delta_0+\delta_D}{mD+2}
$$
on this interval has constant $e^{-m|x-y|}$ potential $2/(mD+2)$, by direct integration. Its energy is minimal, since this kernel is positive semidefinite (its Fourier transform on the line is $2m/(m^2+\xi^2)$), so the energy of the difference with any other law is nonnegative. Hence $I/2\ge\sum_{m\ge1}1/(m(mD+2))\ge\zeta(2)/(D+2)$. Minimizing proves the first part of (2) and gives $F(\theta)>0$ for every $\theta>0$.

At infinity use $-\log r\le K(r)\le-\log r+r$. The minimum logarithmic energy on $[0,D]$ is $\log(4/D)$, attained by the cosine image $x=D(1+\cos t)/2$ of the uniform measure on $[0,\pi]$. For clarity, in these coordinates the log kernel is $\log(4/D)$ plus
$$
 -\log|1-e^{i(t-s)}|-\log|1-e^{i(t+s)}|.
$$
Replacing the two unit exponentials by radius $b<1$, the extra energy is $2\sum_{j\ge1} b^j(\int\cos(jt)\,d\mu(t))^2/j\ge0$. Since $|1-be^{ix}|^2\ge b|1-e^{ix}|^2$, the original energy is at least the regularized one plus $\log b$. Let $b\uparrow1$; equality for the uniform angle law follows by integrating the logarithm over a full circle (or dominated convergence). Minimizing $\theta D+\tfrac12\log(4/D)$ gives $D=1/(2\theta)$, where the error from replacing the kernel is $O(1/\theta)$. This proves (2).

## 3. Arbitrary tall profiles

Write $b_I=\min_{k\in I}s_k$ for each nonsingleton interval $I$. We may choose its entry independently between zero and $\lfloor b_I/W^2\rfloor$, then fill singleton entries uniquely. Indeed at most $W^2$ intervals cross a given site. Since $\lfloor y\rfloor+1\ge(1+y)/2$, this gives $L\ge S-O(W^2)$.

For an upper bound group nonsingleton intervals by
$$
 2^k\le 1+b_I/W^2<2^{k+1},
 \qquad 2^l\le |I|<2^{l+1}.
$$
Consider a nonempty group of size $N=N_{kl}$. Every such interval contains a multiple of $2^l$ and a site with $s_i<2^{k+1}W^2$. For each grid multiple keep the nearest such low site on each side, including the multiple if low and ignoring missing choices. The resulting at most $2W/2^l$ low sites hit every interval of the group, by looking from a contained grid multiple towards a contained low site. The sum of the group's entries is therefore at most $B=2^{k+2}W^3/2^l$. By stars and bars its log count is bounded by
$$
 \log\binom{N+\lfloor B\rfloor}{N}\le N(1+\log(1+B/N))
 \le N\big(k\log2+\log(W/2^l)+\log(W^2/N)+O(1)\big).
$$
The $k\log2$ parts sum to at most $S$, and the length costs sum to $O(W^2)$ since at most $W$ intervals have each given length and $\sum_{d=1}^W\log(W/d)=O(W)$.

For $W\ge2$ normalize $N_{kl}$ by the total $M=\binom W2$. The remaining cost is $M\log(W^2/M)$ plus $M$ times the joint entropy of $(k,l)$ for a uniform nonsingleton interval. The first marginal has mean at most $S/(M\log 2)$, and the second after replacing $l$ by $\lfloor\log_2 W\rfloor-l$ has bounded mean by the length estimate. Subadditivity and the same geometric entropy bound $g$ prove (3); $W=1$ is immediate. In the case $\psi(i)\gg i^2$ in the sense $\psi(i)/i^2\to\infty$, every interval in the last half of the sites has $b_I/W^2$ tending uniformly to infinity, proving the stated equivalent.

## 4. The two auxiliary critical counts

Use BBM Definitions 21–23. $L\{HW,W\}$ counts logarithmically all arrays with the sum of heights $HW$, that is, $\sum_{i\le j}(j-i+1)a_{ij}=HW$. $L_r(H\times W)$ instead prescribes weighted row sums $\sum_{j\ge i}(j-i+1)a_{ij}=H$ at each row. For $H/W^2\to\theta\in(0,\infty)$,
$$
 \begin{aligned}
 W^{-2}L\{HW,W\}&\longrightarrow
 G(\theta)=\inf_{b>0}\left\{\theta b+\int_0^1(1-x)K(bx)\,dx\right\},\\
 W^{-2}L_r(H\times W)&\longrightarrow
 R(\theta)=\int_0^1\inf_{b>0}\left\{\theta b+\int_0^u K(bx)\,dx\right\}du.
 \end{aligned}
$$
The same formulas, evaluated at $\theta=H/W^2$ with error $o(1)$, hold uniformly on compact positive ratio ranges by subsequences and continuity (both functions are finite and concave).

The individual weighted-row count is the classical restricted-partition number (see [Szekeres](https://doi.org/10.1093/qmath/4.1.96) and [Canfield, §2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i2r6/pdf/#page=2)), since one may conjugate partitions with part sizes at most the row length. We include one elementary partition estimate covering both auxiliary problems. For the first count, part size $j$ has $W-j+1$ distinguishable types; for a single row of length $d$ it has one type for $1\le j\le d$ and none otherwise, as in BBM Proposition 25. Use scale $D=W^2$ for the first count and $D=W$ for the row, with $d/W\to u>0$. Target weight $B$ is $HW$ or $H$, so $B/(WD)\to\theta$. Give every multiplicity an independent geometric law of ratio $e^{-bj/W}$ on nonnegative integers. The log partition function divided by $D$ tends to the corresponding integral $J(b)$ by Riemann sums (the logarithmic singularity is integrable and decreasing near zero). The mean weight divided by $WD$ tends to $-J'(b)$ by the same argument, and variance is $O_b(DW^2)$ since each type contributes $O_b(W^2)$.

The generating function upper bound is $\theta b+J(b)$ on the log scale $D$. The minimizer satisfies $-J'(b)=\theta$, uniquely since the left side decreases continuously from infinity to zero. For a lower bound use $b$ such that $-J'(b)=\theta-\varepsilon$ with $0<2\varepsilon<\theta$. With probability tending to one the weight lies between $(\theta-2\varepsilon)WD$ and $B$. Each array in this range has probability at most $\exp(-D[J(b)+b(\theta-2\varepsilon)+o(1)])$. Pad a fixed unit type to hit $B$ exactly, losing multiplicity at most $B+1$. Since $\log(B+1)=o(D)$, letting $\varepsilon\downarrow0$ proves the matching lower bound. For the row assertion sum over rows: the individual normalized logs are uniformly bounded by the full-length upper bound with $b=1$, so dominated convergence of the row step functions applies.

In fact $F(\theta)<G(\theta)$ throughout the critical regime. At the optimizing $b$ for $G$ its value is precisely the trial in $F$ with $D=b$ and the uniform law. This law's $K$-potential is continuous, strictly larger in the middle than at the ends by monotonicity of $K$. Moving a sufficiently small amount of mass from an interior interval to an equal-length end interval strictly lowers energy: the first variation is negative and the second-order term finite. Thus the auxiliary universe bound alone does not give the flat constant. Similarly $R<G$ since the minimizing row parameter depends strictly on $u>0$, whereas $G$ imposes one common parameter.

## December 15 companion

[Critical Profiles](CRITICAL-PROFILES.md)

For every nonnegative integer hook-height profile, the log count differs from a nonlocal continuum dual at its N-scaled height interpolant by at most O(N+∑ log(1+s_k)), with N=W+1. Heights comparable to k² have a relative asymptotic for the log count without regularity assumptions. Bounded interpolants converging locally uniformly to a positive continuous interior shape have a positive finite limiting normalized log count. Companion extending R495 to the nonflat critical range; retain its existing stable rank. This is an asymptotic for the logarithm, not a multiplicative equivalent for the unlogged count.
