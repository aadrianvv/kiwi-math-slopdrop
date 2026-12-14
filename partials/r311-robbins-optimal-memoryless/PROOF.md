# The optimal memoryless rule in Robbins' expected-rank problem

See the [review report](../../review/reports/r311.md) for proof scope and priority.

## 1. Statement

Observe $n$ iid uniform scores in $[0,1]$ sequentially. Exactly one must be selected on arrival, and its cost is its rank among all the scores, with the smallest ranked first. A **memoryless** rule bases acceptance only on the current time and score. Write $V_n^{\rm mem}$ for the minimum expected cost in this class.

The limit $V^{\rm mem}$ and its equivalent planar Poisson problem were known. We characterize the globally optimal limiting rule by a contraction and one scalar equation, prove uniqueness up to null sets, and certify
$$
 \boxed{2.32659907645<V^{\rm mem}<2.32659907659.}
$$
This is **not** the unrestricted Robbins value.

The numerical location was well anticipated. [Bruss and Ferguson (1993), pp. 7–8](https://www.math.ucla.edu/~tom/papers/exprank.pdf#page=8) extrapolated about $2.32659$. [Swan, p. 5](https://orbi.uliege.be/bitstream/2268/192589/1/Robbins--Acad.Sciences.pdf#page=18) reports a rule giving $2.32661$ and the Assaf–Samuel-Cahn lower bound $2.29558\ldots$. [Gnedin (2007), §3, (7)–(8)](https://arxiv.org/pdf/0705.2976#page=5) derived a risk functional and a necessary variational equation, noting that the minimizer was not known explicitly. [Mazzella (2026), §3](https://doi.org/10.5281/zenodo.23899928) obtained $2.32660$ by Richardson-extrapolated quadrature over a nine-knot piecewise-linear rule. [Meng (2026), pp. 12–14](https://hexagonmath.org/pdf/2611.01462v1#page=12) distinguishes that estimate from the earlier proved lower bound. Our result concerns global certification, not a new numerical guess.

Use the unit-intensity Poisson process on $[0,1]\times[0,\infty)$ with time first. A threshold $f$ accepts the first point $(t,x)$ with $x\le f(t)$ and incurs one plus the number of other points of smaller height. The optimal memoryless threshold has this parametrization:
$$
 t=2\int_z^1 c(s)\,ds,\qquad f(t)=\frac{1}{z c(z)},\qquad 0<z\le1.
 \tag{1}
$$
There is exactly one $\lambda\in[3,6]$ for which the continuous fixed point below has $2\int_0^1 c=1$:
$$
 \begin{split}
 A_c(z)&=1+\frac{2}{z^2}\int_0^z s^2 c(s)\,ds,\\
 B_c(z)&=\lambda+2z^2\int_z^1\frac{ds}{s^2 c(s)},\\
 c(z)&=\sqrt{A_c(z)/B_c(z)},\qquad \tfrac13\le c(z)\le\tfrac34 .
 \end{split}
 \tag{2}
$$
Use continuous endpoint values $A_c(0)=1$, $B_c(0)=\lambda$. Then
$$
 V^{\rm mem}=J(c):=\int_0^1\frac{A_c(z)}{c(z)}\,dz.
 \tag{3}
$$
In particular $f$ increases strictly and $(1-t)f(t)\to 2$ at the terminal time.

## 2. Cumulative hazard and rearrangement

A deterministic acceptance set in the Poisson problem can first be replaced by a threshold. Given its acceptance intensity $f(t)$ (the length of its vertical section), moving that section down to $[0,f(t)]$ preserves the time law. Conditional on acceptance time, it makes the accepted height stochastically smaller and the mean number of previously rejected points below any given height no larger, by independent Poisson restrictions. Future points are unaffected. For finite risk this improves strictly if a positive area of sections is changed while survival is positive: the expected number of better *future* points is $(1-t)x$, strictly increasing in $x$ for $t<1$. Only sections before certain stopping matter. For admissible first-hit rules the integrated intensity is locally finite before certain stopping: infinite intensity immediately to the right of a time reached with positive survival would give no first point. With no selection assigned infinite loss, the total integrated intensity up to certain stopping must diverge. Randomization independent of observations cannot improve the infimum, by conditioning on the random seed.

Write $u=F(t)=\int_0^t f(s)\,ds$. Then the accepted $u$ has density $e^{-u}$, and the conditional score is uniform on $[0,f(t)]$. Let $t(u)$ be the generalized inverse, and put $q(u)=1/f(t(u))$ for almost every $u>0$. By the substitution formula $du=f(t)dt$,
$$
 0<q(u)<\infty\ \text{a.e.},\qquad \int_0^\infty q(u)\,du\le1,
$$
where unused time, in particular any zero-threshold time, need not be included. Conversely any such $q$ yields a rule on the active interval of length $\int q$ by setting $t(u)=\int_0^u q(v)\,dv$ and $f(t(u))=1/q(u)$. The expected number of better past points at acceptance at $(t,x)$ is $\int_{s<t}(x-f(s))_+ds$. Equivalently, the mean total rank at that point is $1+x-\int_{s<t}\min(x,f(s))\,ds$. Averaging over the uniform accepted score and substituting the clock gives twice the conditional mean:
$$
 2+q(u)^{-1}-2u+\int_0^u H(q(u)/q(v))\,dv,\qquad
 H(y)=
 \begin{cases} y,&0<y\le1,\\ 2-1/y,&y>1.\end{cases}
$$
Indeed, the average of $\min(x,f(s))$ is $f(t)/2$ when $f(t)\le f(s)$ and $f(s)-f(s)^2/(2f(t))$ otherwise. Thus twice the mean rank is
$$
 \mathcal L(q)=\int_0^\infty \frac{e^{-u}}{q(u)}\,du
     +\int_{0<v<u<\infty} e^{-u}H(q(u)/q(v))\,dv\,du.
 \tag{4}
$$
In particular we lose no value by compressing all unused time as above. If $\int q<1$, rescaling $q$ by the reciprocal of its mass strictly improves any finite cost.

Here is a direct rearrangement argument to include uniqueness. On a finite prefix $[0,T]$, sort $q$ in decreasing order, leaving the tail fixed. This cannot increase (4), and improves it strictly if there is a positive-measure set of inversions on the prefix.

First take $q$ constant on equal cells of length $a$ on this prefix. Swap two adjacent inverted values $p<r$ in cells with respective weights $w_1>w_2$, the integrals of $e^{-u}$ on the cells. The first term drops by $(w_1-w_2)(1/p-1/r)$. For any earlier value $b$, since $H'(y)\le y^{-2}$ we have
$$
 H(r/b)-H(p/b)\le b(1/p-1/r).
$$
Hence the increase in interactions with earlier cells is at most that first-term saving times the earlier mass of $q$, at most one. Interactions with later times and within cells are unchanged. The interaction of the swapped cells drops by
$$ a w_2[H(r/p)-H(p/r)]\ge e^{-T}a^2[H(r/p)-H(p/r)]. $$
In sorting, every initially inverted pair is exchanged once. This gives a lower bound for the improvement of
$$
 e^{-T}\int_{0<v<u<T}
  \big[H(q(u)/q(v))-H(q(v)/q(u))\big]_+\,dv\,du.
 \tag{5}
$$
For general $q$ of finite cost use dyadic cell averages on $[0,T]$. These converge in $L^1$ and almost everywhere; their reciprocals converge in $L^1$ by Jensen's bound by the corresponding cell averages of $1/q$, a uniformly integrable family. Decreasing rearrangements also converge in $L^1$, since sorting contracts $L^1$ by the layer-cake formula; martingale subsequences are not needed, just an a.e. convergent subsequence of the rearrangements. Their limit is a.e. positive by equimeasurability. Fatou on the rearranged first term and bounded convergence on the interactions and (5) prove the assertion. Finally let $T\uparrow\infty$; the rearrangements on expanding prefixes converge at almost every fixed $u$ to the decreasing rearrangement of $q$ on the half-line, by convergence of the distribution functions of its superlevel sets. This rearrangement has the same mass and is positive a.e. Fatou proves the nonincrease globally. Formula (5) rules out any optimizer not a.e. nonincreasing.

For decreasing $q$, $H$ in (4) can be replaced by the identity. Write $z=e^{-u/2}$ and $q(u)=z c(z)$. Substitution gives (3) and the mass constraint $M(c):=2\int_0^1 c\le1$. For arbitrary positive $c$ of mass at most one, the corresponding actual cost is **at most** $J(c)$, since $H(y)\le y$. Recall that $J$ is the cost, not twice the cost.

## 3. Contraction and global minimality

Fix $\lambda\in[3,6]$. The right-hand side of (2) maps continuous profiles in $[1/3,3/4]$ into the same box:
$$
 1\le A_c\le 3/2,\qquad
 \lambda\le B_c\le\lambda+6z(1-z)\le\lambda+3/2 .
$$
Use the sup distance on log-profiles. Along a log-linear interpolation, the logarithmic derivatives of $A_c$ and $B_c$ in absolute value are bounded respectively by $(A_c-1)/A_c$ and $(B_c-\lambda)/B_c$ times the speed in this metric. Both fractions are at most $1/3$, so the update contracts by $1/3$. Its unique fixed point in the box depends continuously on $\lambda$, decreases strictly pointwise with $\lambda$ by monotonicity of the map in $c$ and strict decrease in $\lambda$, and satisfies
$$
 \lambda\int_0^1 c=\int_0^1 c^{-1}.
 \tag{6}
$$
This follows by integrating $A_c/c=cB_c$: the interaction integrals cancel by Fubini. At $\lambda=3$, Cauchy–Schwarz gives $\int c\ge1/\sqrt3$. At $\lambda=6$, $A_c<3/2$ for $z<1$ gives $c<1/2$ there. Thus exactly one $\lambda$ in this interval normalizes the mass.

At this fixed point $q(u)=z c(z)$ decreases strictly. Indeed (2) reads
$$
 q(u)^2\left(\lambda+e^{-u}\int_0^u q(v)^{-1}\,dv\right)
   =e^{-u}+\int_u^\infty e^{-v}q(v)\,dv .
$$
Differentiation gives
$$
 2 q q'\left(\lambda+e^{-u}\int_0^u q(v)^{-1}\,dv\right)
 =-e^{-u}\left(1+2q-q^2\int_0^u q(v)^{-1}\,dv\right).
$$
The last product $q^2\int_0^u q(v)^{-1}dv$ is at most $(3/4)^2\,6z(1-z)\le27/32$. The parametrization (1) follows, including its endpoint limit since $1-t=2\int_0^z c$.

For global optimality use the functional
$$
 \mathcal J_\lambda(c)=J(c)+\lambda\int_0^1 c,\qquad
 R_c=cB_c-A_c/c .
$$
For any positive bounded trial $c$ bounded away from zero and any positive competitor $d$ with $J(d)+\int d<\infty$, set $h=\log(d/c)$. The interaction in $J$ is the integral of $2(s/z)^2 c(s)/c(z)$ over $0<s<z<1$. Under replacement by $d$ its integrand is multiplied by $e^{h(s)-h(z)}$. Using the supporting line for that exponential only, followed by Fubini, gives
$$
 \mathcal J_\lambda(d)-\mathcal J_\lambda(c)
 \ \ge\ \int_0^1\left[
 R_c h+\frac{e^{-h}-1+h}{c}+\lambda c(e^h-1-h)
 \right]dz.
 \tag{7}
$$
Here $h$ is integrable since $d+1/d$ is integrable. The two remainders are nonnegative and strictly positive wherever $h\ne0$. At the normalized fixed point $R_c=0$ identically. Thus $J(d)\ge J(c)$ for all $M(d)\le1$, with equality only at $d=c$ a.e. This proves global optimality and uniqueness by Section 2; unit mass leaves no unused time in the inverse clock.

## 4. A self-contained transfer to finite samples

We record the transfer for linear rank cost to avoid any issue of exchanging truncation and limiting optimization. For the classical correspondence see [Gnedin, §4](https://arxiv.org/pdf/0705.2976#page=12).

For each finite $n$, downward interval acceptance is sufficient: conditional on the stopping index, the current observation is uniform on the acceptance set and each earlier observation independently uniform on the complementary rejection set at its index. Moving the sets down improves both comparisons. Sort the resulting acceptance probabilities $p_i$ increasingly, with $p_n=1$. Indeed, exchanging adjacent probabilities $a>b$ into increasing order preserves the probability of reaching the pair and of passing both. When both tests would succeed, accepting the smaller-threshold draw first is stochastically better for comparison with scores outside the pair, and when just one succeeds the same value is used, coupling the two arrangements by swapping the two observations. The contribution from the other member of the pair to the rank when one is selected drops from $a^2/2$ to $(b^2+(a-b)^2)/2$. When both are rejected the outside loss is unchanged. Hence increasing thresholds can be used.

For an upper bound split the Poisson strip into $n$ equal time cells. The minimum score in each cell is an independent exponential of rate $1/n$, so these scores are equivalent to iid uniforms under increasing rescaling. With the minimum observed in a cell, one can simulate the rest of that cell conditionally, independently of other cells. Accept the minimum in the first cell containing a Poisson point below the optimal threshold of (1). These decisions use only the cell index, its minimum and private randomization. They pick a score no worse than the Poisson selection, and the rank among cell minima is no worse than the rank among all points. The last cell has a qualifying point almost surely. Removing randomization by taking an infimum over seeds gives $V_n^{\rm mem}\le J(c)$.

For the converse use sorted optimal thresholds $p_i$ and put $f_n(t)=np_i$ on $[(i-1)/n,i/n)$. Along a subsequence realizing the liminf, extract by monotonicity a further subsequence converging at continuity points to a nondecreasing $f$ taking values in $[0,\infty]$. Write $b\in[0,1]$ for the endpoint of the interval on which $f$ is finite, allowing $b=1$. For each $T<b$ the $f_n$ are eventually uniformly bounded on $[0,T]$. The survival probabilities there converge to $e^{-F(t)}$ by expanding $\prod_{j<i}(1-p_j)$. The contribution of indices $i\le nT$ to the expected rank converges to the corresponding Poisson contribution:
$$
 \int_0^T e^{-F(t)}\int_0^{f(t)}
 \left[1+(1-t)x+\int_0^t(x-f(s))_+\,ds\right]dx\,dt.
$$
Indeed, the discrete conditional cost at score $x/n$ is
$$
 1+(1-i/n)x+\frac1n\sum_{j<i}\frac{(x-np_j)_+}{1-p_j}.
$$
With the survival probability and the score density $dx/n$ this gives the displayed limit by bounded convergence.

There can be no mass of the stopping time lost at $b$. For the selected score $U_\tau$, $nU_\tau$ is tight uniformly in $n$. In fact, for $0<K\le n$, either the rank exceeds $K/2$ or on $\{nU_\tau>K\}$ there are at most $K/2$ observations in $[0,K/n]$. The first event has probability at most $2J(c)/K$, the second at most $e^{-K/8}$ by a binomial lower tail. If $b<1$, survival beyond $b+\delta<1$ tends to zero since $f_n\to\infty$ on an interval there; if $b=1$ the final observation is compulsory. The probability of selection in any interval of duration $2\delta$ with $nU_\tau\le K$ is at most $(2\delta+2/n)K$ by a union bound. Letting $\delta\downarrow0$ and then $K\uparrow\infty$ excludes $b=0$ and gives $e^{-F(T)}\to0$ as $T\uparrow b$. Thus the Poisson rule before $b$ stops almost surely, and monotone convergence of the displayed cost gives a lower bound of $J(c)$ for the liminf, as required.

In particular every subsequential limit of sorted finite optima is the unique rule in (1); it cannot stop by some $b<1$ since that would use mass strictly smaller than one. Hence the scaled sorted optimal thresholds converge to (1) at all interior times, uniformly on compact subintervals of $(0,1)$ by monotonicity and continuity of the limit.

## 5. Integer certificate for the bracket

For any trial $2/5\le c\le3/5$, not necessarily normalized, use $\lambda=4.0122836565$ in (7). Both $1/c$ and $\lambda c$ are at least one, so the two remainders sum to at least $2(\cosh h-1)\ge h^2$. Writing $M=2\int c$ and $U=\int 1/c$, completing a square in (7) for the normalized optimizer gives the lower bound below. Using $c/M$ as a trial rule for the upper bound gives
$$
 J(c)+\lambda(M-1)/2-\tfrac14\|R_c\|_\infty^2
 \ \le\ V^{\rm mem}\ \le\
 J(c)+(M-1)U.
 \tag{8}
$$
The correction in the upper bound affects only the unary term; the double integral is scale invariant. No monotonicity of the trial rule is assumed.

Run **python3 check.py** in the same directory (standard library; Python 3.8 or newer). All verification uses integers. The first ten updates merely propose a trial profile. We detail how to reproduce the bounds independently of its generation.

Set $N=2^{17}, W=10^{24}$ and let the profile on cell $i$, $0\le i<N$, be $c=b_i/W$, with $b_i$ positive integers. Define
$$
 D_i=\sum_{j<i} b_j((j+1)^3-j^3),\quad K_i=D_i-b_i i^3,\quad
 E_i=\sum_{j>i}\left\lfloor\frac{W^2}{b_j j(j+1)}\right\rfloor.
$$
At the cell midpoint $z=t/(2N)$ with $t=2i+1$ we have
$$
 WA_c=W+\frac{b_i t^3+8K_i}{3Nt^2},\qquad
 WB_c=W\lambda+\frac{t W^2+t^2 b_i(i+1)(E_i+\varepsilon_i)}
                          {2N b_i(i+1)},\quad 0\le\varepsilon_i<N .
$$
Thus the code computes floors $a$ and $v$ with $0\le WA_c-a<1$ and $0\le WB_c-v<1+2N^2$. It bounds $W R_c$ at the midpoint by rounding the two terms outwards. Within a cell,
$$
 0\le A_c'=2c-4z^{-3}\int_0^z s^2 c(s)\,ds\le 2/3,\qquad
 -5\le B_c'=-2/c+4z\int_z^1 \frac{ds}{s^2 c(s)}\le20/3 .
$$
Hence $|R_c'|<6$ there, and an allowance of $3/N$ suffices for the whole cell. Values at isolated jumps are irrelevant.

Integrating over cell $i$ gives
$$
 U_i=\frac{W}{N b_i},\qquad
 J_i=\frac{3NWp+b_i(2i+1)p+2K_i}{3N^2 b_i p},\qquad
 p=\max(1,i(i+1)).
$$
The special case $i=0$ uses $K_0=0$. Each integral rounded down in units $1/W$ loses less than one unit. The code includes the sign of the exact mass error when rounding the upper bound. Its two outward bounds in (8), in units $1/W$, are
$$
 2326599076450889172235465,\qquad
 2326599076581860962064081.
$$
These imply the asserted bracket. The variational characterization, uniqueness and the finite-sample limit are independent of this calculation.
