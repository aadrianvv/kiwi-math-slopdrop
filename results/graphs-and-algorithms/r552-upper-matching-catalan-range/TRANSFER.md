# Upper Matching up to a polylogarithmic window at the perfect end

**Research manuscript. Partial, not a proof of the full conjecture.**

Let $G$ be a simple $d$-regular graph on $n=2M$ vertices, $d\ge2$, **$2d\mid n$**. Put
\[
 P(z)=\sum_{j\ge0}m_j(G)z^j,\qquad
 B_d(z)=\sum_{j=0}^d \binom dj^2j!z^j,\qquad Q(z)=B_d(z)^{M/d}.
\]
Here $m_j$ counts matchings of size $j$, so $Q$ is the matching generating polynomial of the union of $M/d$ complete bipartite blocks $K_{d,d}$.

**Theorem.** There is an absolute constant $C$ such that
\[
 [z^k]P(z)\le [z^k]Q(z)\qquad
 (0\le k\le M-C\log^4(2+n)).
 \tag{1}
\]
In this range equality is universal for $k\le2$, equivalent to triangle-freeness for $k=3$, and equivalent to $G$ being the block union for $k\ge4$. The endpoint $k=M$ is classical. The intervening window is **not** covered here. All logarithms are natural.

The [uniform initial-range result](PROOF.md) covers $k\le1+n/12$. This note transfers an occupancy inequality to coefficients with tilted variance at least order $\log^4 n$, uniformly in $d$. **Divisibility is essential to the application of this argument as written:** no global coefficient contour for fractional powers is used.

[Davies, Jenssen and Perkins, Theorem 3](https://arxiv.org/pdf/2004.06695#page=2) prove all sizes for $n\ge N(d)$. [Davies, Jenssen, Perkins and Roberts, Theorem 5](https://arxiv.org/pdf/1704.07784#page=2) use stability and local limit estimates in the range $k>\varepsilon n$, $n\ge N(d,\varepsilon)$. The point in (1) is uniformity in the degree even when $d$ is comparable to $n$. The starting occupancy inequality is due to [Davies, Jenssen, Perkins and Roberts, Theorem 3](https://arxiv.org/pdf/1508.04675#page=3). We include a derivation using the deletion test from the companion proof.

## 1. Real zeros and tilted laws

For any finite simple graph $H$, its matching generating polynomial has only negative real zeros (Heilmann–Lieb). Here is a short proof. Put $\mu_H(t)=\sum_j(-1)^j m_j(H)t^{|V(H)|-2j}$. For $\Im t>0$, recursively
\[
 R_v(H)=\frac{\mu_H(t)}{\mu_{H-v}(t)}
       =t-\sum_{u\sim v}\frac{1}{R_u(H-v)}.
\]
The recursion partitions matchings according to the edge, if any, covering $v$. Starting with the empty graph's polynomial one, induction shows that every such ratio has positive imaginary part and every polynomial in the recursion is nonzero. Conjugation shows all zeros are real, which proves the claim by the substitution $z=-1/t^2$.

For a generating polynomial $F=P$ or $Q$, at real $x>0$ let $X_F$ have probabilities $[z^j]F\,x^j/F(x)$ at $j$. Write $\mu_F(x)$ and $V_F(x)$ for its mean and variance. The normalized generating function is
\[
 \frac{F(xu)}{F(x)}=\prod_i(1-p_i+p_i u),\qquad 0<p_i<1.
\]
Thus $X_F$ is a sum of independent Bernoulli variables. In log fugacity $b=\log x$, the first two derivatives of $\log F(e^b)$ are $\mu_F,V_F$, and the third derivative is $\sum_i p_i(1-p_i)(1-2p_i)$. In particular
\[
 e^{-|t|}V_F(x)\le V_F(xe^t)\le e^{|t|}V_F(x). \tag{2}
\]

## 2. Monotonicity and a uniform initial discrepancy

We use $\mu_P(x)\le\mu_Q(x)$ for all $x>0$. To derive it, recall $A_t$ and the deletion inequality (3) of the companion proof. For fixed $x>0$, solve on $0\le i\le d-1$
\[
 (1+2xi)h_i+(d-i-1)(h_i-h_{i+1})+xi(i-1)(h_i-h_{i-1})=1,
\]
omitting terms with zero multiplier. This real linear system is strictly diagonally dominant, and its solution is positive by considering a minimum. For $g_i=h_i-h_{i+1}$ subtraction of successive equations yields
\[
 (2+4xi)g_i+(d-i-2)(g_i-g_{i+1})+xi(i-1)(g_i-g_{i-1})=2x h_{i+1}
 \quad(0\le i\le d-2).
\]
Hence $g_i>0$ by the same minimum argument. With $c=d h_0$, the original system telescopes to
\[
 (d-r)h_r-xr(r-1)h_{r-1}=c-r\quad(0\le r\le d).
\]
Multiply the deletion inequality by $x^t$ and sum over $t\ge1$. The left side at $t=0$ vanishes because the graph is regular. Using $\sum_t x^t A_t(1)=nP-2xP'$ and $\sum_t x^t A_t(r)=2P'$ gives
\[
 n c P(x)-2(1+xc)P'(x)\ge0.
\]
The same expression with $Q$ is zero by exactness of the deletion count on the block union. This proves the required occupancy comparison, hence $D(x)=\log Q(x)-\log P(x)$ is nonnegative and nondecreasing on the positive real axis.

We may assume $G$ is not the block union and $n$ sufficiently large. By the companion result the first discrepancy occurs at $j=3$ or $4$ and is an integer at least one. At $x_0=n^{-12}$, each coefficient of either polynomial in degree $i$ is at most $n^{2i}$, so the absolute tail of their difference above $j$ is at most
\[
 \sum_{i>j}(n^2x_0)^i\le 2n^{-10(j+1)}\le \tfrac12 x_0^j .
\]
Here the bound on each difference uses nonnegativity of both coefficients. Also $Q(x_0)\le2$. Therefore
\[
 D(x)\ge D(x_0)\ge \frac{Q(x_0)-P(x_0)}{Q(x_0)}\ge n^{-50}\qquad(x\ge x_0).
 \tag{3}
\]

## 3. A quantitative transfer lemma

We prove the following general fact. Let $P,Q$ be polynomials with positive constant terms and only negative real zeros, of degrees at most $n$. Assume $D=\log Q-\log P$ is nonnegative and nondecreasing on the positive real axis. Fix $A>0$, and suppose $x>0$ satisfies
\[
 k=\mu_Q(x)\in\mathbb Z,\qquad V=V_Q(x)\ge C_A\log^4(2+n),\qquad D_0=D(x)\ge n^{-A}.
\]
Then $[z^k]P<[z^k]Q$ for an absolute choice of $C_A$ depending only on $A$. More precisely, when $D_0\le2\log V$,
\[
 \frac{[z^k]\,(Q-P)}{[z^k]Q}
  =(1-e^{-D_0})\left(1+O_A\!\left(\frac{\log^2(2+n)}{\sqrt V}\right)\right).
 \tag{4}
\]
In this lemma the assertions are for $C_A$ sufficiently large. Constants below may be enlarged to handle bounded $n$, since $V\le n/4$.

First,
\[
 \Pr(X_Q=k)\gg V^{-1/2}.
 \tag{5}
\]
Indeed the probability sequence is positive on its support and log-concave by real-rootedness and Newton's inequalities. Concavity of the piecewise-linear interpolation of the log probabilities at their integer mean gives $\log\Pr(X_Q=k)\ge -\operatorname{Ent}(X_Q)$, using natural-log entropy. By comparison with the probability mass proportional to $\exp(-(j-k)^2/(2V))$ on the integers and nonnegativity of relative entropy,
\[
 \operatorname{Ent}(X_Q)\le \tfrac12+\log\sum_{j\in\mathbb Z}e^{-(j-k)^2/(2V)}
 \le \tfrac12+\log(1+\sqrt{2\pi V}).
\]
This proves (5). If $D_0>2\log V$, the desired strict bound now follows from $P(x)/Q(x)<V^{-2}$ and the trivial upper bound one on $\Pr(X_P=k)$.

Suppose henceforth $D_0\le2\log V$. Then $V_P(x)\ge V/2$. Otherwise, for $-\frac18\le t\le0$, by (2) the second derivative of $D(xe^t)$ in $t$ is at least $(e^{-1/8}-e^{1/8}/2)V$. The first derivative and the function are nonnegative there; integrating twice forces $D_0\gg V$, impossible for large $V$.

For $|w|<1$ use the analytic logarithm
\[
 \mathcal D(w)=D_0+\sum_i\log(1+p_i^Qw)-\sum_i\log(1+p_i^Pw),
\]
where the Bernoulli parameters are at $x$. This is $D(x(1+w))$ on the real interval. Its Taylor coefficients beyond degree zero are bounded in absolute value by $n$ since each is a difference of two sums of powers in $[0,1]$ divided by its degree. For $J=\lceil(A+5)\log_2(2+n)\rceil$, the truncation $T_J$ has error at most $D_0 n^{-3}$ on $|w|\le1/2$. On the real segment $[-1/2,0]$, monotonicity gives $0\le\mathcal D\le D_0$, so $\|T_J\|_\infty\le2D_0$ there. Iterating Markov's polynomial derivative inequality on this segment gives $\|T_J^{(i)}\|_\infty\le2D_0(4J^2)^i$. Taylor expansion at the endpoint zero now proves
\[
 \frac{|\mathcal D(w)-D_0|}{D_0}\le
  2(e^{4J^2|w|}-1)+n^{-3}\qquad(|w|\le1/2).
 \tag{6}
\]

Let $\phi_F(\theta)=F(xe^{i\theta})/F(x)$ and $r=P(x)/Q(x)=e^{-D_0}$. For $|\theta|\le\pi$, both $|\phi_F(\theta)|\le e^{-c V\theta^2}$ for an absolute $c>0$. This follows from $|1-p+pe^{i\theta}|^2=1-4p(1-p)\sin^2(\theta/2)$, the variance comparison and $\sin(|\theta|/2)\ge|\theta|/\pi$. When $|\theta|\le1/2$, set $w=e^{i\theta}-1$. Then $\phi_P=\phi_Q e^{D_0-\mathcal D(w)}$, so integrating between the two exponentials yields
\[
 |r(\phi_Q-\phi_P)|
 \le r |\mathcal D(w)-D_0|
       \int_0^1 |\phi_Q|^{1-v}|\phi_P|^v\,dv
 \le (1-r)\frac{|\mathcal D(w)-D_0|}{D_0}e^{-cV\theta^2}.
 \tag{7}
\]
The last step uses $rD_0\le1-r$.

By (6)–(7) the integral of this error over $|\theta|\le1/2$ is
\[
 O\!\left((1-r)V^{-1/2}
      (J^2/\sqrt V+n^{-3})\right).
\]
Indeed substitute $s=\theta\sqrt V$, use $|w|\le|\theta|$, and integrate $(e^{4J^2|s|/\sqrt V}-1)e^{-cs^2}$, which is $O(J^2/\sqrt V)$ for $J^2/\sqrt V\le1$. On the complementary arc the error is $O(e^{-cV/4})$, absorbed by the same bound because $1-r\gg n^{-A}$ and $V\ge C_A\log^4(2+n)$. Fourier inversion applied to
\[
 \phi_Q-r\phi_P=(1-r)\phi_Q+r(\phi_Q-\phi_P)
\]
and division by (5) give (4). Choosing $C_A$ large enough makes its relative error less than one, proving strict comparison.

## 4. Variance of the complete bipartite block

For $0<k<M$, choose the unique tilt $x>0$ with $\mu_Q(x)=k$. This exists by strict positivity of the variance and the endpoint limits of the tilted mean. Since $\mu_Q(x)\le xQ'(0)=xnd/2$, we have $x\ge2/n^2$ and (3) applies.

In one tilted block let $J$ count the unmatched vertices on one side. Write $\mu=\mathbb E J$ and $\sigma^2=\operatorname{Var}J$. Its probabilities $p_j$ satisfy $j^2p_j=(d-j+1)p_{j-1}/x$ for $1\le j\le d$ by the formula for $B_d$. Summation, also after multiplying by $j$, gives
\[
 \mathbb E J^2=(d-\mu)/x,\qquad
 \operatorname{Cov}(J^2,J)=(d-\mu-\sigma^2)/x.
\]
The count $J$ is itself a sum of independent Bernoulli variables, by complementing those for the matching size. Thus its third central moment is at most $\sigma^2$, and $\operatorname{Cov}(J^2,J)\le(2\mu+1)\sigma^2$. Since $\mathbb E J^2\ge\max(\mu,\mu^2)$,
\[
 \sigma^2\ge\frac{d-\mu}{1+x(2\mu+1)}
 \ge\frac{\mu(d-\mu)}{3d}.
\]
Using the $M/d$ independent blocks and $\mu=d(1-k/M)$ proves
\[
 V_Q(x)\ge \frac{k(M-k)}{3M}\ge\frac16\min(k,M-k).
\]

For $k>1+n/12$ in (1), this is at least $C_{50}\log^4(2+n)$ by taking $C$ sufficiently large (the existence of such a $k$ implies $n/2\ge C\log^4(2+n)$). Apply §3 with $A=50$. The remaining values $k\le1+n/12$ follow from the companion result. This proves (1), including strictness. For the perfect endpoint alone, the occupancy comparison implies $P(x)\le Q(x)$ for all $x>0$, so dividing by $x^M$ and passing to infinity also gives its classical coefficient inequality.
