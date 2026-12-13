# Quadratic tails and the sharp finite-horizon error in Robbins' problem

*Research draft, 13 December 2026. Proposed proof, pending independent review.*

## Results

Observe $N$ independent uniform $[0,1]$ scores online, smaller preferred, stopping on exactly one score without recall. Let $V_N$ be the optimal expected final rank, and $V$ the limiting value. For an optimal stopping time $\tau$ put $W=N U_\tau$, $R=R_\tau$. The probability of reaching the stage with $k$ observations still to be inspected, including the next draw, is denoted by $S_k$.

**Theorem.** With absolute, effective constants,
$$
V_{2n}-V_n=\Theta\left(\frac{\log n}{n}\right),\qquad
V-V_n=\Theta\left(\frac{\log n}{n}\right).
\tag{1}
$$
In addition,
$$
S_k\asymp(k/N)^2 \quad(1\le k\le N),\qquad
\mathbb P(W>z)\le K z^{-2}\quad(z\ge1)
\tag{2}
$$
with a matching lower bound $c z^{-2}$ for $1\le z\le c_0 N$. In particular both $\mathbb E W^2$ and $\mathbb E R^2$ are of order $\log N$ as $N\to\infty$.

The proof below is discrete and does not assume existence of an optimal rule in any limiting model. Limit existence, the Poisson embedding, and full-history threshold structure are classical background; see [Bruss (2005)](https://doi.org/10.1239/jap/1110381374), [Gnedin (2007), §4](https://arxiv.org/abs/0705.2976), [Bruss and Swan (2009)](https://orbi.uliege.be/bitstream/2268/188893/1/2009%20JAP%20-%20Swan%20Bruss.pdf), and [Goldenshluger and Malinovsky (2026), §4](https://arxiv.org/abs/2610.33701). [Numerical bounds for the Poisson limit](https://hexagonmath.org/2611.01462v1) address a different question; we obtain the order of the finite-horizon error, without a new numerical value.

The companion finite-memory algorithm combined with (1) gives arbitrary-accuracy certified computation of the unrestricted $V$. Its history size can be reduced to $O(\varepsilon^{-2/3}\log^{1/3}(2/\varepsilon))$ quantized past observations. This is a characterization by effective approximation, not a closed-form evaluation, a practical numerical scheme for many digits, or an asymptotic equivalent for $V-V_n$.

## 1. Three elementary comparisons

Index the independent draws backwards: $U_j$ in this proof denotes the draw at the stage with $j$ observations remaining, so the order is $U_N,U_{N-1},\ldots,U_1$. Set
$$
h_j(v)=\#\{r>j:U_r\le v\},\qquad a_j=N/j .
$$
For $j\ge2$ the immediate conditional risk at score $u$ is
$$
I_j(u)=1+h_j(u)+(j-1)u.
$$
Write $C_j(u)$ for the optimal continuation cost after rejecting $u$ at this history. It is nonincreasing in $u$: each fixed future rule pays less or the same as the current score increases, and the feasible family of such rules is unchanged. Hence the optimal stopping region is an initial interval, with the possible endpoint immaterial. At $j=1$ the threshold is $1$. These comparisons hold at arbitrary histories by backward induction. All optimal rules agree almost surely on live histories.

The optimal expected **score** among $r$ fresh uniforms without recall is denoted by $b_r$. Bellman induction gives
$$
b_1=1/2,\qquad b_r=b_{r-1}-b_{r-1}^2/2,\qquad
\frac1{r+1}\le b_r\le\frac{2}{r+3}.
\tag{3}
$$
The lower bound uses the expected minimum, and the upper follows by taking reciprocals in the recursion. This score-minimizing rule (the Moser rule) accepts below $b_{j-1}$ with $j\ge2$ draws left. Its survival probability from $r$ down to $k$ is at most
$$
\prod_{j=k+1}^r (1-b_{j-1})
\le \prod_{j=k+1}^r(1-b_{j-1}/2)^2
= (b_r/b_k)^2\le16(k/r)^2 .
\tag{4}
$$
Its expected rank among those $r$ scores is at most $1+(r-1)b_r\le3$: conditional on stopping at a given score and stage, all earlier draws are independent uniforms truncated from below at deterministic thresholds. The remaining draws are fresh. This also proves $V_N\le3$. On rejecting $u$, one may thus achieve
$$
C_j(u)\le 4+\mathbb E h_j(Y),\qquad \mathbb E Y=b_{j-1},
\tag{5}
$$
with $Y$ the score from the Moser rule on the $j-1$ future draws. The extra $1$ charges the rejected $u$.

We use the following uniform empirical bound. For at most $N$ independent scores, each uniform on some $[s,1]$ with $0\le s\le1/2$ possibly different, let $H(v)$ count those at most $v$ and $M(v)=\mathbb E H(v)$. For $0<\delta\le1,\ D\ge6$,
$$
\mathbb P\big(\exists v\in[0,1]: |H(v)-M(v)|>\delta Nv+D\big)
\le16\delta^{-2}\exp(-\delta D/4).
\tag{6}
$$
Indeed $M(v)\le Nv$ and $M$ is $2N$-Lipschitz. At a fixed $v$ the two centered exponential moments at $\pm\delta/2$ are at most $\exp(\delta^2 Nv/4)$ by independence and $e^{\pm t}-1\mp t\le t^2$ for $0\le t\le1/2$. Apply Markov's inequality at level $\delta Nv+D/2$ on the grid $v=i/N$. Summing the resulting geometric series costs at most $16\delta^{-2}$. Monotonicity of $H$ and the Lipschitz bound on $M$ lose at most $2+\delta\le D/2$ between grid points.

## 2. Upper survival and score tails

Fix a stage $j\ge2$, abbreviate $a=N/j$, and take $\delta=a^{-1/4}$, $D=6a^{3/4}$. With failure probability at most $p_j=16a^{1/2}e^{-3\sqrt a/2}$ the past count obeys (6) about $(N-j)v$. On this good past the optimal rule accepts throughout
$$
u<r_j=(1-16\delta)_+ b_{j-1}.
$$
Indeed when $r_j>0$, any future selection pays at least the contribution of the past, so
$$
C_j(u)\ge(1-1/a-\delta) N b_{j-1}-D,\qquad
I_j(u)\le1+(1+\delta)Nu+D .
$$
The asserted comparison follows since $N b_{j-1}\ge a$ and $1/a+2\delta+(1+2D)/(N b_{j-1})\le16\delta$.

The good-past event and survival to $j$ may be dependent. Both precede the independent draw $U_j$, giving the valid recursion
$$
S_{j-1}\le(1-r_j)S_j+r_j p_j.
\tag{7}
$$
By (4), for $k\le l\le N$,
$$
\prod_{j=k+1}^l(1-r_j)
\le16(k/l)^2 \exp\left(64\sum_{j=2}^N (j/N)^{1/4}/j\right)
\le16 e^{256}(k/l)^2 .
$$
Here $1-b_{j-1}\ge1/2$ and $b_{j-1}\le2/j$. Unrolling (7) proves $S_k\le K_S(k/N)^2$, since
$$
\sum_{j=2}^N (N/(j-1))^2 r_j p_j
\le128\sum_{j=2}^N a_j^{5/2}e^{-3\sqrt{a_j}/2}/j
$$
is bounded uniformly. For example group $2^d\le a_j<2^{d+1}$, $d\ge0$, where the sum of $1/j$ is at most $2$; the series of majorants $2\cdot2^{5(d+1)/2}\exp(-3\cdot2^{d/2}/2)$ has an effectively bounded geometric tail.

Now put $x=Nu\ge96$. Apply (6) to the past at stage $j\ge2$ with $\delta=1/4,D=x/16$. On the good event
$$
I_j(u)\ge3x/4-D,\qquad C_j(u)\le4+(5/2)a_j+D
$$
by (5). Thus if $x\ge16a_j$ the rule cannot stop on this draw except on bad pasts of probability at most $256e^{-x/256}$. For $96\le z\le N$, stopping at $x>z$ either requires reaching a stage with $j<16N/z$, or is covered by these exceptions. Their **total** probability is at most $\int_z^\infty256e^{-x/256}\,dx$, since at every stage the fresh $x$ has density $1/N$. Together with the survival bound this gives (2)'s upper score tail, enlarging the constant for $1\le z<96$.

For rank, split according to $W>z/2$. At any fresh score $x$ the unconditional rank given just this score has law $1+\mathrm{Bin}(N-1,x/N)$. Summing over all possible draws and using exponential tilt $1/2$ gives
$$
\mathbb P(R>z)\le\mathbb P(W>z/2)
 +\int_0^{z/2}e^{1/2-z/2+(e^{1/2}-1)x}\,dx
\le\mathbb P(W>z/2)+(z/2)e^{1/2-z/8}
$$
for $1\le z\le N$. Both second moments are therefore $O(\log(2N))$.

## 3. Lower survival by conditioning on independent truncations

Here it is important to keep the leading constant $2$ in the deterministic thresholds. Set
$$
A=4\,000\,000,\quad k_0=4(A+2),\quad
s_j=\frac{2+A(j/N)^{1/4}}{j} .
$$
Take $k_0\le k\le N$ and condition on $E_k=\{U_j\ge s_j\text{ for every }j>k\}$. The past draws at those stages remain independent uniforms on $[s_j,1]$, with $s_j\le1/4$. For each $j\ge k$,
$$
\sum_{r>j}s_r\le2\log a_j+4A(1-a_j^{-1/4})
\tag{8}
$$
by integral comparison. Moreover $\sum_{r>k}s_r^2\le(A+2)^2/k$. Consequently
$$
\mathbb P(E_k)\ge e^{-6A}(k/N)^2,
$$
using $\log(1-s)\ge-s-s^2$ for $0\le s\le1/2$.

We show with conditional probability at least $1/2$ that the optimizer rejects every one of these draws. Use scales $d=(21/20)^l$ for integers $l\ge0$, and $J_d=\lfloor N/d\rfloor$. For each scale with $J_d>k$, apply (6) under the conditional law both to all $N$ draws and to the prefix $r>J_d$, using
$$
\delta=d^{-1/4}/100,\qquad D=A d^{3/4}/100 .
$$
The sum of failure probabilities is at most
$$
320000\sum_{l\ge0} \sqrt d\,e^{-100\sqrt d}<1/2
$$
(the consecutive ratio is less than $1/10$). Thus both bounds hold simultaneously for all these scales with probability at least $1/2$; no union over $N$ stages was used.

Fix $j>k$, put $a=a_j$, and choose $d\le a<(21/20)d$. Then $j\le J_d$, $J_d-j\le j/20$. The all-draw upper bound and prefix lower bound give, on this event, for every $v$,
$$
h_j(v)\le (1+\delta) Nv+D,\qquad
h_j(v)\ge (N-J_d)v-\sum_{r>j}s_r-\delta Nv-D .
$$
For the latter, each truncated uniform has probability at least $v-s_r$ to be at most $v$. Since the current draw is at least $s_j$, we obtain
$$
\begin{aligned}
I_j(U_j)&\ge 2a+A a^{3/4}
 -(J_d-j)s_j-\sum_{r>j}s_r-\delta N s_j-D,\\
C_j(U_j)&\le4+2a+2\delta a+D .
\end{aligned}
$$
In units of $a^{3/4}$, the losses to subtract from $A$ in the first-minus-second difference are bounded by
$$
(2+A)/20+1+(27/64)A+0.011(A+2)+0.02 A+4+0.022.
$$
Indeed $2\log a\le a^{3/4}$ and $4(1-a^{-1/4})/a^{3/4}\le27/64$ by maximizing $4y^3(1-y)$ for $y=a^{-1/4}$; also $\delta\le0.011 a^{-1/4}$. The displayed sum is less than $A$. Rejection follows at every such stage, proving $S_k\ge(e^{-6A}/2)(k/N)^2$ for $k\ge k_0$.

For a score lower bound choose $k=\lfloor N/(8z)\rfloor$ with $1\le z\le N/(16k_0)$. Survival to $k$ uses just the earlier draws. With independent probability at least $1-kz/N\ge7/8$, all $k$ remaining scores exceed $z/N$. This gives the stated $c z^{-2}$ bound, with $c_0=1/(16k_0)$. Integrating gives $\mathbb E W^2\gtrsim\log N$. The same follows for $R$ since the chance **any** draw of scaled score $x>z$ has rank below $z/2$ is at most
$$
\int_z^N e^{z/4-1/2-(1-e^{-1/2})(1-1/N)x}\,dx
=O(e^{-c' z})
$$
for $N\ge4$, by exponential tilt $-1/2$.

For $k<k_0$, take $N\ge100 k_0$ and require that the initial $N-k_0$ draws have count at $3/4$ at least $0.65N$ and that $\sum_{r>k_0}(1-U_r)\le0.55N$. The unconditional failure probability is exponentially small in $N$ by Hoeffding, so for sufficiently large $N$ this good-prefix event intersects survival to $k_0$ with probability at least half the lower bound above. At any of the last $k_0$ stages with at least two draws left, stopping on $u\ge3/4$ then costs at least $0.65N$, while rejecting and taking the next draw costs at most $k_0+\sum_{r>k_0}(1-U_r)\le0.56N$. Forcing the next $k_0-1$ draws above $3/4$ costs only a factor $4^{-(k_0-1)}$. This proves the claimed order down to $k=1$. The finitely many remaining horizons also admit an effective uniform constant: for $j\ge2$ the immediate cost exceeds the next-draw cost by at least $j/2-N(1-u)$, since the latter cost is $1+(j-2)/2+(1-u)+\sum_{r>j}(1-U_r)$ and the sum is at most $h_j(u)+(N-j)(1-u)$. Thus every $u>1-1/(4N)$ is rejected.


## 4. Block minima give a lower bound on $V_{2n}-V_n$

Take $N=2n$ and split the sequence into consecutive pairs. A player with $n$ draws can simulate the $N$-optimizer as follows. View each fresh uniform as the distribution-function transform of the minimum of a pair of independent uniforms. Generate the larger member conditionally (uniform between that minimum and $1$), and a fair order, using independent auxiliary randomness. Simulate both decisions in the pair, choosing this minimum if the $N$-rule selects in the pair. This is feasible online for the $n$-draw player. Randomization cannot lower the optimum, since the auxiliary randomness may be fixed in advance and then averaged.

Let $D$ be the selected rank in the $N$-sample minus the rank of the selected pair minimum among the $n$ minima. Among all original scores at most the selected one, each represented pair contributes only one minimum, and some such minima may be larger than the selected minimum. Therefore $D\ge0$, and whenever $W>z$,
$$
D\ge J_z:=\#\{\text{pairs with both scores at most }z/N\}.
$$
Unconditionally $J_z$ is binomial with mean $z^2/(2N)$. No independence from selection is necessary:
$$
\mathbb P(D\ge z^2/(4N))
\ge c z^{-2}-\exp(-z^2/(16N))\ge (c/2)z^{-2}
$$
for $N^{3/5}\le z\le N^{9/10}$ and all sufficiently large $N$, by (2) and the binomial lower-tail inequality. Integrating the tail in the variable $t=z^2/(4N)$ gives
$$
V_N-V_n\ge\mathbb E D\gtrsim (\log N)/N.
$$

## 5. An online lift gives the matching upper bound

Conversely let an optimal $n$-rule operate on the transformed pair minima
$$
u=F(y)=1-(1-y)^2,\qquad y=\min(Y_1,Y_2).
$$
At the beginning of a pair the virtual history consists of the previous transformed minima, with count function $h$; let $k$ be the number of pairs remaining, and $t$ the current virtual stopping threshold. In the actual $2n$ game, stop on the **first** member of this pair at most $p=1-\sqrt{1-t}$, if any. If neither qualifies, the pair minimum can now be computed and the virtual history updated. Thus the live pairs coincide exactly with the virtual live stages. The lift does not require recalling a passed observation.

Condition on the virtual past at a live pair. When $t>0$, conditional on selecting in the pair, the actual selected raw score $y'$ is uniform on $[0,p]$ and the selection probability is $t$. Write $u'=F(y')$. The unnormalized selection density in this variable is
$$
\frac{t}{2p(1-y')}\mathbf 1_{[0,t]}(u')
\le \frac{1}{1-u'}\mathbf 1_{[0,t]}(u').
$$
Given each previous minimum $v$, the other raw score is independent uniform on $[v,1]$; survival depends only on minima. That other score beats $y'$ with probability at most $y'$ if $v\le y'$, and otherwise not at all. The other member of the current pair contributes at most $y'$ in expectation (if already passed it exceeds $p$, otherwise it is fresh). The future $2(k-1)$ draws contribute $2(k-1)y'\le(k-1)(1+y')u'$. Including the selection itself gives conditional expected rank at most
$$
(1+y')\big[1+h(u')+(k-1)u'\big].
$$
When $t\le1/2$, the density-times-cost multiplier over the virtual conditional risk is at most $(1+u')/(1-u')\le1+4u'$. If $t=0$ neither rule stops. Summing over the virtual live stages with $t\le1/2$, the contribution is bounded by
$$
V_n+4\mathbb E[U_\tau R_\tau]
\le V_n+ (4/n)\sqrt{\mathbb E W^2\,\mathbb E R^2},
$$
where the expectations now refer to the $n$-rule. This uses the conditional risk $1+h(u)+(k-1)u$ of that rule given its current score at a live stage.

At any live history with $t>1/2$ the conditional probability of virtual selection on a score at least $1/4$ is at least $1/4$. Those selection events are disjoint across stages, so the sum of probabilities of live large-threshold histories is at most $4\mathbb P(U_\tau\ge1/4)=O(n^{-2})$. Charging the full possible rank $2n$ there adds only $O(1/n)$. By (2), this proves $V_{2n}-V_n=O(\log(2n)/n)$.

For completeness $V_n$ is nondecreasing. To simulate an $(n+1)$-rule with $n$ draws, sample the maximum independently with distribution function $x^{n+1}$ on $[0,1]$, give it an independent uniform position, and scale the $n$ real scores by this maximum in the other positions. This has the correct joint law. Follow any selected real draw; if the maximum is selected, take the next real draw. If the maximum was placed last, stop at latest on the last real draw instead. In all cases the real rank is no worse. Thus $V=\lim V_n$ exists by boundedness, and telescoping along $n,2n,4n,\ldots$ proves (1).

## 6. Consequences for effective approximation

Only upper bounds are needed for computation. To make the constants in the $O$ estimates constructive, one can take $K_S$ from (7) as $16e^{256}(1+128\cdot\mathrm{series})$, using the dyadic majorant series immediately after (7). Take
$$
K=96^2+256 K_S+65536\cdot512^2,\qquad
K_R=4K+e^{1/2}24^3 .
$$
Then the bounds for $W$ and $R$ above are at most $K/z^2$ and $K_R/z^2$ for all $z\ge1$, respectively, by maximizing the exponential remainders. Their second moments are at most $1+2K\log N$ and $1+2K_R\log N$. Hence one may bound $V_{2n}-V_n$ from above by
$$
\frac{4(1+(K+K_R)\log n)+128 K}{n},
$$
also for $n<4$ by the large constant. Summing this bound on the dyadic sequence gives an explicit upper modulus for $V-V_n$.

Use the notation and algorithm of [the finite-memory proof](MEMORY.md). In its inequality (4) the last expectation is at most $2K/B$, by integration of (2). Take $B$ a sufficiently large power of $4$, $\eta=8\lceil\sqrt{\log_2 B}\rceil/\sqrt B$, $h=B^{-3}$, $\rho=B^{-2}$. Then $\eta\le1/2$, $\Delta\le B^{-2}$, and the algorithm's expected rank exceeds $V_n$ by at most
$$
4 B^{-2}+4K\eta/B=O(B^{-3/2}\sqrt{\log B}).
$$
Taking the first sufficiently large such $B$ making this explicit bound at most $\varepsilon$ proves the improved history count. The table value $\widehat F_n$ at the initial state also satisfies
$$
V_n-\Delta\le\widehat F_n
\le V_n+\Delta+Bh/2+\rho+4K\eta/B
$$
by the same two comparisons. This gives certified enclosures of $V$ to any requested accuracy by taking a sufficiently large horizon and then a sufficiently fine table. The constants above are intentionally loose.
