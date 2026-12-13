# The leading correction for Robbins' optimal expected rank

*Research draft, 13 December 2026. Proposed proof, pending independent review.*

This note builds on [the quadratic-tail and sharp-order proof](TAILS.md), with the same notation. It does not use a Poisson limit. In particular there is no assumption of convergence or uniqueness of optimal policies in a limiting filtration.

**Theorem.** There is a positive finite constant $c$ such that
$$
\lim_{\substack{k\to\infty\\ N/k\to\infty}} (N/k)^2 S_k=c,\qquad
V_{2n}-V_n\sim \frac{c\log n}{n},\qquad
V-V_n\sim\frac{2c\log n}{n}.
\tag{1}
$$
The first limit is over arbitrary simultaneous rates. The survival prefactor specifies the constant without giving a numerical estimate. In particular (1) is not a claim about a difference of consecutive horizons.

We write $S_{N,k}$ when both indices are needed. All thresholds below are the original finite-horizon Bellman thresholds, computed assuming independent fresh uniforms. The policy can be evaluated on any vector of observations; in a **modified experiment** we replace up to two designated observations by fixed scores. This is only a way to evaluate integrals involving the original policy, not a change to its optimization problem. Fix the same Bellman version of the policy at every history. Ignore ties on null sets when integrating.

## 1. Stability at a fixed fraction of the horizon

Use $T_j$ for the current threshold and $B_j=C_j(0)$ for the hypothetical continuation cost after rejecting zero. For $j\ge2$,
$$
T_j\le B_j/(j-1),\qquad
B_j\le 4+\sum_{r>j} g_j(U_r),\qquad
g_j(v)=\mathbb P(Y_{j-1}\ge v),
\tag{2}
$$
where $Y_{j-1}$ is the score obtained by the Moser rule on fresh future draws. This follows from the immediate cost, monotonicity of the continuation cost, and (5) of the companion. For each fixed integer $p\ge1$ we have $\mathbb E B_j^p\le C_p a_j^p$ even in a modified experiment. Indeed the sum has at most two fixed terms, and the remaining summands are independent in $[0,1]$ with total mean at most $N b_{j-1}\le2a_j$. Expand the $p$th power and group the indices by their equality pattern.

For a rule of excess risk $D$ over $V_N$, its probability of making any different decision from the optimizer while both are live and $j\ge\beta N$ is
$$
O_\beta(\sqrt D),\qquad 0<\beta<1
\tag{3}
$$
for $N\ge2/\beta$. Indeed the expected sum over live decisions of the local Bellman regrets is $D$, by telescoping conditional continuation values. A first disagreement with $|I_j-C_j|>\gamma$ therefore costs probability at most $D/\gamma$. Given the past, the remaining possible disagreement scores occupy an interval of length at most $2\gamma/(j-1)$ because $I_j-C_j$ grows at least that fast in slope. Sum over the indicated stages and take $\gamma=\sqrt D$ (or pass to zero).

We claim
$$
s(\beta)=\lim_{N\to\infty} S_{N,\lfloor\beta N\rfloor}
\quad\text{exists for every fixed }0<\beta<1.
\tag{4}
$$
To compare horizons $n$ and $mn$ for arbitrary integer $m\ge1$, use blocks of $m$ scores, and the optimal $n$-rule on the uniform transformed block minima $u=F(y)=1-(1-y)^m$. At a live block with virtual threshold $t\le1/2$, accept the first member at most $p=F^{-1}(t)$, rejecting the entire block if there is none. For $t>1/2$, switch to the Moser rule over all remaining raw observations, including this block. As in §5 of the companion, the probability of ever switching is at most $4\mathbb P(U_\tau\ge1/4)=O(n^{-2})$ in the virtual game. Until then the live block boundaries coincide exactly with the virtual process.

Here are uniform risk estimates for this lift. At a small positive threshold the unnormalized density of the transformed accepted value on $[0,t]$ is
$$
\frac{t}{mp(1-y)^{m-1}}\le\frac1{1-u},\qquad y=F^{-1}(u).
$$
Given previous block minima, all other observations in a block are uniform above its minimum, in random order. The expected number below $y$ in a previous block is at most $1+my$ if the minimum is at most $y$, and zero otherwise. The other members of the current block contribute at most $my$; each future block contributes $my$. Since $my\le-\log(1-u)\le u(1+2u)$ for $u\le1/2$, the expected raw rank for this accepted value is at most $(1+2u)$ times the virtual conditional risk. Thus the excess charged on small-threshold blocks is at most $6\mathbb E[U_\tau R_\tau]=O(\log(2n)/n)$ by the second moment bounds. A zero threshold never selects. With $k$ blocks left, switching costs at most $3+(n-k)(1+m b_{mk})\le 3+3n$ conditionally on the previous minima. It adds $O(1/n)$ in total. The lift consequently has excess over $V_{mn}$ at most $O(\log(2n)/n)$, since $V_{mn}\ge V_n$.

Using (3) at fraction $\beta/2$ compares the lift to the $mn$-optimizer up to the boundary with $m\lfloor\beta n\rfloor$ draws remaining. Replacing this boundary by $\lfloor\beta mn\rfloor$ changes optimal survival by $O_\beta(1/n)$: there are at most $m$ intervening stages and by (2) each has unconditional stopping probability $O_\beta(1/(mn))$. Hence
$$
|S_{mn,\lfloor\beta mn\rfloor}-S_{n,\lfloor\beta n\rfloor}|
=O_\beta\big(\sqrt{\log(2n)/n}\big),
$$
uniformly in $m$. Comparing two horizons to their common multiple proves (4).

## 2. Two fixed early observations

Fix $0<\alpha<1$. Suppose the at most two modified positions have indices $j\ge\alpha N$, and the replacement scores are at least $M/N$, where $M\to\infty$ and $M=o(N)$. For every fixed $0<\beta<\alpha$,
$$
S^{\rm mod}_{N,\lfloor\beta N\rfloor}-S_{N,\lfloor\beta N\rfloor}\longrightarrow0
\tag{5}
$$
uniformly over those choices. Couple using the same draws at every unmodified position. We bound the chance of a first discrepancy while $j>\lfloor\beta N\rfloor$.

The original draws at the modified positions are below $M/N$ with total probability at most $2M/N$, which we discard. At a modified position, original acceptance has probability $O_\beta(1/N)$ by (2); acceptance of the fixed large score implies $B_j\ge(j-1)M/N$, and has probability $O_\beta(M^{-2})$ by (2). At an unmodified position, acceptance of a fresh score above $M/N$ in either experiment has probability at most
$$
\mathbb E\left[\frac{B_j}{j-1}\mathbf 1_{\{B_j\ge(j-1)M/N\}}\right]
=O_\beta(1/(NM)).
$$

On a common fresh score $u<M/N$ the immediate costs agree whenever all differing **past** coordinates are at least $M/N$. To bound the continuation discrepancy, evaluate an optimizing future policy for one history at the other, replaying it with its own past. Its costs differ by at most two, and only if its future selected score is at least $M/N$. In this comparison the future used by the Bellman equation is always iid uniform. With failure probability at most $e^{-c_\beta M}$ it contains at least $\beta M/4$ scores below $M/N$, by the binomial bound for $j-1$ draws. Thus the conditional probability of such a high selection for the optimizing future policy is at most
$$
e^{-c_\beta M}+4B_j/(\beta M),
$$
by its expected conditional rank bound $C_j(u)\le B_j$. Applying both comparisons gives a bound for the absolute continuation difference uniform in $u$, namely twice the preceding expression with the sum of the two $B_j$'s replacing $B_j$. It depends only on the past, with expectation $O_\beta(1/M)$. A discrepant decision on a low score requires the original $|I_j-C_j|$ to be at most this bound. Its conditional interval length is at most twice the bound divided by $j-1$, as in (3). The sum of the resulting probabilities is $O_\beta(1/M)$. Together with the discarded probabilities this proves (5). In particular we have not conditioned any fresh draw on a future survival event.

## 3. Late survival and the constant $c$

Write $a=a_j=N/j$. In either experiment the empirical past count, except on a bad-past event of probability at most $C e^{-c_1\sqrt a}$ with absolute constants, satisfies
$$
|h_j(v)-(N-j)v|\le a^{-1/4}Nv+8a^{3/4}
\quad(0\le v\le1).
\tag{6}
$$
Apply (6) of the companion with $\delta=a^{-1/4},D=6a^{3/4}$ to the unmodified coordinates and allow two extra units for the others. On the good event, for $a$ sufficiently large and $j\ge2$,
$$
T_j=b_{j-1}\big(1+O(a^{-1/4})\big).
\tag{7}
$$
For the lower comparison any future selection pays at least the past contribution, so $C_j(u)\ge(1-1/a-a^{-1/4})N b_{j-1}-8a^{3/4}$; the upper comparison is $C_j(u)\le4+(1+a^{-1/4})N b_{j-1}+8a^{3/4}$ from (2) and the good count bound. Compare to $I_j(u)$, which differs from $Nu$ by at most $1+a^{-1/4}Nu+8a^{3/4}$, and use $N b_{j-1}\ge a$. These estimates are uniform in the current score.

At every unmodified stage in this range, independence of that draw from the past gives
$$
\left|S_{N,j-1}-(1-b_{j-1})S_{N,j}\right|
\le C\frac{a^{-1/4}}{j} S_{N,j}
+\frac{C}{j}e^{-c_2\sqrt a},
\tag{8}
$$
using the relevant survival probabilities in each experiment. Indeed on a bad past use Cauchy–Schwarz and (2) to bound $\mathbb E[(T_j+b_{j-1})\mathbf 1_{\rm bad}]$; the extra polynomial in $a$ is absorbed in the exponential.

From the reciprocal Moser recurrence
$$
b_r^{-1}-b_{r-1}^{-1}=\frac1{2(1-b_{r-1}/2)}
$$
and (3) of the companion, $b_{j-1}=2/j+O(\log(2j)/j^2)$. Thus for $L_j=(N/j)^2S_{N,j}$, (8) gives
$$
|L_{j-1}-L_j|
\le C(1+L_j)\left(\frac{(j/N)^{1/4}}j+\frac{\log(2j)}{j^2}\right),
\tag{9}
$$
since $a^2e^{-c_2\sqrt a}=O(a^{-1/4})$. Over $k<j\le l$ the sum of parentheses is $O((l/N)^{1/4}+\log(2k)/k)$. Multiplying the upper bounds for $(1+L_{j-1})/(1+L_j)$ and summing (9), if there are no modified positions in this interval and $l/N$ is sufficiently small, we obtain
$$
|L_k-L_l|\le C(1+L_l)\big((l/N)^{1/4}+\log(2k)/k\big).
\tag{10}
$$

Take first $l=\lfloor\beta N\rfloor$ for small fixed $\beta$. By (4), $L_l$ tends to $\beta^{-2}s(\beta)$, bounded above and bounded away from zero uniformly in $\beta$ by the companion. Comparing two fixed small fractions in (10) shows that $c=\lim_{\beta\downarrow0}\beta^{-2}s(\beta)$ exists in $(0,\infty)$. Applying (10) once more proves the first assertion of (1). By (5) the very same limit holds uniformly with the two early modifications specified in §2: first take $\beta<\alpha$ fixed, then let $\beta$ decrease. In particular, if $k,N/k\to\infty$, requiring also the good-past event at $k$ changes the survival probability by $o((k/N)^2)$, even after these two fixed replacements.

## 4. Upper coefficient from the online pair lift

Use the always-first-qualifying pair lift of §5 of the companion, including for large thresholds. At a live virtual stage $j$ in the $n$-game write $t=T_j$, $p=1-\sqrt{1-t}$, and for $0\le u\le t$ write $y=y(u)=1-\sqrt{1-u}$. Let the previous transformed minima be $v_i$, with count function $h$. Set $I(u)=1+h(u)+(j-1)u$. For $t>0$ the difference in the two conditional contributions at this stage is
$$
D_j=\int_0^t\big\{(g(u)-1)I(u)+g(u)E(u)\big\}\,du ,
\tag{11}
$$
where
$$
g(u)=\frac{2-p}{2(1-y)},\qquad
E(u)=\sum_{v_i\le u}\frac{y-y(v_i)}{1-y(v_i)}
+\frac{y}{2-p}+(j-1)y^2 .
$$
Here $D_j=0$ at $t=0$. Indeed the first-qualified actual score has transformed selection density $g$ on this interval. Each qualifying previous pair minimum contributes another point with the indicated conditional probability. In the current pair the probability the first member was selected given the accepted raw value is $1/(2-p)$, in which case the second is fresh. Finally $2y-u=y^2$ accounts for the two future observations per virtual draw. The probabilities of being live agree exactly, so the lifted excess over $V_n$ is the sum of the expectations of $D_j$ times the live indicators.

In this section put $a=n/j$. We evaluate the stages with $j,a\to\infty$; all little-oh errors here are uniform in that simultaneous limit. On the good past (6), by (7),
$$
t=(2+o(1))/j,\qquad
\sup_{0\le u\le t}|h(u)-nu|=o(a),\qquad I(u)=nu+o(a).
$$
Uniformly over the integration range,
$$
g(u)-1=u/2-t/4+O(j^{-2}),\qquad E(u)=nu^2/4+o(a/j).
$$
For the latter, each summand is $(u-v_i)/2+O(j^{-2})$, so their sum is $\tfrac12\int_0^u h(v)\,dv+O(a/j^2)$; the other two terms total $O(1/j)=o(a/j)$. Consequently
$$
D_j=\int_0^t n\left(u^2/4+u(u/2-t/4)\right)\,du+o(a/j^2)
=\frac{nt^3}{8}+o(n/j^3)=(1+o(1))\frac{n}{j^3}.
\tag{12}
$$
By §3, multiplying by live good-history probability gives $(c+o(1))/(nj)$.

For clarity, the following bounds justify summing without any uniform integrability assumption on selected second moments.

* At $t>1/2$ the total contribution to an upper bound is $O(1/n)$ by the large-threshold estimate of the companion: sum the probabilities of live such histories and charge $2n$.
* For $t\le1/2$, $j\ge2$, (11) gives $|D_j|\le C t\int_0^t I(u)\,du\le C B_j^3/j^2$. Indeed $|g-1|=O(t)$ and $E=O(t I)$, while $I\le B_j$ almost everywhere on the acceptance interval and (2) applies. On bad pasts the expectation is therefore at most $C a^3 e^{-c_3\sqrt a}/j^2$ by (2), (6), and Cauchy–Schwarz. This is $o(1/(nj))$ as $a\to\infty$.
* For fixed $J$, stages $j\le J$ together cost at most $2n S_{n,J}=O_J(1/n)$ in the lifted game. Stages $j>n/J$ with small thresholds contribute $O_J(1/n)$ to the excess by the preceding $B_j^3$ bound without the bad-event restriction.

Given any precision take $J$ sufficiently large and sum the middle estimates over $J<j\le n/J$, using $\sum 1/j=\log n+O_J(1)$ there. This yields
$$
\limsup_{n\to\infty}\frac{n(V_{2n}-V_n)}{\log n}\le c.
\tag{13}
$$

## 5. Lower coefficient from the rank lost in a pair

Take $N=2n$ and the actual $N$-optimizer. Group observations in pairs $(U_{2j},U_{2j-1})$, $j=n,\ldots,1$. Simulating it in the $n$-game by choosing the minimum of the selected pair, as in §4 of the companion, loses rank $D$ with $V_{2n}-V_n\ge\mathbb E D$. For a realized selected score $u$ and selected pair minimum $v$, the exact decomposition is
$$
D=\#\{\text{pairs with both members}\le u\}
+\#\{\text{pair minima in }(v,u]\}.
\tag{14}
$$
Indeed counting minima at most $u$ instead of all raw scores at most $u$ loses the first term, and moving the cutoff down to $v$ loses the second. Both terms are nonnegative.

Fix a middle pair $j$, meaning $j\to\infty$, $a=n/j\to\infty$. We give lower bounds for the expected contributions to (14) from selection in this pair. Fix also $0<\delta<1$. By (7), at either stage $l=2j,2j-1$ the original policy accepts all scores up to $(1-\delta)/j$ on the good past (6), for all sufficiently large $j,a$.

### 5.1. Duplicates in earlier pairs

Fix $0<\alpha<1$ and consider each of the earlier pairs with both indices at least $\alpha N$. There are $(1-\alpha)n+O(1)$ such pairs once $a$ is sufficiently large. Integrate their two raw values $x_1,x_2$ and the current value $u$ at stage $l$ over
$$
0\le u\le (1-\delta)/j,\qquad \sqrt a/N\le x_1,x_2\le u
$$
(with empty ranges giving zero). These three variables have joint density one. Conditional on $x_1,x_2$, the probability of being live with a good past at stage $l$ is $(c+o(1))(j/n)^2$ by the modification result of §3 with $M=\sqrt a$. The estimate is uniform over all these values and pair locations. The current score is still independent of the past. Thus the optimizer selects here and this earlier pair contributes one duplicate on the event in question. The integration volume is
$$
\frac13\left((1-\delta)/j-\sqrt a/N\right)_+^3
=\frac{(1-\delta)^3+o(1)}{3j^3}.
$$
Summing over the earlier pairs and over the two disjoint selection stages yields a lower bound for the duplicate contribution at pair $j$ of
$$
\frac{(2c/3)(1-\alpha)(1-\delta)^3+o(1)}{nj}.
\tag{15}
$$
This is where unconditional concentration of the total number of duplicates alone would be insufficient: even rare individual duplicate events are charged.

### 5.2. A smaller second member after selection of the first

Use only selection on the first member, at stage $2j$. Let $H(u)$ count the earlier raw pair minima not exceeding $u$. Applying the companion's empirical estimate to their independent uniform transforms $F(v)=2v-v^2$ gives, outside a past event of probability $O(e^{-c_4\sqrt a})$,
$$
H(u)=(n-j)F(u)+O(a^{3/4})=Nu+o(a)
\qquad(0\le u\le1/j).
$$
For the first equality use $\delta'=a^{-1/4}$, $D'=6a^{3/4}$ and $nF(u)\le2a$. Requiring this estimate along with being live and having a good past at stage $2j$ thus still gives probability $(c+o(1))(j/n)^2$.

On those histories, integrate the first score $u$ from $0$ to $(1-\delta)/j$. It is accepted. The second member is fresh uniform, so each earlier minimum $w\le u$ lies in the interval of the second term of (14) with probability $w$. The sum of these probabilities is
$$
\sum_{w\le u} w=uH(u)-\int_0^u H(v)\,dv
=Nu^2/2+o(a/j)
$$
uniformly on the interval. Integrating in $u$ and multiplying by the live good-history probability now yields at least
$$
\frac{(c/3)(1-\delta)^3+o(1)}{nj}
\tag{16}
$$
from this second contribution. The two terms in (14) are exactly additive, not a union bound.

Sum (15)–(16) over $J<j\le n/J$, choosing $J$ sufficiently large for the uniform errors, and discard all other nonnegative terms. Sending the errors, $\alpha$ and $\delta$ to zero gives the matching lower bound in (13). Finally
$$
V-V_n=\sum_{i\ge0}(V_{2^{i+1}n}-V_{2^i n})
\sim\frac c n\sum_{i\ge0}2^{-i}\log(2^i n)
\sim\frac{2c\log n}{n}.
$$
The relative error in the dyadic increment asymptotic is uniformly small for all arguments at least $n$ as $n\to\infty$. This proves (1).
