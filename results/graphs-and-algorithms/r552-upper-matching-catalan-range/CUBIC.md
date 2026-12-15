# A cubic order threshold for the Upper Matching Conjecture

**Quantitative upgrade.** This uses the notation and lemmas of the [initial-range](PROOF.md) and [analytic-transfer](TRANSFER.md) proofs. The order threshold is quantitative in the degree. This is not a resolution for all finite graphs.

Let $d\ge2$ and $n=2M$ be divisible by $2d$. Let $G$ be any simple $d$-regular graph on $n$ vertices. As before write $P$ for its matching generating polynomial and $Q=B_d^{M/d}$ for that of the block union. For absolute constants $C,C'>0$,
\[
 [z^k]P\le [z^k]Q
 \quad\text{if}\quad
 0\le k\le M-C\log^4(2+d^3/n)
 \quad\text{or}\quad
 \big(n\ge C'd^3\ \text{and}\ 0\le k\le M\big).
 \tag{1}
\]
More explicitly, $n\ge C'd^3$ suffices for **all** sizes. In the asserted ranges, equality for $k\ge4$ is equivalent to $G$ being the block union. The low-degree cases are as in the initial-range proof. For $d=1$ all graphs are block unions.

[Davies, Jenssen and Perkins, Theorem 3](https://arxiv.org/pdf/2004.06695#page=2) prove the all-size conclusion for $n\ge N(d)$. The point here is an absolute cubic order threshold and a uniform estimate below that threshold. The perfect endpoint alone is classical. This note does not settle the whole intervening near-perfect regime for $n<C'd^3$.

## 1. A degree-explicit discrepancy at activity of order $1/d$

Write $r$ for the number of vertices of $G$ outside components isomorphic to $K_{d,d}$, and suppose $r>0$. We show for some absolute $\eta>0$ that
\[
 D(x):=\log Q(x)-\log P(x)\ \ge\ \eta r/d^3
 \qquad\left(x\ge\frac1{6d}\right).
 \tag{2}
\]
By the occupancy inequality in §2 of the transfer proof, $D$ is nonnegative and nondecreasing. Work first in $1/(12d)\le x\le1/(6d)$.

Let $J$ be a random matching weighted proportionally to $x^{|J|}$ and $H$ its free graph. Write $r_u$ for degrees in $H$, and $T(H)$ for its number of triangles. The tests of §2 of the transfer proof satisfy $3/4\le h_i\le1$ and $g_i=h_i-h_{i+1}\ge x/2$: apply the minimum and maximum arguments to the two displayed systems there, using $xd\le1/6$. Thus $c=d h_0\le d$. Retaining the slack of the two local comparisons in (3) of the initial-range proof gives
\[
 xD'(x)\ \ge\
 \frac{x^3}{4(1+cx)}\ \mathbb E
 \left[\sum_{uv\in E(H)}(r_u-r_v)^2+6T(H)\right].
 \tag{3}
\]
Indeed each oriented triangle in the free graph before adding an edge contributes at least $x/2$ to the first comparison, and each unoriented edge contributes at least $(x/2)(r_u-r_v)^2$ to the second. In the generating-function sum there is a further factor $x$ for the added edge. The resulting slack is $nc-2(1+xc)P'/P$ after division by $P(x)$, which equals $2(1+xc)D'(x)$.

For any graph of maximum degree at most $d$ in this measure, a specified set of $b$ vertices is free with probability at least $(1+dx)^{-b}$: successively delete these vertices and use $P_F/P_{F-v}\le1+dx$ by conditioning on the edge covering $v$. In particular $\mathbb E T(H)\ge T(G)/2$.

### An edge-toggle estimate

Fix an edge $uv$ of $G$ and condition on $u,v$ being free, leaving a matching on $F=G-\{u,v\}$. Set $\sigma_a=\mathbf1_{\{a\sim u\}}-\mathbf1_{\{a\sim v\}}$ for $a\in V(F)$ and $w_{ab}=\sigma_a+\sigma_b$ for $ab\in E(F)$. Regularity gives $\sum_a\sigma_a=0$. With $X_e=\mathbf1_{\{e\in J\}}$, one has
\[
 r_u-r_v=-Y,\qquad Y=\sum_{e\in E(F)} w_e X_e.
\]
Write $U_e$ for the indicator that both endpoints of $e$ are free in $F$, and $Z_e=X_e-xU_e$. For any function $f$ depending only on matching indicators other than $X_e$, $\mathbb E(Z_e f)=0$ by pairing a matching in which the endpoints are free with the same matching plus $e$. Also $\Pr(X_e=1)=x\Pr(U_e=1)\ge x/2$. Thus for $Z=\sum_e w_e Z_e$,
\[
 \mathbb E(YZ)=\sum_e w_e^2\Pr(X_e=1)\ge (x/2)\sum_e w_e^2.
\]
Distinct disjoint edges have $\mathbb E Z_e Z_f=0$ by the pairing. For distinct incident edges the absolute value is at most $x^2$, since simultaneous inclusion and each mixed inclusion/free event are impossible. The diagonal second moments are at most $x+x^2$. Each edge has at most $2(d-1)$ neighbors, so $2|w_e w_f|\le w_e^2+w_f^2$ gives
\[
 \mathbb E Z^2\le (x+(2d-1)x^2)\sum_e w_e^2\le 2x\sum_e w_e^2.
\]
By Cauchy–Schwarz, $\mathbb E Y^2\ge(x/8)\sum_e w_e^2$, also valid for the zero vector. Undo the conditioning, using $\Pr(u,v\text{ free})\ge1/2$, and sum over the original edges. We obtain
\[
 \mathbb E\sum_{uv\in E(H)}(r_u-r_v)^2\ge(x/16)W,
 \qquad W=\sum_{uv\in E(G)}\sum_{e\in E(G-\{u,v\})} w_e(uv)^2.
 \tag{4}
\]

### Counting witnesses

Every vertex $a$ outside block components either lies in a triangle or is internal to at least $d-1$ induced paths of length three of the form $b,a,v,w$. Indeed suppose $a$ is in no triangle. Some distance-two vertex $w$ must have $1\le j=|N(a)\cap N(w)|\le d-1$: if not, every distance-two vertex has neighborhood $N(a)$, and any neighbor of $a$ then has as neighborhood exactly $a$ together with all distance-two vertices. This gives a block component. For such $w$, choose $v\in N(a)\cap N(w)$ and $b\in N(a)\setminus N(w)$. These $j(d-j)\ge d-1$ paths are induced since $a$ is in no triangle. Each contributes one to $W$ at the pair of edges $vw,ba$. A pair of such edges with the first designated as the free edge can be counted for at most two choices of the internal vertex $a$ on the other edge; for fixed $a$, adjacency distinguishes $v$ from $w$. It follows that
\[
 r\le 3T(G)+2W/(d-1),\qquad dT(G)+W\ge dr/4.
\]
By (3)–(4), $xD'(x)\gg (dT(G)+W)/d^4\gg r/d^3$ on the chosen interval. Integration over a factor of two and monotonicity prove (2); the displayed bounds allow, for instance, $\eta=10^{-8}$.

## 2. Transfer using only the exceptional components

Let $1+n/12<k<M$, write $s=M-k$, and tilt at $x$ with $\mu_Q(x)=k$. As $\mu_Q(x)\le xnd/2$, $x\ge1/(6d)$. Put $V=V_Q(x)$ and $D_0=D(x)$. By the block variance estimate of §4 of the transfer proof and the Bernoulli interpretation,
\[
 s/18\le V\le s.
 \tag{5}
\]
Indeed $k/M>1/6$. In what follows, let $B=d^3/n$, and assume $s\ge C\log^4(2+B)$ for a sufficiently large absolute $C$.

Factor out the common block polynomial, writing $Q=Q_g Q_b$, $P=Q_g P_b$, with $Q_b=B_d^{r/(2d)}$. Put $m=r/2$. For the two exceptional tilted polynomials define their mean vacancies
\[
 v=m-\mu_{Q_b}(x)=sr/n,\qquad u=m-\mu_{P_b}(x).
\]
We have
\[
 u\le2v+D_0/\log 2,\qquad v/D_0\le s B/\eta.
 \tag{6}
\]
The second bound follows from (2). For the first, on $[x/2,x]$ the $P_b$ mean vacancies are at least $u$, and those of $Q_b$ at most $2v$, since each Bernoulli vacancy probability is of the form $1/(1+\lambda x)$. Integrate the difference of these two means in log fugacity, using $D(x/2)\ge0$.

We record the changes to the transfer proof, §3. Its central probability bound (5), the trivial comparison if $D_0>2\log V$, and the variance comparison $V_P(x)\ge V/2$ otherwise are unchanged. Assume henceforth $D_0\le2\log V$.

For $\mathcal D(w)=\log Q(x(1+w))-\log P(x(1+w))$, defined analytically near zero as there, all nonconstant Taylor coefficients are bounded by $u+v$. Indeed the common factors cancel. Pad both exceptional Bernoulli lists to length $m$ with zero parameters; in degree $j\ge1$, subtract the equal contributions of $m$ ones to the power sums and use $1-p^j\le j(1-p)$. By (6) the coefficients are therefore $O(D_0(1+sB))$. Choose an integer
\[
 J=\big\lceil C_1(\log(2+s)+\log(2+B))\big\rceil
\]
with $C_1$ a sufficiently large absolute constant. The tail after degree $J$ on $|w|\le1/2$ is at most $D_0 s^{-3}$. The Markov estimate (6) of the transfer proof follows with $s^{-3}$ replacing $n^{-3}$. Consequently the central Fourier arc contributes a relative error of order $J^2/\sqrt V+s^{-3}$ against the positive main term $(1-e^{-D_0})\Pr(X_Q=k)$. This can be made arbitrarily small by increasing $C$, by (5) and $s\ge C\log^4(2+B)$.

On the complementary arc $1/2\le|\theta|\le\pi$ we must retain the factor $1-e^{-D_0}$ even when $n$ is arbitrarily large in terms of $s$. Use the same notation $\phi_F$ for tilted characteristic functions as in the transfer proof.

* If $r>n/2$, then $D_0\ge\eta/(2B)$, so the earlier exponential estimate for $e^{-D_0}|\phi_Q-\phi_P|$, divided by $1-e^{-D_0}$, is $O((1+B)e^{-cV})$.
* If $r\le n/2$, then $V_{Q_g}(x)\ge V/2$, so $|\phi_{Q_g}|\le e^{-cV}$ on this arc. Each exceptional characteristic function differs from $e^{im\theta}$ by at most twice its mean vacancies, since a nonnegative integer has probability of being positive at most its mean. Consequently
\[
 \frac{e^{-D_0}|\phi_Q-\phi_P|}{1-e^{-D_0}}
 \le e^{-cV}\frac{2(u+v)}{D_0}
 \ll (1+sB)e^{-cV}.
\]
Both errors are arbitrarily small compared with $V^{-1/2}$ for sufficiently large $C$, by (5). Thus the same Fourier comparison gives strictness. Combining with the initial-range proof proves the first assertion of (1).

## 3. A reservoir of intact blocks for bounded vacancies

We now prove strict comparison when $n\ge C'd^3$ for all $k\ge4$. By §2 and the initial-range result it remains only to take $0\le s\le S$ for an absolute $S$, since $d^3/n\le1$. The perfect case follows from (2) by passage to the leading coefficient. Take $1\le s\le S$, increasing $C'$ so $q=M/d\ge2s$.

Write $L_d(y)=\sum_{j=0}^d\binom dj y^j/j!$. Reversing the block polynomial gives $y^d B_d(1/y)/d!=L_d(y)$. Put $b_i=[y^i]L_d(y)^q$ and $A(y)=y^m P_b(1/y)/(d!)^{m/d}$. For $1\le i\le s$, every monomial choice of total degree $i-1$ in the $q$ factors has at least $q-i+1$ unused factors in which we can add one unit with weight $d$. Each result has at most $i$ preimages, hence
\[
 b_{i-1}/b_i\le i/(d(q-i+1))\le 2s/M.
\]
Set $y_*=2s/M$. The coefficients of $L_d^{q-m/d}$ are bounded by the corresponding $b_i$, and the convolution therefore gives
\[
 \frac{[z^k]P}{[z^k]Q}
 =\frac{[y^s] A(y)L_d(y)^{q-m/d}}{b_s}
 \le\sum_{j=0}^s [y^j]A(y)\, y_*^j
 \le A(y_*).
\]
By (2) at $x=1/y_*\ge1/(6d)$ and $L_d(y)\le e^{dy}$ for $y\ge0$,
\[
 A(y_*)\le e^{-\eta r/d^3}L_d(y_*)^{m/d}
 \le\exp(-\eta r/d^3+rs/M)<1
\]
when $C'>2S/\eta$. This proves the asserted all-size comparison.
