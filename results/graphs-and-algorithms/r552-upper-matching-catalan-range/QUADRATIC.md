# A quadratic order threshold by exposing imbalanced blocks

**Quantitative upgrade.** This improves the [cubic threshold](CUBIC.md) and uses that note's low-activity discrepancy and analytic argument. The finite conjecture in the remaining range is not claimed.

Let $G$ be simple $d$-regular on $n=2M=2qd$ vertices, $d\ge2$, and write $P$ for its matching generating polynomial and $Q=B_d^q$ for the matching generating polynomial of $q$ disjoint copies of $K_{d,d}$.

**Theorem.** There are absolute constants $C,C'>0$ such that
\[
 [z^k]P\le [z^k]Q
 \quad\text{for all integers }0\le k\le M-C\log^4(2+d^2/n),
\]
and for **every** $0\le k\le M$ when $n\ge C'd^2$. In the asserted ranges, equality at $k\ge4$ holds only for the block union; the lower sizes are as in the initial-range proof. In particular the order cutoff here is quadratic rather than an unspecified function of $d$, as in [Davies, Jenssen and Perkins, Theorem 3](https://arxiv.org/pdf/2004.06695#page=2).

As before let $r$ be the number of vertices outside exact $K_{d,d}$ components, and $D(x)=\log Q(x)-\log P(x)$. We may assume $r>0$. The new ingredient is the following estimate. For every fixed $L\ge1$ there is $c_L>0$ such that, for $U\ge1$,
\[
 D(x)\ge \min\left\{L,\frac{c_L r}{d^2 U^{27}}\right\}
 \qquad\left(x\ge\max\left\{\frac1{6d},\frac{2d}U\right\}\right).
 \tag{1}
\]

## 1. Identify almost complete blocks

Recall $W$ from (4) of the cubic note and let $T$ denote the number of triangles of $G$. Its low-activity argument gives, for $x\ge1/(6d)$,
\[
 D(x)\gg (W+dT)/d^4,\qquad D(x)\gg r/d^3.
 \tag{2}
\]
Put $\epsilon=1/32$. Call two disjoint $d$-sets $A,B$ a clean block if at most $\epsilon d$ of the $d^2$ possible edges between them are missing. Edges within either part or from the block to other vertices are allowed. A vertex of the block incident to no missing cross-part edge is called ideal: its full neighborhood is the opposite part by regularity. At most $2\epsilon d$ vertices per clean block are not ideal.

Distinct clean blocks are vertex-disjoint, identifying a block with its part swap. Indeed suppose $A\cap A'$ is nonempty for two blocks $(A,B)$ and $(A',B')$. A common vertex has at least $(1-\epsilon)d$ neighbors in each opposite part, so $|B\cap B'|\ge(1-2\epsilon)d$, and then $|A\cap A'|\ge(1-2\epsilon)d$ as well. If $b\in B\setminus B'$, it has at least $(1-3\epsilon)d$ neighbors in $A\cap A'$. These are incidences from $A'$ to outside $B'$, whose total number is at most $\epsilon d$. Thus $B=B'$ and likewise $A=A'$.

All but $O((W+dT)/d^2)$ vertices lie in clean blocks. To see this, for $a\in V(G)$ put $j_w=|N(a)\cap N(w)|$ and
\[
 R_a=\sum_w j_w(d-j_w).
\]
This counts quadruples $b,a,v,w$ with $v\in N(a)\cap N(w)$ and $b\in N(a)\setminus N(w)$. Those forming induced four-vertex paths contribute to $W$ with multiplicity at most two, as in the cubic note. Any remaining quadruple has $a\sim w$ (including the possibility $b=w$) or $b\sim v$, so is counted by an oriented triangle and at most $d$ choices of the remaining vertex. In particular $\sum_a R_a\le2W+12dT$.

Except for the asserted number of vertices, $R_a\le\epsilon d^2/2$ and $a$ is in fewer than $d/2$ triangles. For such $a$ set $B=N(a)$ and $A=\{w:j_w>d/2\}$. We have
\[
 \sum_w |j_w-d\mathbf1_{\{w\in A\}}|\le2R_a/d\le\epsilon d.
\]
Since $\sum_w j_w=d^2$ and $|A|$ is integral, $|A|=d$. If a member $w$ of $A$ lay in $B$, the edge $aw$ would already lie in more than $d/2$ triangles. Thus $A,B$ are disjoint and form a clean block containing $a$.

Now assume $D(x)<L$, as otherwise (1) holds. If the vertices not in clean blocks number at least $r/2$, (2) gives $D(x)\gg r/d^2$, as desired. Otherwise there are at least $r/(4d)$ clean blocks which are not exact components. Call their number $b_*$. In each such block regularity gives an edge incident to a block vertex but not between the two parts. Fix one such edge $ay$ per block, with $a\in A$ after interchanging parts. Then $y\in A$ or $y\notin A\cup B$.

## 2. Small occupancy discrepancy controls vacancies

Choose $\lambda\in[d/U,2d/U]$ with
\[
 \delta=\lambda D'(\lambda)\le D(x)/\log2\le L/\log2.
\]
Such a choice exists by monotonicity and integration in log activity. Use the probability measure on matchings $J$ proportional to $\lambda^{|J|}$, with free graph $H$ and free degrees $r_v$.

For a nonincreasing test $h$ on $\{0,\ldots,d-1\}$ denote the local slack of the deletion comparison at $H$ by
\[
 \mathcal E_h(H)=
 \sum_{uv\in E(H)}(r_u-r_v)(h_{r_v-1}-h_{r_u-1})
 +\sum_{(u,v,w)}(h_{r_u-2}-h_{r_u-1}),
 \tag{3}
\]
where the second sum is over ordered triangles of $H$. This is exactly the slack in the two local steps of (3) of the initial-range proof, before summing over the smaller matchings. Every term is nonnegative. For the solution $h$ of the two systems in §2 of the transfer proof at activity $\lambda$, with $g_i=h_i-h_{i+1}$ and $c=d h_0$, the generating-function argument there gives
\[
 \delta=\frac{\lambda^2}{2(1+\lambda c)}\,\mathbb E\mathcal E_h(H).
 \tag{4}
\]

We need estimates when the degrees in (3) are bounded. The system for $h$ has positive entries in its solution and the diagonal in row $i$ is $d-i+\lambda i(i+1)$. Thus
\[
 h_i\ge\frac1{d-i+\lambda i(i+1)}\gg\frac1{d(i+1)^2}.
\]
The system for $g$ gives, in the same way,
\[
 g_i\gg \frac{1}{Ud(i+2)^4}\qquad(0\le i\le d-2),
\]
since its right side is $2\lambda h_{i+1}$ and its diagonal is at most a constant times $d(i+2)^2$. Also $1+\lambda c\le3d$: on one exact block, if $\nu$ is the mean number of vacancies on one side, equality in the occupancy relation gives $1+\lambda c=d/\nu$. The ratio of the one-vacancy to zero-vacancy probabilities is $d/\lambda\ge1/2$, so $\nu\ge1/3$. Consequently
\[
 \frac{\lambda^2 g_i}{2(1+\lambda c)}
 \gg\frac1{U^3(i+2)^4}.
 \tag{5}
\]

Let $I(H)$ count isolated free vertices. For $h^*(i)=\mathbf1_{\{i=0\}}$, the deletion sum gives the exact identity
\[
 d\,\mathbb E I(H)=\lambda\mathbb E\mathcal E_{h^*}(H).
\]
Indeed the right-hand comparison term $r(r-1)h^*(r-1)$ vanishes identically. Since $h-g_0 h^*$ is nonincreasing, (4)–(5) imply $\mathbb E I(H)\ll_L U^3$, using $\lambda/d\le2$.

For any fixed vertex $v$, the probability that it is free but not isolated in $H$ is at most $1/\lambda$: mark a free incident edge and insert it. The total probability of matchings covering $v$ is exactly $\lambda\mathbb E[\mathbf1_{\{v\text{ free}\}} r_v]$. Hence every specified set of at most $2d$ vertices contains $O_L(U^3)$ free vertices in expectation. There is an integer $K\ge1$, with $K\ll_L U^3$, such that for each chosen block and its edge $ay$, with probability at least $1/2$ the number of free vertices in each of $A\cup B,N(a),N(y)$ is at most $K$. This follows by the union bound and Markov's inequality, without any simultaneous event across blocks.

We may assume $d\ge16(K+4)$: if not, (2) already gives (1), after reducing $c_L$.

## 3. Exposing the imbalance

Fix one of the $b_*$ imperfect clean blocks. We compare weighted counts separately for this block. Begin with a matching satisfying the three bounds just obtained. If the counts of free vertices in $A$ and $B$ differ, leave it unchanged. If they are equal, perform one of the following operations:
* If a selected edge incident to $a$ or $y$ touches the block but does not go between $A$ and $B$, delete one such edge, using an arbitrary fixed priority.
* Otherwise remove the selected edges incident to $a,y$, if any, and insert $ay$.

The first operation changes the difference of free counts by one or two in absolute value. In the second operation $a$ was free or internally matched to $B$, so the difference (free in $A$ minus free in $B$) decreases by one from the change at $a$. The same happens at $y$ if $y\in A$. If $y$ is outside the block, its previous matching edge cannot touch the block, by the first case. Thus the resulting matching is unbalanced in all cases.

Its weight is at least $1/(2d)$ of the starting weight: the size changes by at most one, and $1\le\lambda\le2d$ under the present lower bound on $d$ (take $K\ge U$ in §2). The three free counts remain at most $K+4$. There are $O((K+4)^2)$ possible preimages of any result. For a deletion we need a free neighbor of $a$ or $y$; for the insertion remove $ay$ and restore at most one previous partner at each endpoint, using vertices free in the result. Include also the identity possibility. Therefore the event of an unbalanced block with at most $K+4$ free vertices in it has probability
\[
 \gg\frac1{d(K+4)^2}.
\]

Now delete a matched edge between two ideal vertices of this block. There are at least $d/2$ choices: of the $d$ vertices in $A$, exclude its at most $\epsilon d$ nonideal vertices, at most $K+4$ free vertices, and at most $\epsilon d$ matched to nonideal vertices in $B$. Each deletion has weight factor $1/\lambda\ge1/(2d)$. Its two endpoints become free, adjacent, and have distinct free degrees at most $K+5$: their neighborhoods are exactly the opposite parts, and both free counts have increased by one. For any output there are at most $(K+6)^2$ preimages with marked deleted edge, by choosing a pair of free vertices in the block. We conclude that with probability
\[
 \gg\frac1{d(K+6)^4}
\]
there is a free edge of this block whose endpoint degrees differ and are at most $K+5$.

By (3)–(5) each such edge supplies at least a constant times $1/(U^3(K+6)^4)$ to the local slack including its prefactor in (4). Distinct blocks charge distinct edges, even when the events overlap. Summing yields
\[
 \delta\gg\frac{b_*}{d U^3(K+6)^8}
 \gg_L\frac{r}{d^2 U^{27}}.
\]
Our choice of $\lambda$ now proves (1).

## 4. Consequences for coefficients

For $k>1+n/12$ and $0<s=M-k$, tilt $Q$ to have mean $k$. As before $x\ge1/(6d)$. On one block the mean vacancies are $\nu=s/q$, the vacancy count $J$ has variance at most $\nu$, and $x=(d-\nu)/\mathbb E J^2$ by §4 of the transfer proof. Therefore
\[
 x\ge d/(6(1+s)^2).
\]
Apply (1) with $U=12(1+s)^2$ and $L=1$. For $B=d^2/n$, $D_0=D(x)$ and $v=sr/n$ we obtain
\[
 v/D_0\ll (1+s)^{55}(1+B).
 \tag{6}
\]
If $r>n/2$ then also $1/D_0\ll (1+s)^{54}(1+B)$.

Now repeat §2 of the cubic note with $B=d^2/n$. The exceptional Taylor coefficients are bounded by $2v+v+D_0/\log2$ as before. By (6) the same truncation degree $J_0=\lceil C_1(\log(2+s)+\log(2+B))\rceil$ works with a larger absolute $C_1$. The normalized outer-arc error is now $O((1+s)^{55}(1+B)e^{-cV})$ in both cases $r>n/2$ and $r\le n/2$. The variance $V\ge s/18$ makes this error arbitrarily small compared to $V^{-1/2}$ for $s\ge C\log^4(2+B)$ with $C$ sufficiently large. The central relative error $O(J_0^2/\sqrt V+s^{-3})$ is also arbitrarily small there. This proves the first assertion, with smaller $k$ covered by the initial-range proof.

If $n\ge C'd^2$, the only remaining sizes have $0\le s\le S$ for an absolute $S$ independent of $C'\ge1$. For $s=0$ the perfect case follows by sending $x$ to infinity in (2). For $1\le s\le S$, increase $C'$ so $q\ge2s$, $x_*=M/(2s)\ge2d$, and apply §3 of the cubic note. With $L=2S+1$, (1) at $U=1$ gives
\[
 \frac{[z^k]P}{[z^k]Q}
 \le \exp(-D(x_*)+rs/M)
 \le \exp\left(-\min(L,c_L r/d^2)+rs/M\right)<1.
\]
Indeed $rs/M\le2S<L$, and $C'>2S/c_L$ suffices for the other comparison. This closes the all-size statement.
