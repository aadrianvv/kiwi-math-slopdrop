# Removing the loss in the forest lower bound

This is a replacement for the split and iteration in §§1–4 of [forest.md](../walks/forest.md). Keep the rows of independent trees, $Y_{ij}$, and the concatenation there. We obtain the same conclusion with $M=(\log w)^{3/2}$ up to absolute constants, so that
$$
 \Pr(L_n\ge c\sqrt n(\log n)^{3/2})\ge p>0
$$
for weakly increasing subsequences of the simple symmetric walk. The key is to earn gains at many scales within one split.

## Nested queries

At density $D=m/w$ sufficiently large put $k$ the least power of two at least $D^{2/5}$, assume $k\mid w$, and put $a=w/k$. Fix a small absolute $\epsilon>0$ and let $\delta=\epsilon D^{-1/3}$. Construct a random piecewise linear survival profile $r$ on $[0,1]$, starting with $r(x)=1-x$. In order of decreasing lengths $u=16^{-j}$ with $j\ge0$ and $\delta u\ge100/k$, use each of the $1/u$ grid intervals of length $u$, denoted by $I$. There are $h\asymp\log D$ rounds. Query the band
$$
 i/k\text{ in the middle half of }I,\qquad
 |j'-mr(i/k)|\le m\delta u/10
$$
of tree indices $(i,j')$. Let $Q_I$ be the sum of their $Y$'s. Add to $r$ on $I$ the triangular tent of height $\delta u$ at its midpoint, zero at the ends, with positive sign when $Q_I>0$ and negative sign otherwise.

The derivative always differs from $-1$ by at most $2\delta h=o(1)$, and
$$
 \int_0^1 |r'(x)+1|^2\,dx=4\delta^2 h
$$
by orthogonality of dyadic tent derivatives. Band indices are positive and $\le 2m$ because the profile vanishes at 1 and has slope close to $-1$. After any query every later profile differs from its pre-query value throughout this middle half by at least $(1/2-1/15)\delta u$ in the chosen direction. This proves pairwise disjointness of all queries, as subsequent widths are at most $u/16$. Each query therefore sees fresh independent variables.

Write $r_i=r(i/k)$ for the final profile. As in [forest.md](../walks/forest.md) use
$$
 q_i=r_i/r_{i-1},\quad N_1=m,\quad b_i=\lfloor q_iN_i\rfloor,\quad
 m_i=N_i-b_i,\quad N_{i+1}=\sum_{j'\le b_i} Z_{ij'} .
$$
Declare failure and return zero counts if some $|N_i-mr_{i-1}|>m/(100k)$. On success positive bands lie wholly in $j'\le b_i$, negative bands wholly in $j'>N_i$, since $|r_i-r_{i-1}|\le 2/k$. Consequently, conditional on the queries and successful counts, all allocated forests are fresh and independent. For a fixed transcript the queried indices, reserved indices and counts are specified, and the event realizing it depends only on the first two index sets.

## Estimates

For every fixed possible profile the proof of (5) in [forest.md](../walks/forest.md) gives, for $t\ge 2k$, a bound
$$
 2k\exp[-c\min(t^2/(wm),t/a)]
$$
on the probability of first exceeding $t$ in absolute error, for $t\le m/(100k)$. Indeed stop when the error exceeds $t$, and use the same moment generating function with parameter $c'\min(t/(wm),1/a)$ on each deterministic weighted sum. There are at most $\exp(Ck\delta)$ profiles. Since $D/k^2\gg k\delta+\log D$, failure has probability at most $D^{-20}$. For the second moment we need the sharper individual error bound. Write $T=k\delta+\log D$. For a fixed profile stopped at the error test, the stochastic error at position $i$ is a sum of stopped row fluctuations with deterministic coefficients $r_{i-1}/r_j$, $j<i$, plus rounding errors bounded by $k$. The squared coefficients sum to at most $C(k-i+1)$ since $r_j\asymp(k-j)/k$. The same exponential bound thus holds for that sum with $wm$ replaced by $ma(k-i+1)$ and no restriction on $t$. Integrating after the union bound gives
$$
 \mathbb E[\mathbf1_{\rm success}|N_i-mr_{i-1}|^2]
 \le C[k^2+ma(k-i+1)T+a^2T^2].
$$
For $X=m_U/a$ at a uniform independent index $U$, on success $D/2\le X\le2D$. As $1-q_i\le C/(k-i+1)$, the orthogonality identity and the last bound give
$$
 \mathbb E(X-D)^2
 \le C\big[D^2\delta^2 h+1+k^2+DT\log k+T^2+D^{-18}\big]
 \le C\epsilon^2 D^{4/3} h
$$
for all sufficiently large $D$ after fixing $\epsilon$. Here $ma/(ka^2)=D$.

For the gain condition on all queried variables. All others are still independent with their original laws. Simulate the recursion with the chosen profile, stopping at first failure of the error test. In the sum of reserved $Y$'s use only unqueried terms from rows reached before stopping and then add $\sum_I(Q_I)_+$ in full. This modified sum agrees on success with $\sum_i m_i-m$. Its unqueried part has conditional mean zero and second moment at most $4wm$ by row predictability. Each queried band has $\asymp km\delta u^2$ indices, at least $a$ for large $D$. The second and fourth moment argument in [forest.md](../walks/forest.md) gives
$$
 \mathbb E(Q_I)_+\asymp\|Q_I\|_2\asymp u\sqrt{wm\delta}
$$
also conditionally on earlier queries. Thus the positive parts have total mean $\gtrsim h\sqrt{wm\delta}$ and sum of norms $O(h\sqrt{wm\delta})$. By Cauchy–Schwarz the failure loss including the initial $m$ is negligible. Hence
$$
 \mathbb E(X-D)\ge c\sqrt{\epsilon}\,D^{1/3}h .
$$
Taylor expansion as in (6) of [forest.md](../walks/forest.md), choosing $\epsilon$ small then $d$ large, now yields for $D\ge d$
$$
 \mathbb E X^{2/3}\ge D^{2/3}+c_1\log k,\qquad
 \mathbb E[1/\max(d,X)]\le1/D .
$$

## Iteration

Begin with $m=\lceil4d\rceil w$ and $w$ a large power of two. Freeze nodes with $D<d$, $D\ge M=(\log w)^{3/2}$ or remaining width at most $\sqrt w$. Every active split is legal since $k=O((\log w)^{3/5})$. Follow a uniform generation to its terminal node. The same inverse supermartingale bounds the chance of a lower freeze by $1/4$. If an upper freeze has probability at least $1/4$, terminal mean density is $\ge M/4$. Otherwise with probability at least $1/2$ the accumulated $\sum\log k$ is at least $(\log w)/2$. Summing the drift over the bounded number of steps and applying Jensen gives mean terminal density $\gtrsim M$ again. The deterministic cap is $2M$. Section 5 of [forest.md](../walks/forest.md) now proves the claim without any loss.

The terminal spreading and sampling in [continuous.md](../walks/continuous.md) apply unchanged with $w$ the largest power of two at most $\eta\sqrt n/(\log n)^{3/4}$, giving $\Pr(L_n\ge c\sqrt n(\log n)^{3/4})\ge p$ there. The finite lattice support transfer in [P5a](../../p5a-centered-walks.md) likewise gives the exact-order lower bound.
