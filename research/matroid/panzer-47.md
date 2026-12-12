# The Speyer polynomial for three hubs and an independent set

**Proposed proof of [Panzer, Conjecture 4.7](https://arxiv.org/abs/2506.18788v1), p. 38.** For $s=0,1$, join an independent set of $n$ labelled vertices to three hubs, and include all three edges between hubs if $s=1$, none if $s=0$. Denote the cycle matroid by $M_{s,n}$. For every $n\ge3$,

$$
g_{M_{s,n}}(t)
=t(2+t+nt(1+t))(2+t)^{n-1}-3(1-s)t(1+t)^{n+1}.
$$

Panzer predicted both formulas and reported computations through $n=60$. The [earlier packet](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md) treats the coefficient of $(1+t)^2$ in $g/t$. Here the derivation works with the whole polynomial.

## 1. A recurrence from violated cyclic flats

Use $a=1+t$, $B=(1-z)^{-1}$ and $T=(1+tz)B=1+a(z+z^2+\cdots)$. For a nonempty cyclic flat $F$, write $r_F$ for rank, $\ell_F=|F|-r_F$ for nullity. Recursively define

$$
W_F=B T^{r_F-1}-\sum_{\varnothing\ne A\subsetneq F}L_A T^{r_F-r_A},
\qquad L_F=[z^{<\ell_F}]W_F,\qquad H_F=W_F-L_F, \tag{1}
$$

where the sum uses only cyclic flats and the bracket retains exactly the indicated powers. For a connected loopless and coloopless matroid with nonempty ground set $E$,

$$
g_M(t)/t=[z^{\ell_E-1}]L_E. \tag{2}
$$

Indeed, [Panzer, Theorem 3.5 and (3.5)–(3.7)](https://arxiv.org/abs/2506.18788v1), using [Ferroni, Theorem 3.4 and Corollary 5.3](https://arxiv.org/abs/2311.01397), decomposes $g_M/t$ over chains of cyclic flats containing both endpoints. For a fixed chain the paths start at $(1,1)$ and end at $(\ell_E,r_E)$, with east and north steps of weight one and northeast steps of weight $t$. The initial forced diagonal accounts for the removed factor $t$. At each proper nonempty chain flat $A$, the path must **leave row $r_A$** by a north or northeast step from a column strictly greater than $\ell_A$. These tests suffice since columns never decrease between consecutive test rows and the Schubert boundary there is vertical at the preceding nullity.

Track column minus one by $z$. Reaching the point of departure in row one contributes $B$ for the initial east steps. From one departure point to the next, the rising step and then the string of east steps contribute $T$. In the final row the point of departure simply means the endpoint after the last string of east steps.

Expand the indicator of passing all tests as the product of one minus each failure indicator. For any prescribed subchain of failures, the sum of chain coefficients over all refinements is one by the defining recursion for $\lambda$ immediately after Panzer's Theorem 3.5. Thus each chain of $k$ marked failures has weight $(-1)^k$, including the empty chain. Group by the last marked failure $A$. The preceding marked failures give $W_A$, failure at $A$ retains powers strictly below $\ell_A$, and the suffix to row $r_F$ contributes $T^{r_F-r_A}$. This proves (1) for the signed prefix enumeration and then (2).

## 2. Two kinds of flats

In a complete multipartite graph as above a flat is the union of the induced subgraphs on its connected components. A cyclic flat has no bridges, so each nontrivial component needs at least two hubs. Thus there is at most one such component. The possible nonempty cyclic flats are exactly the following, with $i$ independent vertices chosen freely.

| Hubs included | Minimum $i$ | Rank | Nullity |
|---|---:|---:|---:|
| A specified pair | $m=2-s$ | $i+1$ | $i-1+s$ |
| All three | $k=2(1-s)$ | $i+2$ | $2i+3s-2$ |

For the first row the graph consists of parallel paths of length two, with a direct edge when $s=1$. At least two paths, counting that edge, are necessary and sufficient. For the second row, two independent vertices give cycles through every spoke, while with hub edges even one independent vertex suffices and the hubs alone form a triangle. Without hub edges one independent vertex gives a tree.

Let $P,Q$ be the exponential generating functions in $x$ for $L_F$ in the first and second rows, respectively, with one specified hub pair for $P$. Thus the coefficient of $x^i/i!$ is the value for a fixed choice of $i$ vertices, and terms below the minima are zero. Define $P_H,Q_H$ similarly using $H_F$. Put $E_j(u)=\sum_{d\ge j}u^d/d!$. Equation (1), now including $L_F$ in the subtracted sum to obtain $H_F$, gives

$$
P_H=B E_m(xT)-e^{xT}P,\qquad
Q_H=BT E_k(xT)-e^{xT}(Q+3TP). \tag{3}
$$

The binomial coefficients in these products count subsets of the chosen independent vertices. The extra $T$ for a pair inside a triple is the extra rank difference. No terms are missing below the second minimum since $m\ge k$.

## 3. Separating the powers of $z$

All calculations use formal series in $x$ with coefficients Laurent series in $z$ bounded below separately at each $x$-degree. Write $[<0]$ for projection onto strictly negative powers of $z$.

In the first equation of (3), substitute $x/z$ for $x$, multiply by $z^{1-s}e^{-x(T-1)/z}$ and take $[<0]$. The scaled $P_H$ has only nonnegative powers by the first nullity in the table. The scaled $P$ has only negative powers, which stay negative after multiplication by $e^{x/z}$. Also $z^{1-s}B$ times each omitted term of $E_m(xT/z)$ has only nonnegative powers because $m-1=1-s$. Consequently

$$
z^{1-s}e^{x/z}P(x/z,z)=[<0]\,z^{1-s}B e^{x/z}.
$$

Reading coefficients gives

$$
e^xP(x,z)=\sum_{i\ge m}\frac{x^i}{i!}\sum_{j=0}^{i-m}z^j
=B\big(E_m(x)-z^{s-1} E_m(xz)\big). \tag{4}
$$

For the second equation put $V=z^{-2}+az^{-1}$, the negative part of $T/z^2$. Substitute $u=x/z^2$ for the first argument, multiply by $z^{2-3s}e^{-x(T/z^2-V)}$ and extract $[z^{-1}]$. Again the $Q_H$ term disappears. In the $Q$ term the scaled $Q$ has strictly negative powers so only the constant term of $e^{xV}$ contributes to this extraction. For $s=0$ the two missing terms $1+uT$ of $E_k(uT)$ are killed by the prefactor $z^2$ and extraction. For $s=1$ there are no missing terms. With (2), we have for $n\ge3$

$$
\frac{g_{M_{s,n}}(t)}t
=n![x^nz^{-1}]z^{2-3s}T e^{xV}\big(B-3P(u,z)\big). \tag{5}
$$

By (4), the expression after the extraction operator is $z^{2-3s}TB e^{ax/z}$ times

$$
\begin{cases}
-2 e^{x/z^2}+3e^{x/z},&s=1,\\
-2 e^{x/z^2}+3z^{-1}e^{x/z}+3(1-z^{-1}),&s=0 .
\end{cases}
$$

For clarity, the second line uses $E_2(u)=e^u-1-u$, with the linear terms cancelling.

## 4. The last coefficient

Write $b=1+a$. We have $[z^j]TB=1+aj$ for $j\ge0$. Every monomial of $x$-degree $n$ in the exponentials including $e^{ax/z}$ has $z$-degree at most $-n$, so the affine formula applies in (5) for $n\ge3$. For a term $z^d TB e^{x(c/z^2+h/z)}$ with $d\le2$, binomial expansion gives

$$
n![x^nz^{-1}]z^d TB e^{x(c/z^2+h/z)}
=(1-a(1+d))(c+h)^n+an(2c+h)(c+h)^{n-1}.
$$

The first exponential has $(d,c,h)=(2-3s,1,a)$ and multiplier $-2$. The second has $(d,c,h)=(1-2s,0,b)$ and multiplier $3$. Their sum is $b^n+an(a-1)b^{n-1}$. When $s=0$ the remaining terms have $d=2,1$, $(c,h)=(0,a)$ and multipliers $3,-3$, hence add $-3a^{n+1}$. Multiplication by $t$ proves the formulas. $\square$

**Another consequence.** In the hub-edge case $s=1$ the proof works also for $n=2$. The matroid is connected, both flat types still have the indicated minima, and the two exponents $d$ in the last extraction are both $-1$, so only nonnegative indices of $TB$ are needed. Take $n=j+1$ for any $j\ge1$. The factor multiplying $(2+t)^j$ evaluates to $-4n$ at $t=-2$. This gives exactly the order $j$ predicted in [Panzer, Conjecture 4.12](https://arxiv.org/abs/2506.18788v1) for his parameters $r=1,s=j$.

The proof requires no finite verification. The companion [check](check_panzer.py) evaluates the original chain formula on small graphs using their edge sets.

## Provenance and scope

Panzer, §4.2 and footnote 7, already describes the cyclic flats of $K_{3,n}$ by type and size. More generally, [Eberhardt, Corollary 3.3](https://arxiv.org/abs/2609.20903v1), gives a Schubert expansion from grouped cyclic-flat incidence data. The proposed contribution here is the signed count by last violated flat and the two Laurent-series projections that evaluate the resulting sums for all $n$. The [earlier packet](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md) uses the same two graph families and a different two-moment calculation.

A 12 December 2026 search of arXiv for Speyer's polynomial and matroids, and of [OpenAlex citations to Panzer](https://api.openalex.org/works?filter=cites:W6910597100), found no previous proof of these two identities. This search is incomplete and carries no claim of priority. Conjecture 4.8 on complete graphs remains outside the proof.

Run `python3 check_panzer.py` in this directory to reproduce the nine checks for $3\le n\le6$ and $(s,n)=(1,2)$. For each graph the script obtains the cyclic flats from vertex partitions and cut sizes. It evaluates Panzer's chain weights by Möbius inversion and the Schubert terms by row transitions at more integer arguments than the degree bound. All nine comparisons passed.
