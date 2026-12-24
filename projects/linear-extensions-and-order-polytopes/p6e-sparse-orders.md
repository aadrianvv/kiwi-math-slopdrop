# Extremal linear extensions with few incomparable or comparable pairs

Let $P$ be an $n$-element poset. Write $e(P)$ for its number of linear extensions. Consider either of the following optimization problems, writing $G$ for the graph whose edges are counted and $\ell=|E(G)|$.

* Maximize $F(P)=e(P)$ when $G$ is the incomparability graph.
* Maximize $F(P)=n!/e(P)$ when $G$ is the comparability graph.

These are a regime of [Fishburn and Trotter's 1992 maximization problem](https://doi.org/10.1016/0012-365X(92)90036-F) and its opposite extremum. Put
$$
 d=\lfloor 1+2\ell/n\rfloor,\quad h(a)=\log(a!)/a,\quad
 L(n,\ell)=nh(d)+(2\ell-(d-1)n)(h(d+1)-h(d)).
$$

**Theorem.** In both problems every optimizer has at most $10^9 d^6$ vertices outside complete components of $G$ of sizes $d,d+1$. This gives an exact finite formula and all optimizers by enumeration on at most $10^9 d^6$ points independently of $n$. In particular the description is uniform for $\ell=O(n)$ and gives a vanishing exceptional proportion whenever $\ell=o(n^{7/6})$.

For fixed $d$ away from the endpoints, specifically as $2\ell-(d-1)n$ and $dn-2\ell$ both tend to infinity, the exact optimum is eventually
$$
       \exp(L(n,\ell))\,C_{d,\;(\ell-dn)\bmod\binom{d+1}2}.
$$
The positive computable constants may depend on the choice of problem, and are one exactly in the zero residue class. The finite formula below includes the endpoints too.

## A bounded loss from rounding

Write $q_i=1+\deg_G(i)$. We use the [degree inequalities](p6d-degree-bounds.md) giving
$$
 \log F(P)\le\sum_i h(q_i)\le L(n,\ell).                              \tag{1}
$$
In the second inequality use the straight line $H$ through $(d,h(d)),(d+1,h(d+1))$, extended to every positive argument. By strict discrete concavity it dominates $h$ at all integers. The first inequality will also follow from the quantitative arguments below.

A complete component of size $j$ contributes the factor $j!$ to $F$. Indeed in the first problem distinct components are in ordinal sum, since outside vertices have uniform orientation toward any incomparable pair by transitivity, and hence toward a whole component. In the second problem the components are in disjoint union and the interleaving factors cancel. Thus $F$ is multiplicative over components in both cases.

Take $A=dn-2\ell$, $B=2\ell-(d-1)n$, so $A+B=n$. Use $\lfloor A/d\rfloor$ complete components of order $d$ and $\lfloor B/(d+1)\rfloor$ of order $d+1$. If no vertices remain we have equality. Otherwise release one component if needed so that $d+1\le t\le 2d+1$ vertices remain. This is possible since $n\ge d$ with $n=d$ already covered by equality. Their required edge count $\ell_0$ lies between $(d-1)t/2$ and $dt/2$, and the target log factor on them is at most $t\log(d+1)$.

Partition these $t$ vertices into at most three blocks of size at most $d$. In the first problem start with successive antichains on these blocks, in the second with disjoint chains. Each has at most $(d-1)t/2$ edges of the relevant kind. Raise this number to $\ell_0\le\binom t2$ one by one, never decreasing $F$. For incomparabilities remove a cover. For comparisons choose a minimal element $x$ among those with an incomparable partner and a maximal $y$ among those incomparable to $x$. Every strict predecessor of $x$ is below $y$ and every strict successor of $y$ above $x$, so adding only $x<y$ is valid. Initially $F$ is the product of the block factorials, at least $t!/3^t$. Using $\log(t!)\ge t\log t-t$, the loss is at most $t(1+\log3)<7d$. Hence every optimizer satisfies
$$
 \sum_i (H(q_i)-h(q_i)) + \left(\sum_i h(q_i)-\log F(P)\right)\le 7d. \tag{2}
$$

For $a\ge2$ write $g(a)=h(a)-h(a-1)$ and $b(a)=g(a)-1/a$. We use
$$
 g(a)-g(a+1)\ge 1/(4a^2),\qquad b(a+1)-b(a)\ge1/(4a^3).               \tag{3}
$$
Indeed $ag(a)$ is the average of $j\log(1+1/j)$ for $1\le j<a$, increasing summands between $\log2$ and $1$. Thus the first difference is at least $(2\log 2-1)/(a(a+1))\ge1/(4a^2)$. Also $-ab(a)$ is a decreasing positive average at least $(1-\log 2)/(a-1)$, yielding the second bound.

Set $D=2(d+1)$. By (3), each integer $q\notin\{d,d+1\}$ has $H(q)-h(q)\ge1/(4(d+1)^2)$, and for $q>D$ the gap is at least $q/(8(d+1)^2)$ by summing successive differences. Thus at most $112d^3$ vertices have the wrong degree, and the set $U$ of high vertices with $q_i>D$ has
$$
          \sum_{i\in U} q_i\le224d^3.                                \tag{4}
$$
Call other vertices low. Write $p$ for the size of any vertex-disjoint collection of induced three-vertex paths in $G$ on low vertices, and $\mathcal D=\sum_i h(q_i)-\log F(P)$.

## Local loss for the maximum

Take $G$ to be the incomparability graph. For every $i$ let $I_i$ be the rank interval from one plus its predecessor count to $n$ minus its successor count, of length $q_i$. Expose a uniform linear extension $\pi$ (mapping elements to ranks) in a uniformly random independent order of the rows. The entropy chain rule gives $\log e(P)$ as the sum of expected conditional entropies, each at most the expected logarithm of the number of unexposed columns in $I_i$. Given $\pi$, this number is uniform on $1,\ldots,q_i$ by relative order among the occupants of $I_i$, proving (1).

Call a low row $i$ defective in $\pi$ if it admits the rank of a distinct comparable element $j$. For any defective row with some low witness $j$, choose one deterministically given $\pi$. Require the rows occupying $I_i\cup I_j$ to end, in their relative exposure order, with $i,j$ in that order. This event has probability at least $1/(4D^2)$. At row $i$ exactly two columns of $I_i$ remain, but only one is usable in any completion of the exposed ranks. Indeed the choice of $\pi(j)$ for $i$ would force $j$ to take $\pi(i)$ if possible, reversing a comparable pair. Hence the conditional entropy gap equals $\log2$. A high witness $j$ can account for at most $2D$ defective low rows since $|\pi(i)-\pi(j)|<D$.

Every specified induced path $i,j,k$ has probability at least $1/2$ of containing a defective row. Otherwise stated, extensions with all three rows nondefective inject into extensions with a defect there. In such an extension every one of the three intervals contains the ranks of precisely the row itself and its incomparable partners by cardinality. Swap the ranks of $i,j$. Both rows retain ranks in their intervals and neither crosses a comparable element, so the extension remains valid. Now $k$ admits the rank of the comparable $i$, and the swap is injective. Summing over the disjoint paths and using the entropy gap yields
$$
       p\le 4D|U|+8D^2\mathcal D/\log 2.                              \tag{5}
$$

## Local loss for the minimum

Now let $G$ be the comparability graph. For every $P$ with a specified packing of $p$ induced three-vertex paths having $q_i\le D$ on their vertices, we show
$$
         \mathcal D\ge p/(8D^3).                                      \tag{6}
$$
This strengthens the first inequality of (1). Induct by summing extensions according to their first (minimal) element $i$. With $I$ the minima, dividing by $n!\exp(-\sum_j h(q_j))$ gives
$$
 e^{\mathcal D(P)}
 =\frac1n\sum_{i\in I} A_i e^{\mathcal D(P-i)},\qquad
 A_i=\exp\left(h(q_i)+\sum_{j>_P i}g(q_j)\right).
$$
For each nonminimal $j$ write $Q_j=\sum_{i\in I:i<_P j}q_i$. Then $Q_j\ge q_j$, since the principal upper sets of these minima cover $j$ and all elements comparable to it. For each such incidence we have
$$
 g(q_j)-g(q_i)\ge g(Q_j)-g(q_i)\ge 1/Q_j-1/q_i.
$$
If $Q_j>q_i$ the second step gains at least $1/(4q_i^3)$ by (3), and if $Q_j=q_i>q_j$ the first gains at least that much.

Using $h(a)+(a-1)g(a)=\log a$ and $\exp x\ge 1+x$ gives
$$
 A_i\ge q_i\left(1+\sum_{j>_P i}(g(q_j)-g(q_i))\right)
 \ge B_i:=1+\sum_{j>_P i}q_i/Q_j .
$$
For isolates $A_i=B_i=1$. If $i$ belongs to the packing then some successor must give a gain. Otherwise $Q_j=q_i=q_j$ for every successor. Every such $j$ would have $i$ as its only minimal predecessor, so the upper set of $i$ would form a whole component. Each element in it would be comparable to every other by the common degree count, contrary to membership in an induced path. Thus $A_i\ge B_i+1/(4q_i^2)\ge B_i\exp(1/(8D^3))$ for a packed minimum, since $B_i\le q_i\le D$. Deleting $i$ costs at most one path if packed and none otherwise, without raising degrees. Apply induction and $\sum_{i\in I} B_i=n$ to obtain (6), starting with the empty order.

## Classification and periodicity

For an optimizer, (2), (4), (5) and (6) give $p\le 5000d^4$ in either problem. Take a maximal packing and delete its vertices together with $U$. The remaining graph is a union of cliques, since any connected nonclique has an induced three-vertex path. Each clique has at most $D$ vertices. Those touching the deletion set by an edge have at most $D(224d^3+3Dp)$ vertices altogether. All others are whole components, and at most $112d^3$ of their vertices have the wrong degree. Adding the deleted vertices gives fewer than $10^9d^6$ exceptions as claimed.

Enumerate orders $J$ on $t\le\min(n,10^9d^6)$ vertices without complete components of the two allowed sizes, including the empty order. Let $r$ be the number of counted pairs in $J$. Keep it when
$$
 x=\frac{d(n-t)-2(\ell-r)}d,\qquad
 y=\frac{2(\ell-r)-(d-1)(n-t)}{d+1}                                  \tag{7}
$$
are nonnegative integers. The exact optimum is
$$
    \max_J F(J)(d!)^x((d+1)!)^y.
$$
All optimizers arise by adjoining the corresponding complete components to a maximizing $J$, in arbitrary component order for the first problem and by disjoint union for the second. This follows by the classification and multiplicativity, and (7) uniquely accounts for the required vertices and edges.

For fixed $d$ and $A,B\to\infty$ the nonnegativity tests disappear simultaneously on the finite list. Integrality in (7) is equivalent to
$$
          \ell-dn\equiv r-dt\pmod{\binom{d+1}2}.
$$
Indeed when $\ell-r=d(n-t)$ both fractions are integers, and changing the difference $\ell-r$ preserves integrality exactly when twice the change is divisible by both $d$ and $d+1$. The candidate's normalized value is $F(J)\exp(-L(t,r))$, using the same fixed $d$ for this linear form. The maximum over that residue class is the stated constant. Every residue occurs with arbitrarily large $A,B$ by varying $\ell$ over an interval of fixed length about $(2d-1)n/4$. The zero residue attains one using the empty order. Conversely equality in (1) requires only degrees $d-1,d$ and no induced path on three vertices by the two local loss arguments with $D$ larger than all degrees. Thus equality requires complete components of the allowed sizes, forcing the zero residue. $\square$

See the [source notes and limitations](supporting/extensions/component-prior.md).
