# An edge-budget corollary, including equality

This is a consequence of the [residual-state proof](PROOF.md), not a separate conjecture. Write $I_G(z)=\sum_t i_t(G)z^t$, $u=1+z$, $B=2u^d-1$, and use the same envelope $H_m$ and coefficient order $\preceq$ as in the main proof. Graphs are simple. The bound $d\ge1$ is integral; vertices of degree zero are allowed.

## The exact regime

If $G$ has $n$ vertices, maximum degree at most $d$, and **at least $kd^2$ edges** for an integer $k\ge0$, then $n\ge2kd$ and
\[
 I_G(z)\preceq u^{n-2kd}B^k .
 \tag{A}
\]
Consequently $k$ copies of $K_{d,d}$ and $n-2kd$ isolates simultaneously maximize all coefficients, whether the edge constraint is equality or a lower bound.

For $0\le t\le n-kd$, equality in degree $t$ holds under the following conditions:
* $t\le1$: always;
* $t=2$: exactly when $e(G)=kd^2$;
* $t=3$: exactly when $e(G)=kd^2$, every nonisolated vertex has degree $d$, and $G$ is triangle-free;
* $t\ge4$: exactly for the displayed construction up to isomorphism.

## Arbitrary edge budgets

More generally choose **any** integer $0\le a\le \beta=\lfloor e(G)/d\rfloor$ and set $M=n-a$. If $M\ge d$ then
\[
 I_G(z)\preceq H_M(a).
 \tag{B}
\]
For $0<M<d$, use $1+(n/M)(u^M-1)$ instead. The empty graph on no vertices has polynomial one. One can take $a=\beta$ or minimize each coefficient over these bounds. No general sharpness is asserted for (B): with $n=6,d=2$ and $G=C_6$, $a=\beta=3$ yields a final short interval with $[z]H_3(3)=7$, even though $i_1=6$. The smaller budget $a=2$ gives $[z]H_4(2)=6$.

Indeed, the complement of an independent set covers all edges, so $\alpha(G)\le n-\lceil e(G)/d\rceil\le M$. At an independent exposure $S$, set
\[
 m=M-|S|,\qquad x=a-|N(S)|,\qquad R=V(G)\setminus(S\cup N(S)),\qquad r=|R|=m+x.
\]
Every edge outside $G[R]$ is incident with $N(S)$. Therefore
\[
 e(G[R])=dx+\eta(S),\qquad
 \eta(S)=e(G)-da+\sum_{w\in N(S)}(d-\deg_G w)+e(G[N(S)])\ge0.
 \tag{C}
\]
Since $2e(G[R])\le dr$, we have $x\le m$; the reverse bound $x\ge-m$ follows from $r\ge0$. The transition is exactly $(m,x)\mapsto(m-1,x-\ell_v)$ with $0\le\ell_v\le d$ as before. These are all hypotheses used in §§2–4 of the main proof. This proves (B) and the base-range version by (5); when $a=kd$ and $k\ge1$, the lattice value $H_{n-kd}(kd)$ gives (A). For $k=0$ use the trivial bound $u^n$.

## Proof of equality

The cases $t\le2$ are direct. For $k=0$ any edge destroys some set of each size $2\le t\le n$, so assume $k\ge1$. With $a=kd$, put $M=n-kd$. We will use that if $x\ge0$, $m\ge d$ and $\eta(S)>0$, then
\[
 [z^h]F_S<[z^h]H_m(x)\qquad (2\le h\le m).
 \tag{D}
\]
For $m>d$ this follows by retaining the excess mean $2\eta(S)/d$ in the chord bound (6). Necessarily $x<m$ by (C) and $2e(G[R])\le dr$. The derivative deficit dominates
\[
 \frac{2\eta(S)}d\big(H_{m-1}(x)-H_{m-1}(x-d)\big)
 \succeq\frac{2\eta(S)}d(u^{m-1}-u^{m-1-d}),
\]
since the smallest interpolation slope is $Q_{m-1,1}/d$. The last polynomial has positive coefficients in all degrees $1$ through $m-1$. For $m=d$ with $r>m$, the mean residual degree is strictly greater than $x$ by (C), making the last inequality in the proof of (5) strict whenever $h\ge2$. If $r=m=d$, the residual graph has an edge, so the trivial bound $u^d$ is strict in every such degree. This proves (D).

If $e(G)>kd^2$, apply (D) at the root. Suppose $e(G)=kd^2$ and a vertex $w$ has $0<\deg_G w<d$. Then $n>2kd$, so $M-1\ge d$. For any neighbor $v$ of $w$ the singleton exposure $S=\{v\}$ has $x=kd-\deg_G v\ge0$ and $\eta(S)>0$ by (C). Applying (D) to this child and summing over the root's children gives strictness for all $3\le t\le M$, by the one-step proof of the envelope bound.

In all other cases the nonisolated subgraph is $d$-regular on $2kd$ vertices. Apply the [regular-graph equality result](RIGIDITY.md) and multiply its coefficient deficit by $u^{n-2kd}$. A triangle gives strictness throughout $3\le t\le M$. A triangle-free graph not of the claimed form gives strictness throughout $4\le t\le M$: indeed if $kd<4$ then either $d=1$ or $k=1$, so the regular triangle-free part would already be the required union of complete bipartite graphs, by degree one or Mantel's equality case. This proves all equality claims.

## A sharp endpoint outside the square-divisibility regime

For every integer $a\ge d$ and $n\ge2a$, among graphs with $\Delta(G)\le d$ and $e(G)\ge da$, the exact maximum of $i_{n-a}$ is $2^{\lfloor a/d\rfloor}$. An independent set of size $n-a$ has a complementary vertex cover of size $a$. Covering at least $da$ edges forces equality, every cover vertex of degree $d$, and no edges within the cover. Thus each connected nontrivial component is bipartite, and the cover takes one bipartition class. An isolated vertex cannot be in the cover. There are at most two choices per component, with two possible only when both sides have all degrees $d$, costing at least $d$ cover vertices. This proves the bound. Write $a=kd+s$, $0\le s<d$. Take $k-1$ copies of $K_{d,d}$, a $d$-regular connected bipartite graph with $d+s$ vertices per side, and $n-2a$ isolates. The last nontrivial graph is obtained by joining each index $i$ on the left to indices $i+j$ on the right modulo $d+s$ for $0\le j<d$. It is connected since the shifts include zero and one if $d\ge2$, and for $d=1$ one has $s=0$. This attains the bound.

## Scope relative to previous work

* [Sah, Sawhney, Stoner and Zhao, Theorem 1.5, p. 3](https://arxiv.org/pdf/1805.04021#page=3) already implies the **evaluated** version of (A) for each real $z>0$. To see this, divide their bound by $u^n$, factoring out isolates separately. An edge with degrees $p,q$ contributes $(u^{-p}+u^{-q}-u^{-p-q})^{1/(pq)}$. This quantity is increasing in each degree: for fixed $q$, the logarithm before taking the root is the convex function $\log(u^{-q}+(1-u^{-q})u^{-p})$ of $p$ and vanishes at zero, so its quotient by $p$ is nondecreasing. Replace both degrees by $d$ and use $e(G)\ge kd^2$. Evaluated bounds for all positive $z$ do not in general imply coefficientwise comparison. No new pointwise maximum or coefficientwise version of their full degree-product formula is claimed.
* The [Kruskal–Katona lex bound, discussed by Cutler and Radcliffe](https://msuweb.montclair.edu/~cutlerjo/preprints/indsets.pdf#page=1), fixes order and number of edges without this maximum-degree restriction. [Gan, Loh and Sudakov](https://www.math.cmu.edu/~ploh/docs/research/2013-min-degree-independent-sets.pdf#page=1) impose minimum degree instead. [Chakraborti and Chen](https://arxiv.org/pdf/2003.07943#page=1) maximize **cliques** with given edge count and maximum degree; complementation changes such a degree constraint into a minimum-degree constraint.
* This corollary is complementary to the regular case. Neither the elementary endpoint argument nor the low-degree equality cases are proposed as separate discoveries.
