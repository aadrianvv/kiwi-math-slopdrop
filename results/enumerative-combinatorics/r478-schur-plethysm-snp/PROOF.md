# Uniform saturation and monomial complexity for Schur plethysm

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r478.md). This is not peer review or formal verification.

**Exact priority.** [Fischer–Ikenmeyer, §§5–7](https://arxiv.org/abs/2002.00788) already obtain the cubic row/column outer-exterior monomial weight-space hardness (and their embeddings preserve the fractional witnesses). The new claims here are the uniform fixed-inner dichotomy, both quadratic cases with promised witnesses, and the extension to mixed fixed-inner shapes. This is not a resolution of pairwise saturation or of Schur-constituent occurrence.

*Research draft; proposed proof pending external review.*

[Panova and Zhao, §7.4](https://arxiv.org/pdf/2311.10276#page=21) ask when $s_\lambda[s_\mu]$ has a saturated Newton polytope (SNP): every lattice point of the Newton polytope is in the monomial support. Here SNP is required for every finite alphabet on which the polynomial is nonzero. We work with nonempty partitions. This answers a **uniform** version of their question, not the classification of individual pairs.

**Theorem 1.** Fix the inner partition $\mu$ of $p$.

* All outer partitions $\lambda$ give SNP if and only if $p=1$.
* For $p\ge3$ there is a counterexample with $\lambda$ a single column. For $p=2$ there is one with precisely three distinct positive parts. In each case one may also prescribe any larger number of distinct positive parts.
* For every fixed $\mu$ with $p\ge2$, monomial occurrence in $s_\lambda[s_\mu]$ is NP-complete under polynomial-time many-one reductions, even in unary. For $p\ge3$ this holds already for single-column outer shapes. Hardness persists if the queried exponent is promised to lie in the Newton polytope.

For $p=1$, this is ordinary Schur support, and occurrence is tested by dominance. For context, [Panova and Zhao](https://arxiv.org/pdf/2311.10276#page=21) discuss known cases with a single maximal Schur constituent in dominance order. There are also important prior results on the special case $e_N[e_p]$: its support consists of degree sequences of simple $p$-uniform hypergraphs with $N$ edges. In particular, [Ricky Ini Liu, Proposition 2.2 and Theorem 2.3](https://arxiv.org/pdf/1201.5989#page=2) already give holes for $p\ge3$: the fractional point in the three-uniform case has integral total edge count, so belongs to the image of the hypersimplex with that fixed count. See also [Deza–Levin–Meesum–Onn](https://arxiv.org/abs/1706.03951) on NP-completeness. We do not claim those special cases. We use the same permutation tomography behind the matching-face argument for Kronecker products, but plethysm requires its own constructions, particularly in degree two.

## 1. Weight lists and faces

In a given finite alphabet, list the exponent vectors $a_j$ of $s_\mu$ **with multiplicity**, indexed by the semistandard tableaux of shape $\mu$. Let $A$ be the matrix with those columns, and $L$ their number. If $\ell(\lambda)\le L$, pad $\lambda$ with zeros to length $L$ and put $P_\lambda=\operatorname{conv}\{\sigma\lambda:\sigma\in S_L\}$. Then
$$
 \operatorname{supp}(s_\lambda[s_\mu])=A(P_\lambda\cap\mathbb Z^L),
 \qquad
 \operatorname{Newton}(s_\lambda[s_\mu])=A P_\lambda.
 \tag{1}
$$
Indeed $s_\lambda$ is evaluated in the list of monomials $X^{a_j}$, with no sign cancellation. Kostka positivity and the majorization description of the permutahedron give its support in the $L$ positions; taking convex hulls gives (1). If $\ell(\lambda)>L$ the specialization vanishes.

Give the original variables real labels $w_i$, so the costs in the weight list are $s_j=w\cdot a_j$. The minimizing face of $P_\lambda$ assigns the largest entries of $\lambda$ to the cheapest positions. Precisely, sort the positions by nondecreasing cost. Each tie block takes the corresponding segment of the sorted parts of $\lambda$, in all possible permutations, independently of the others, and the face is the convex hull of these choices. This follows by swapping any inverted pair of unequal costs. In particular if a block of size $M$ takes $D$ copies of $h+1$ and $M-D$ copies of $h$, its face is the baseline $h$ plus
$$
 \{z\in[0,1]^M:\ \textstyle\sum_j z_j=D\}.
 \tag{2}
$$
Its integral points use binary increments. If a target exponent lies on this minimizing face after projection by $A$, **every** lift to $P_\lambda$ also minimizes, since the objective is pulled back from the original variables.

## 2. Inner degree two

For $\mu=(1,1)$ the list consists of the edge-incidence columns of a complete graph. For $\mu=(2)$ include also one loop of incidence $2e_i$ at each vertex. In either case the edge cost is the sum of endpoint labels.

To prescribe binary increments on several cost levels, choose a finite set $Q$ of costs. At each edge of cost $s$ set the baseline to
$$
 h_s=\#\{q\in Q:q>s\}.
$$
For $s\in Q$ allot an extra unit on a prescribed number $D_s$ of positions at that level, with $0\le D_s\le M_s$ where $M_s$ is its size. In the sorted cost order these assigned entries, larger ones first in each tie, form a weakly decreasing list: if $s<t$ and $t\in Q$, then $h_s\ge h_t+1$. Delete trailing zeros to obtain $\lambda$. By (2), after subtracting the constant projected baseline, the minimizing face is exactly the projection of the fractional edge choices with these counts per level. Support on the face requires integral choices.

**The three-level hole.** Use $Q=\{0,1,3\}$, and two groups of three vertices with labels
$$
 (10,11,12),\qquad(-11,-10,-9).
$$
In the loop case add one vertex of label $1/2$ and one of label $3/2$. In the loopless case add **three** of each label. The only additional edges at costs in $Q$ are the loops at the added vertices or the triangles on the two equal-label triples, respectively: mixed half-integer sums with the original groups are not integral and $1/2+3/2=2\notin Q$.

In increasing order of the first group, the assignments of column labels
$$
 (-9,-10,-11),\qquad(-10,-11,-9)
$$
are perfect matchings with costs $(1,1,1)$ and $(0,0,3)$. Give each matching weight $1/2$ and each additional allowed loop or triangle edge weight $1/2$. Every vertex has residual degree one. The three count totals in order $0,1,3$ are $(1,2,1)$ in the loop case and $(1,3,2)$ in the loopless case. Use these as $D_s$. This defines an integer exponent after adding the baseline degrees, hence a lattice point of the Newton polytope. Integral choices are impossible: neither an isolated loop nor an isolated triangle can give every one of its vertices degree one. Each of the three levels has both used and unused positions in the prescribed block ($0<D_s<M_s$), so $\lambda$ has exactly the distinct positive parts $1,2,3$.

## 3. A common matching input

Consider increasing row and column labels $r_i,c_j$, with $m$ of each, and distinct target sums $q_k$. The allowed edges $(i,j)$ have sum $r_i+c_j=q_k$ for some $k$. We ask for a perfect matching with precisely $D_k$ edges of each sum $q_k$. We use instances possessing a **fractional** perfect matching with these sum totals.

Here is one explicit no-instance:
$$
 r=c=(0,1,2,3,4,6),\qquad q=(9,8,6,2,1),\qquad D=(1,1,2,1,1).
$$
In increasing row order the assignments of column labels
$(1,0,4,6,2,3)$ and $(6,1,0,3,4,2)$ have histograms $(2,0,2,0,2)$ and $(0,2,2,2,0)$. Their average is a fractional witness. In an integral matching the row and column labeled $1$ each have only neighbors $0,1$, so there must be zero or two edges of sum $1$, never one.

The matching decision problem remains NP-hard with this fractional feasibility promise. Indeed, the permutation X-ray problem with $r=c=(0,\ldots,m-1)$ and all $q_k=0,\ldots,2m-2$ is NP-hard by [Ikenmeyer–Mulmuley–Walter, (3.6) and Theorem 3.7](https://arxiv.org/pdf/1507.02955#page=19), citing Brunetti et al. In their notation $r=m-1$, the forced simplex has coordinate sum $<2r$ and the remaining points are $(2r-i-\pi(i),i,\pi(i))$ for a permutation $\pi$, exactly the reversed X-ray counts. Test fractional feasibility of the row, column and sum requirements by linear programming. An infeasible input is a no-instance and can be sent to the fixed fractionally feasible no-instance just exhibited.

For quadratic plethysm, take vertex labels $K+r_i$ and $-K+c_j$, with $K$ so large that only cross-group edges can have costs among the $q_k$. Use §2 with $Q=\{q_k\}$ and the prescribed counts. The projected baseline plus residual degree one at each vertex is in the Newton polytope by the fractional witness, and occurs if and only if the matching exists.

## 4. Every higher inner degree

Suppose $p\ge3$. Use $p$ disjoint groups of variables. In groups one, two and three use residual labels $r_i,c_j,-q_k$, respectively. Each remaining group consists of a single variable with residual label zero. To all labels of group $g$ add $L_0(p+1)^g$, with $L_0$ larger than $p$ times the greatest absolute residual label. Use threshold
$$
 T=L_0\sum_{g=1}^p(p+1)^g .
$$
A cost equals $T$ precisely for a weight containing one variable of each group and satisfying $r_i+c_j=q_k$: this follows by the residual bound and uniqueness of base-$(p+1)$ digits. Every such squarefree weight exists for every $\mu\vdash p$ (fill using a standard tableau on the selected letters); there may be multiple copies.

Let $B$ be the list positions of cost below $T$. Set $\lambda=(1^{|B|+m})$. A minimizing lift selects every position of $B$ and exactly $m$ threshold positions fractionally or integrally, using each at most once. There are enough positions by fractional feasibility. To the baseline sum of the columns in $B$ add the residual exponent
$$
 \mathbf 1 \text{ in groups one and two},\qquad
 (D_k)_k \text{ in group three},\qquad
 m \text{ on each singleton}.
$$
The fractional matching places this in the Newton polytope: put each edge weight on just one corresponding copy. Conversely an integral lift must use each row and column letter exactly once, so the multiplicities cannot create spurious solutions; the choices give precisely a matching of the prescribed counts. This proves the higher-degree hole and the reduction simultaneously.

## 5. Parameters and input size

To increase the number of distinct positive parts in either hole construction by $a>0$, add fresh variables of very negative labels. Choose enough, with distinct labels, that at least $a$ different cost levels appear strictly below all original costs; for example use $a$ disjoint sets of $p$ fresh variables with constant distinct labels on each set and take one squarefree weight on each set. Make every new label sufficiently negative that every weight involving it costs less than all original weights. Give the cheapest $a$ entire cost blocks new consecutive heights strictly above the old maximum, in decreasing order. Give the rest of the new positions the old maximum. Keep all original assignments. The new blocks are constant so the changes amount to a fixed integral translation, including in the new coordinates. The same obstruction remains and exactly $a$ distinct positive parts have been added.

For fixed $p$ the weight list can be enumerated in polynomial time, by considering at most $n^p$ fillings on $n$ variables. The constructions have polynomial unary size: the quadratic heights are at most $|Q|$ and higher-degree heights in the reduction are one. For membership in NP, guess the integral lift from (1), checking the degree equations and majorization of its sorted entries by $\lambda$. This works also for binary entries in explicit input lists. Together with the promised reductions this proves Theorem 1. $\square$
