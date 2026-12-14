# The sharp two-level guarantee in quadratic Schur plethysm

*Research draft; proposed proof pending external review.*

This is a companion to [the uniform counterexamples](PROOF.md). The support of a polynomial is the set of exponents of its nonzero monomials, and SNP means it contains every lattice point of its convex hull. The motivating pairwise question is [Panova–Zhao, §7.4](https://arxiv.org/pdf/2311.10276#page=21).

**Theorem 2.** If $\mu=(2)$ or $(1,1)$ and $\lambda$ has at most two distinct positive parts, then $s_\lambda[s_\mu]$ is SNP.

In combination with Theorem 1 this gives a sharp **uniform** classification. Fix a nonempty inner partition $\mu$ and an integer $t\ge1$. For *every* outer partition having exactly $t$ distinct positive parts to give SNP, the necessary and sufficient condition is
$$
 |\mu|=1 \quad\text{or}\quad (|\mu|=2\text{ and }t\le2).
$$
This does not classify individual outer partitions outside the guaranteed ranges.

## 1. Rounding on a complete graph

Use a finite complete graph, either loopless or with one loop at every vertex. A loop contributes twice its load to the degree. On each edge (loops included, if present), allow a first load in $[0,h]$ at unit cost zero and independently a second load in $[0,H-h]$ at unit cost one, where $H\ge h\ge1$ are integers. The edge load is their sum. Prescribe integral degrees of even total.

**Lemma.** If real loads are feasible, the minimum integral cost is the ceiling of the minimum real cost.

The objective is the excess above the first capacity when one uses cheaper copies first. The loopless minimum-multiplicity problem with first capacity one and no effective upper cap has classical antecedents in [Owens and Trent](https://doi.org/10.1137/0115036) and [Kleitman](https://doi.org/10.1137/0118005). We include the argument for both finite capacities, with and without loops.

*Proof.* Use an optimal extreme point of the real feasible set. Its nonintegral load variables have linearly independent degree columns: otherwise a nonzero dependence allows both signs of a small perturbation, since all bounds are integral. In particular the two layers of one edge cannot both be fractional.

Consider the multigraph of the fractional variables. It has no vertex of degree one since prescribed degrees are integers. In each nonempty connected component the number of edges is at most the number of vertices by column independence. Thus all its vertices have degree two. The component is an odd cycle, allowing a single loop, as the columns of an even cycle are dependent. At each vertex the two incident fractional parts sum to one (on a loop use its fractional part twice); they therefore all equal $1/2$. The number of cycles is even, because each contributes an odd number to the sum of degrees, and all integral variables contribute evenly.

On an odd cycle let $A_i$ be the alternating sum of the edge costs starting at vertex $i$, going once around the cycle and beginning and ending with plus signs. For a loop this is just its cost. For neighbors $i,j$ one has
$$
 A_i+A_j=2c_{ij},\qquad c_{ij}\in\{0,1\}.
$$
Thus all $A_i$ on the cycle have the same parity. Some $A_i$ is in $\{0,1\}$: otherwise values at most $-1$ and at least $2$ must strictly alternate, impossible on an odd cycle. Choose one such vertex and call $a=A_i$ the type of the cycle.

Pair cycles of the same type as far as possible; at most one mixed pair remains. For a pair of type $a$, take the edge joining their chosen vertices in the layer of cost $a$. That layer has positive capacity: type one can occur only if $H-h>0$. The joining variable is integral because the cycles are distinct components. Change it by $\delta=+1$ if below capacity, and by $\delta=-1$ if full. On each cycle change the successive fractional variables, starting at its chosen vertex, by
$$
 -\delta/2,\quad +\delta/2,\quad -\delta/2,\ \ldots,\ -\delta/2 .
$$
These changes stay within the integer bounds, make all variables integral, preserve every degree (also for a loop), and cost $-\delta A_i/2$ on the cycle. The two cycle costs cancel the joining cost $\delta a$. No other pair uses any of these variables.

For the possible mixed pair take the joining edge in the cost-zero layer, which always has positive capacity, and apply the identical rule. The cost change is $-\delta/2$. Thus the resulting integer cost is at most the real optimum plus $1/2$, hence at most its ceiling and necessarily equal to that ceiling. No ordering constraint between the two layers was used. $\square$

## 2. Application

By the weight-list formula [(1) in the companion](PROOF.md), for $\mu=(1,1)$ use a complete loopless graph on the variables, and for $\mu=(2)$ add the loops. If the number of edge positions is less than $\ell(\lambda)$ the specialization vanishes, so assume there are enough positions. Write the nonempty outer shape as
$\lambda=(H^a,h^{b-a})$ with $H\ge h\ge1$, allowing $H=h$ for a rectangle. For a nonnegative real edge vector $z$ of total $|\lambda|$, membership in the permutahedron $P_\lambda$ is equivalent to
$$
 z_e\le H\ \text{for every edge},\qquad
 \sum_e(z_e-h)_+ \le a(H-h).
 \tag{3}
$$
Indeed the second bound is the collection of subset-sum inequalities $z(S)\le h|S|+a(H-h)$. Together with the coordinate bounds and total, the sharp bound on $z(S)$ is the minimum of this expression, $H|S|$, and $|\lambda|$, precisely the sum of the first $|S|$ padded parts. These are the majorization inequalities.

Let an integer degree vector be in the Newton polytope. It has total $2|\lambda|$ and by (1) has a real edge lift satisfying (3). Splitting each edge into its first $\min(z_e,h)$ units and its remaining units gives cost at most $a(H-h)$. By the lemma the same degree vector has integral layer loads of cost at most this integer bound. Add them on each edge. The new edge loads still total $|\lambda|$, are bounded by $H$ and have total excess above $h$ at most the cost, so form an integral lift in $P_\lambda$. Formula (1) gives the required monomial. $\square$
