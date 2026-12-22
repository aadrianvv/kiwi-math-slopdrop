# Strict antipodal illumination of all unconditional fractional stable-set bodies

For a finite simple graph $G$ on $[n]$, $n\ge1$, put
$$
 K_G=\{x: |x_i|\le1,\quad |x_i|+|x_j|\le1\quad(ij\in E(G))\}.
$$
This is the unconditional body of the fractional stable-set relaxation with just the individual and edge constraints.

**Theorem.** If $\Delta(G)\ge2$, at most $3\cdot2^{n-2}$ directions suffice to illuminate $K_G$, in opposite pairs. If $\Delta(G)\le1$, $K_G$ is a parallelotope and its illumination number is $2^n$.

This strengthens the numerical bound from the half-cube diamond-edge criterion for this particular polytope family. The proof here is self-contained and does not establish strictness for arbitrary bodies satisfying that broader criterion.

## 1. A sign-preserving family

Use responses $y$ with motion $x-ty$ for sufficiently small $t>0$. There is an antipodal family of $2^n$ responses, one per full sign string and all magnitudes positive, with the following simultaneous property at any given $x\in K_G$:
* all nonzero coordinates of $x$ can be matched in sign;
* for every $i$ with $|x_i|=1$, the magnitude on $i$ exceeds that on every neighbor.

These properties imply illumination: each tight edge with two positive absolute coordinates decreases in absolute sum, and a tight edge with a zero decreases by the strict comparison at its unit endpoint. Tight individual bounds also decrease; there are only finitely many inequalities.

For the empty graph on zero vertices take one empty response for accounting. With no edges give all magnitudes one. Otherwise choose a fixed ordered edge $ij$. For an input string assigning equal signs at $i,j$, use the inductive response on $G-i$ and make the magnitude at $i$ positive and less than all others. For different signs, use the inductive response on $G-\{i,j\}$, with magnitude at $i$ above all others and at $j$ positive below all others. Use symmetric choices, with $i$ above $j$ also for an empty residual. These rules respect negation.

To realize the two properties, if $x_i=0$ recurse on $G-i$ and give $i$ the resulting sign of $j$. Otherwise if $x_j=0$, give $i$ its correct sign and $j$ the opposite sign, and recurse on $G-\{i,j\}$. In this case no neighbor of $i$ can be unit, and unit neighbors of $j$ all receive larger magnitudes. If both are nonzero, match the two signs: the corresponding recursive choice is consistent since the retained $j$ in the equal case is matched. Neither vertex can be unit or have a unit neighbor in this last case. This proves the assertion.

## 2. Saving a quarter on an induced three-vertex path

Suppose $i$ has two nonadjacent neighbors $j,k$. Use the following two families.

* For $x_i=0$, append zero at $i$ to the §1 family on $G-i$. This handles tight edges through $i$ by a matched nonzero unit neighbor.
* For $x_i\ne0$, use the §1 family on $G-\{i,j,k\}$, put zeros at $j,k$, and append both sign choices at $i$ with magnitude larger than the sum of residual magnitudes (and positive). Match the sign at $i$.

To check the latter family, both discarded coordinates have absolute value strictly below one, and there is no edge between them. On every tight edge incident with either of them the other endpoint is nonzero and matched, while the discarded coordinate does not move. A tight edge from $i$ to a retained vertex decreases by the dominant matched magnitude on $i$, whether the retained coordinate vanishes or not. All other tests follow from §1.

Both families are antipodal, and together use
$$
 2^{n-1}+2\cdot2^{n-3}=3\cdot2^{n-2}
$$
directions. More generally one may discard any independent set of $d\ge2$ neighbors and use $2^{n-1}+2^{n-d}$ directions.

## 3. Unions of cliques

If there is no induced three-vertex path, each connected component is a clique, by considering shortest paths. Components give Cartesian products; product response families multiply their sizes and preserve antipodality. A product motion works by taking the smallest of the sufficiently small step lengths.

For a clique of order $r\ge3$, its body is the convex hull of the signed axis points and the half cube $[-1/2,1/2]^r$. Indeed, if one absolute coordinate is $\alpha>1/2$, the others are at most $1-\alpha$; subtract the signed axis point with coefficient $2\alpha-1$ and the remaining weight represents a point of the half cube (with the axis case treated directly). It suffices to illuminate the signed axis points and the half-cube corners, since a motion into the interior at one positively weighted term works in the whole convex combination after scaling by that coefficient.

Use all $2^{r-1}$ choices of signs on the first $r-1$ coordinates. Give the last coordinate a magnitude smaller than all others, and assign each opposite pair of first-coordinate sign strings a common distinguished index from $[r-1]$ which gets the largest magnitude. Every index can be used since $2^{r-2}\ge r-1$. Pick the last signs oppositely within each pair. A half-cube corner is covered by matching its first $r-1$ signs, since on an edge involving the last coordinate its smaller magnitude cannot spoil strict descent. The signed axis points on the distinguished indices are covered by dominance. Add one opposite pair with the last magnitude largest. The cost $2^{r-1}+2$ is at most $3\cdot2^{r-2}$.

Singletons and two-vertex cliques give intervals and diamonds, respectively. Their products are parallelotopes; the cube after a linear change of coordinates needs $2^n$ directions by its disjoint open inward orthants at the vertices, and these suffice. If there is a component of size at least three, its saving and the ordinary bound on the other components prove the result. $\square$

## Context

The class here requires neither stable-set integrality nor coordinate permutation symmetry. For example, on every odd cycle of length at least seven, the all-halves point is an extreme point by the cyclic system of edge equalities, and there is no coordinate $(n-2)$-cube. Thus the family is not subsumed by the one-cube test or by signed matroid independence polytopes. [Sun and Vritsiou, Theorems 1, 2, 5 and Proposition 3](https://arxiv.org/pdf/2407.11331#page=3) give different unconditional hypotheses. The all-clique case itself is already covered qualitatively by work on 1-symmetric bodies. We use its elementary estimate to complete the uniform graph bound.
