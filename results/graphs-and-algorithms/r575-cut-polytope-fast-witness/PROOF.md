# A quadratic-time witness for the signed Max-Cut Euclidean bound

For arbitrary real weights $c_{ij}$ on the pairs of $n$ labeled vertices, the target cut weight is
$$
             \frac12\sum_{i<j}c_{ij}+
             \frac1{2\sqrt3}\left(\sum_{i<j}c_{ij}^2\right)^{1/2}.
\tag{1}
$$

**Scope.** The bound, equality cases and geometric inradius conclusions of [Deza–Laurent–Poljak, Conjectures 3.3 and 3.9](https://pure.uvt.nl/ws/portalfiles/portal/1216097/ConeIII.pdf#page=9) are prior work: see [Erald Cala, 5 December 2026](https://github.com/information-composition/research/blob/f1f1f1232f96b31505b18b18e7b84353bc7cbcb9/release-003/triangle_facets.tex) and [*The inradius of the cut polytope*, shalunov/math, 14 December 2026](https://github.com/shalunov/math/blob/810c65cc8df4f3ecf840046bf6421ab7281089d0/cut-polytope-inradius/The-inradius-of-the-cut-polytope.tex#L92-L99). In particular the latter gives a deterministic $O(n^3)$-arithmetic-operation algorithm by sign contraction, searching a row of cross products. The refinement here selects a **maximum squared-norm row** and certifies a partner from the two row norms and a single edge alone. No cross products need to be computed.

**Claim.** A cut achieving at least (1) can be found in $O(n^2)$ arithmetic and comparison operations on dense input, with $O(n)$ extra storage if the weight matrix may be updated. This finds a witness, not an optimum cut.

### Selection and contraction

Take $c$ symmetric with zero diagonal. Set $Q=\sum_{i<j} c_{ij}\epsilon_i\epsilon_j$ for vertex signs, $S=\sum_{i<j}c_{ij}^2$, $h=\sqrt{S/3}$ and $d_i=\sum_{j\ne i}c_{ij}^2$. The goal is $Q\le-h$. For $S=0$ any signing works. Otherwise choose $i$ with $d_i=d=\max_k d_k$ and put $r=\max_{j\ne i}|c_{ij}|$.

If $r\ge h$, sign the two endpoints of an edge of magnitude $r$ in that row to contribute $-r$. Sign the remaining vertices one by one so that each contributes nonpositively against those already signed. This finishes the instance.

If $r<h$, there is a $j$ with $x=|c_{ij}|>0$ such that
$$
                     \sqrt{d\,d_j}< x(3h-x).
\tag{2}
$$
Indeed if all reverse inequalities held, an entry of size $r$ would give $r(3h-r)\le d$. Squaring and summing the reverse inequalities on the row gives
$$
  (3h-r)^2d\le\sum_{j\ne i}c_{ij}^2(3h-|c_{ij}|)^2
             \le d\sum_{j\ne i}d_j=d(6h^2-d).
$$
Together they imply $3h(3h-r)\le6h^2$, i.e. $r\ge h$, a contradiction.

With such a partner, set $\sigma=\operatorname{sgn}(c_{ij})$ and impose $\epsilon_j=-\sigma\epsilon_i$. Then $Q=-x+Q'$ where $Q'$ replaces $c_{ik}$ by $c_{ik}-\sigma c_{jk}$ for $k\ne i,j$ and deletes $j$. Although not computed, the row cross product satisfies
$$
 \left|\sum_{k\ne i,j}c_{ik}c_{jk}\right|
 \le\sqrt{(d-x^2)(d_j-x^2)}
 \le\sqrt{d\,d_j}-x^2<3hx-2x^2 .
$$
The second inequality follows by squaring and $d+d_j\ge2\sqrt{d\,d_j}$. Therefore the new squared coefficient sum is
$$
              S'=S-x^2-2\sigma\sum_{k\ne i,j}c_{ik}c_{jk}
                    >3(h-x)^2.
$$
A recursive witness yields $Q\le-x-\sqrt{S'/3}<-h$. Recover contracted signs in reverse order.

### Cost and exact comparisons

Initialize $S,d_i$ in quadratic time. Keep the active indices, squared row norms, and a stack of sign constraints. Each selection scans the active indices and one row. The contraction scans $k\ne i,j$ once: with $a=c_{ik}$, $b=c_{jk}$ and $z=a-\sigma b$, add $z^2-a^2-b^2$ to $d_k$, overwrite $c_{ik},c_{ki}$ by $z$, and accumulate the new $d_i$ as the sum of $z^2$. If $d_i,d_j$ denote the old values, update $S$ by $-d_i-d_j+x^2+d_i^{\rm new}$. Drop $j$ from the active list; its stored matrix entries need not be cleared. This is linear work per contraction. The one greedy terminal step costs at most quadratic time.

For rational data compare $3r^2$ with $S$. In the second case (2) is equivalent to $B>0$ and $B^2>4x^4d\,d_j$ for $B=3Sx^2-d\,d_j-x^4$, by moving $x^2$ to the left and squaring twice with the sign check. No square roots are needed. As in the cited cubic algorithm, after clearing denominators the contracted coefficients are signed sums over disjoint original edge sets. The count is for arithmetic, not bit operations.

The order is sharp for deterministic algorithms in the dense individual-entry query model. On an all-zero input every edge must be queried: otherwise change only an unqueried edge to $-1$ if the output cut crosses it, or to $+1$ if not. The unchanged output violates (1).


## Finite replay

Run `python3 check.py` for exhaustive signed-integer cases up to order five and deterministic seeded higher-order weighted cases. The replay verifies the bound and the old equality characterization on the exhaustive families; the proof of the quadratic operation count is independent of it.
