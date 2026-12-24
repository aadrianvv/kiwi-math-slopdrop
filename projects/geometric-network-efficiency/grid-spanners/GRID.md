# Sharp weight of a Euclidean spanner of the square lattice

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r248.md)

Proposed proof. The review is internal, not peer review or formal verification.

Csaba D. Tóth, [*Minimum Weight Euclidean $(1+\epsilon)$-Spanners*](https://arxiv.org/pdf/2206.14911#page=3), Theorem 2 and the discussion after Corollary 3, gives the lower power $3/4$ and the upper bound with power 1 and a logarithm for the square grid, and asks to close the gap. We attain the lower power. The construction uses Farey directions as in the earlier work, but sparsifies the long runs of nearly parallel primitive vectors by exploiting **integer combinations**, rather than requiring every intermediate angular increment to be small.

For the grid $G_n=\{0,\ldots,n-1\}^2$ let $w(n,\epsilon)$ be the minimum total Euclidean edge length among graphs on exactly these vertices with all route distances at most $1+\epsilon$ times Euclidean distance. No Steiner points or switching at edge crossings are allowed.

**Theorem.** Uniformly for $n\ge2$ and $0<\epsilon\le1$,
$$
w(n,\epsilon)\asymp n^2\min\{n^3,\epsilon^{-3/4}\}.
$$
The minimum includes the saturation regime for very small $\epsilon$. The [higher-dimensional argument, §6](PROOF.md#6-lower-bound-including-steiner-networks) proves that the same order is necessary even allowing additional Steiner vertices.

## 1. Direction fan

Take $H=\lceil 4\epsilon^{-1/4}\rceil$. Work first with displacements $(a,b)$ in the octant $0\le b\le a$. Take all primitive vectors with first coordinate at most $H$ in this octant, ordered by slope: the Farey sequence of order $H$. Include them as allowed steps. Their lengths sum to $O(H^3)$.

Consecutive vectors have determinant of absolute value 1 and first coordinates summing to more than $H$. For completeness, start with $(1,0),(1,1)$ and insert the sum of neighboring vectors whenever its first coordinate is at most $H$. Determinants stay 1, all sums are primitive and there are only finitely many possible insertions. When none remain, any integer vector strictly between two consecutive rays is a positive integer combination of their generators, hence has first coordinate exceeding $H$. This proves the asserted description.

In each sector write the two vectors as $u,w$ with first coordinates $U\le W$, so $W>H/2$. Let
$$
v_t=w+t u,\qquad V_t=W+tU,\qquad t=0,1,\ldots .
$$
Each displacement in the sector is $a u+b w$ with nonnegative integer $a,b$. If $b=0$, copies of $u$ suffice. Otherwise put $a=tb+c$, $0\le c<b$. Then
$$
a u+b w=(b-c)v_t+c v_{t+1}.
\tag{1}
$$
The angle between $v_t,v_{t+1}$ has sine at most $4/H^2$, by determinant 1 and their first coordinates. Its cosine is positive and at least $1-16/H^4$. Projecting onto the first of these rays shows that the sum of step lengths in (1) is at most the length of the displacement divided by $1-16/H^4$.

## 2. Sparse steps on a sector

We allow only selected $v_j$ and show that every $v_t$ can be made from one such $v_j$ and $t-j$ copies of $u$, with relative excess at most $H^{-4}$. For any $0\le j\le t$, projecting $v_t$ onto the ray of $v_j$ gives
$$
|v_j|+(t-j)|u|-|v_t|
 \le (t-j)|u|\,(1-\cos\angle(u,v_j))
 \le \frac{t-j}{|u|\,|v_j|^2}
 \le \frac{t-j}{U V_j^2}.
\tag{2}
$$
Here $1-\cos\theta\le\sin^2\theta$ in this octant and $|\det(u,v_j)|=1$.

Take dyadic band starts $R=2^iH/2$, $i\ge0$. Let $R_*$ be the first such start at least $H^2/U$. For each $R<R_*$, group the consecutive indices satisfying $R\le V_t<2R$ into successive blocks of
$$
1+\left\lfloor U R^3/H^4\right\rfloor
$$
indices, allowing a shorter final block. Select the first index $j$ in each block. Then $t-j\le U R^3/H^4$ throughout its block, and (2) divided by $|v_t|\ge R$ gives the required relative excess. For the entire tail $V_t\ge R_*$ select just its first index $j$. Since $t-j\le V_t/U$, the same relative excess is at most $1/(U^2 R_*^2)\le H^{-4}$.

Combining with (1), the stretch of the resulting walk is at most
$$
\frac{1+H^{-4}}{1-16H^{-4}}\le1+\epsilon .
$$
Include the reflected and coordinate-interchanged steps to serve every octant. For every allowed step insert all its translations whose endpoints lie in $G_n$. Every walk above is coordinatewise monotone after the corresponding reflections, so all intermediate vertices remain inside the rectangle spanned by the endpoints. This is a grid graph in the sense of its vertex set; long straight edges are permitted.

## 3. Weight

In one finite band the number of selected vectors is
$$
O\left(1+\min\left\{R/U,\ H^4/(U^2 R^2)\right\}\right).
$$
Indeed the number of indices is at most $1+R/U$, and the block length is at least both $1$ and $UR^3/H^4$. The additive 1 is absorbed into the minimum: $R/U\ge1/2$ and $R<R_*$ implies $R<H^2/U$. Since each vector has length $O(R)$, their summed length is
$$
O\left(\min\left\{R^2/U,\ H^4/(U^2 R)\right\}\right).
$$
Summing the two geometric tails on either side of $R=(H^4/U)^{1/3}$ gives $O(H^{8/3}U^{-5/3})$. The single terminal vector costs $O(R_*+U)=O(H^2/U)$, within that bound since $U\le H$.

For a fixed $U$ there are at most $2(U+1)$ sectors with smaller first coordinate $U$, since each primitive vector is incident with at most two sectors. Therefore the sum of lengths of all allowed steps is
$$
O\left(H^3+H^{8/3}\sum_{U=1}^H U^{-2/3}\right)=O(H^3).
$$
There are at most $n^2$ placements of each. This proves $O(n^2\epsilon^{-3/4})$, and the complete graph costs $O(n^5)$.

## 4. Lower bound including finite-size saturation

Here is the primitive-displacement lower argument for the joint range. Put $m=\lfloor\min(n,\epsilon^{-1/4})/4\rfloor$. For $m\ge1$, take any positive coprime displacement $v=(a,b)$ with $a,b\le m$. Every point of a stretch-$(1+\epsilon)$ walk realizing this displacement lies in the ellipse with the endpoints as foci and semiminor length $\frac12\sqrt{2\epsilon+\epsilon^2}\,|v|<1/|v|$, since $|v|^2\le2m^2$. Noncollinear lattice points have distance at least $1/|v|$ from the line by integrality of determinants. Primitivity excludes a collinear point strictly between the endpoints, and any other collinear lattice point would force length at least $3|v|$. Thus the direct edge is necessary.

There are $\gtrsim m^2$ such displacements with $\max(a,b)\ge m/4$. Indeed the number of noncoprime pairs is bounded above by $m^2\sum_{j\ge2}j^{-2}\le3m^2/4$, and deleting pairs with both entries below $m/4$ removes at most $m^2/16$. Each retained displacement has length at least $m/4$ and $\gtrsim n^2$ placements, giving weight $\gtrsim n^2m^3$. For bounded $\min(n,\epsilon^{-1/4})$ the lower bound follows from connectivity and unit minimum spacing. This completes the proof.
