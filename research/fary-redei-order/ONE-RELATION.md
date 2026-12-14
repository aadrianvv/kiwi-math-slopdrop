# The sharp unbalanced join inequality for at most $n+2$ vertices

Research draft. Proposed proof, pending independent review.

## 1. Statement

Let $K$ be a full-dimensional polytope in $\mathbb R^n$ with at most $n+2$ vertices, $g_K$ its centroid and $N=n+1$. For **all** $a,b\ge0$ with $a+b=1$,
$$
 \frac{|\operatorname{conv}(a(K-g_K),b(g_K-K))|}{|K|}
 \le M_n(a):=\max_{0\le j\le n}\binom nj a^j b^{n-j}. \tag{1}
$$
For $n\ge3$ there is strict inequality for nonsimplices and $1/N<a<1-1/N$. No proximity to a simplex is assumed.

This treats [Artstein-Avidan, Einhorn, Florentin and Ostrover, *On Godbersen's conjecture*, Conjecture 1.2 and Lemma 2.1](https://arxiv.org/pdf/1408.2135) in the indicated class. In particular $a=b$ gives the Fáry–Rédei bound there. The issue is the **hull**, not the mixed-volume inequality of Godbersen, and we do not assume the latter. No assertion is made here beyond one affine relation among the vertices.

For completeness, (1) holds for all convex bodies on the two outer intervals $a\le1/N$ and $b\le1/N$, with equality. Indeed after centering, $-K\subset nK$: for a direction of support $h$ and opposite support $h'$, contract $K$ toward a minimizing point by ratio $1-t$. The fraction of points whose support deficit is at least $t(h+h')$ is at least $(1-t)^n$. Integrate $0\le t\le1$ to obtain $h\ge(h+h')/N$. The bigger copy therefore contains the smaller on these intervals. The stated simplex value is their Lemma 2.1.

It remains to prove (1) at the resonances $a=k/N$ with $2\le k\le N-2$. Indeed after division by $b^n$ the log of the right side is piecewise linear in $\log(a/b)$, with breakpoints $j/N$ in the $a$ variable. The log of the left side after division by $b^n$ is convex in that parameter. Triangulate facets at a fixed parameter and take pyramids to zero. At other parameters rescale each vertex according to its label (choose either label at a tie). Cones are unchanged, so these pyramids remain interior-disjoint in the new hull. Their summed volume is a positive sum of exponentials. The hull volume is the supremum of these sums by exactness at each starting parameter; this proves the log convexity and the reduction, including strictness by interpolation. For $n=1,2$ no internal resonances need checking.

## 2. The prismatoid

Write $K=\operatorname{conv}\{x_j:j\in I\}$, $|I|=N+1$, $v_j=(x_j,1)$ and $z$ for last coordinate. Let $w=(w_j)$ span the space of relations $\sum w_jv_j=0$, and normalize so its positive and negative parts $P,Q$ each have sum one. The choice of sign of $w=P-Q$ will not matter. Write $P(A),Q(A)$ for subset sums and $D_A=P(A)-Q(A)$. We begin in general position:
$$
 D_A\ne0\quad(\varnothing\ne A\ne I).
$$

Barycentric coefficients of a point in $K$ lie on a line parallel to $w$ restricted by coordinate nonnegativity. At one endpoint of the interval some positive-index coefficient is zero; at the other some negative-index coefficient is zero. Consequently the simplices deleting one positive-index vertex tile $K$ up to null sets (ties are in lower-dimensional simplices), as do the ones deleting a negative-index vertex. Cofactor expansion shows the absolute determinant on the columns other than $j$ equals $n!|K|\,|w_j|$, since the signed minors give a relation and either tiling fixes the normalization. Averaging simplex centroids in the positive-deletion tiling gives
$$
 (g_K,1)=\frac1N\sum_j(1-P_j)v_j. \tag{2}
$$

For $0<a<1$ form the $N$-dimensional body
$$
 C_a=\operatorname{conv}\{a v_j,-b v_j:j\in I\}.
$$
Its normalized facet forms $h$ (support value one) are described by the vertices of
$$
 \{r\in[0,1]^I:w\cdot r=0\},\qquad
 r_j=a+ab\, h v_j. \tag{3}
$$
Indeed the map is an affine bijection from the polar onto this box section: the inequalities say precisely $-1/b\le h v_j\le1/a$, and the relation is the only consistency condition. There are the all-zero and all-one labels, and otherwise exactly one fractional coordinate $j$. These other vertices occur precisely on strictly sign-changing edges $A\to B=A\cup\{j\}$ of the subset lattice: $D_A D_B<0$, $r=1_A+r_j e_j$, $r_j=-D_A/w_j$. In fact a box point with two fractional coordinates is not extreme, and the endpoint condition excludes every other box vertex.

For a facet write $s$ for the number of ones of its label ($0,N$ by convention for the two constant labels). Its pyramid to zero has volume
$$
 \frac{|K|}{N}\,c\,a^s b^{N-s},\qquad
 c=|w_j|\text{ for an edge label},\quad c=1\text{ for constant labels}. \tag{4}
$$
This follows from the determinant on the $N$ endpoints of the saturated coordinates; for the two bases it is the ordinary pyramid formula. Put
$$
 \bar r=a+ab\,h(g_K,1).
$$
For a nonconstant label (2) gives
$$
 N\bar r=s+r_j-U,\qquad U=\sum P_i r_i=\sum Q_i r_i\in[0,1]. \tag{5}
$$
For constant labels $\bar r$ is the common value. These quantities are independent of $a$.

Projecting along $(g_K,1)$ onto the horizontal plane gives the hull in (1). Facets facing that direction cover its projection once up to null sets. A facet of normalized form $h$ contributes projected volume equal to $N$ times its pyramid volume times $(h(g_K,1))_+$ when counted from that side, by adjoining the projection direction to a tangent unit parallelepiped. Thus the left side of (1) is exactly
$$
 f_a=\frac1{ab}\sum c a^s b^{N-s}(\bar r-a)_+. \tag{6}
$$
Taking signed instead of positive parts gives zero by balance of boundary normals.

## 3. Counting crossings

Let $C_s$ denote the sum of $c$ at rank $s$, and $V_s$ the sum of $c(1-\bar r)$ there. By the signed identity after (6) and independence of the Bernstein monomials of degree $N+1$,
$$
 V_s=\sum_{\text{rank }s+1} c\bar r\qquad(0\le s<N).
$$
In particular $V_0=1$ and $C_s=V_{s-1}+V_s$ for $1\le s\le N-1$.

Put $L_s=\frac12\sum_{|A|=s}|D_A|$. For $1\le s\le N-1$,
$$
 C_s=L_s+L_{s+1}. \tag{7}
$$
Indeed each edge $A\to B$ from rank $s$ contributes
$$
 \tfrac12(D_B-D_A)(\operatorname{sgn}D_B-\operatorname{sgn}D_A),
$$
which is $|w_j|$ at a sign change and zero otherwise. For fixed $B$ the sum of $D_B-D_A$ over its lower neighbors is $D_B$, and for fixed $A$ the sum over its upper neighbors is $-D_A$. This proves (7). Since $L_1=1$, induction gives $V_s=L_{s+1}$ for $0\le s<N$.

For $2\le k\le N-2$ define
$$
 \Delta_k=\binom nk-V_k
 =\sum_{|B|=k+1}\min(P(B),Q(B))\,[1-\max(P(B),Q(B))]. \tag{8}
$$
To check the equality, write the summand as $\min(P(B),Q(B))-P(B)Q(B)$. Summing the minimum gives $\binom Nk-L_{k+1}$. The product sums to $\binom{N-1}{k-1}$ since $P,Q$ are probabilities with disjoint support. Subtraction yields (8).

## 4. Paying for the crossing rank

At $a=k/N$, (5) makes every term at rank below $k$ nonpositive before clipping and every term above $k$ nonnegative. The latter ranks telescope in (6), using $\bar r-a=b\bar r-a(1-\bar r)$ and the identity for $V_s$. Their contribution is $a^k b^{n-k}V_k$. The rank-$k$ contribution is $a^{k-1}b^{n-k}\sum c(r_j-U)_+/N$. Hence exactly
$$
 \frac{f_a}{a^k b^{n-k}}
 = V_k+\frac1k\sum_{\text{rank } k} c(r_j-U)_+. \tag{9}
$$

Group the last sum by the upper endpoint $B$. Write $u=P(B),v=Q(B)$, first supposing $v>u$. For a crossing ending there the new coordinate must have $w_j<0$; then $U=u$, $Q_j>v-u$, $r_j=1-(v-u)/Q_j$. The sum paid at this $B$ is at most
$$
 \sum_{j\in B}\big((1-u)Q_j-(v-u)\big)_+
 \le\big((1-u)v-(v-u)\big)_+=u(1-v).
$$
The middle inequality follows by summing just the positive terms and subtracting the nonnegative threshold at least once if there are any. For $u>v$, interchange $P,Q$ (or reverse the sign of the relation): the crossing adds a positive coordinate, $U=v$, giving the bound $v(1-u)$. Thus the total is at most $\Delta_k$. It follows that
$$
 f_{k/N}\le a^k b^{n-k}
 \left[\binom nk-\left(1-\frac1k\right)\Delta_k\right]. \tag{10}
$$
At resonance the first term gives exactly $M_n(a)$.

Finally perturb the $N+1$ vertices by arbitrarily small amounts to impose general position. The excluded equations are the vanishing of finite sums of signed maximal minors, each a nontrivial polynomial: for a chosen nonempty proper subset one may make a pair of columns on opposite sides of that subset coincide and take all other columns together with one of the pair independent, giving a relation with nonzero subset sum. Extremality of each original vertex persists under small perturbations. The normalized cofactor relation varies continuously up to sign and (8) is invariant under sign reversal. Volume, centroid and the hull volume converge, so (10) holds without general position, including zero Gale coordinates.

If all $N+1$ points are vertices, both signs have at least two nonzero entries; a single entry on one side would express that vertex as a convex combination of the others. Choose a set $B$ of size $k+1$ containing one index of each sign and omitting another of each sign, possible because $2\le k\le N-2$. Its summand in (8) is positive. Thus (10) is strict relative to the simplex at every internal resonance, proving the claim by §1.
