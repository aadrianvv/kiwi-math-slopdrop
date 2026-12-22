# Sharp leading constant in the width bound for fractional local dimension
Research draft for hostile review. For $w\ge2$ let $F(w)$ be the supremum of the fractional local dimension of finite posets of width exactly $w$. We prove
\[
                        w-1\le F(w)\le w .
\]
In particular $F(w)\sim w$; the same leading constant holds for ordinary local dimension. Moreover for each fixed $\epsilon>0$ the lower bound $(1-\epsilon)(w-1)$ holds on $w^{O(1/\epsilon)}$ points (with constants depending on $\epsilon$). This does **not** determine the exact value $F(w)$ at a fixed width or assert the ordinary bound $w$ is always attained.

The question is the separate width question in [Smith–Trotter, Fractional Local Dimension, Order 38 (2021), §6](https://trotter.math.gatech.edu/papers/155-Fractional_local_dimension.pdf#page=21), not their fixed-size question. The sparser finite benchmark in the same project gives $2w/3-O(1)$ on $O(w^4)$ points. Our new ingredient is that after choosing the offsets independently enough, every reversal-incidence graph is a **forest**, not just planar. [Barrera-Cruz–Prag–Smith–Taylor–Trotter, Theorem 3.7 and the paragraph following it](https://arxiv.org/pdf/1710.09467#page=10) prove sharp results bounding the width *after removal of an antichain*; the ambient width can be arbitrarily larger.

## 1. Chains and chronological lower support lines
Take distinct positive reals $a_1,\ldots,a_w$ and distinct positive reals $b_1,\ldots,b_w$, and choose $B>\max_{i,j}a_i b_j$. For $i\ne j$ put $D_{ij}=B+a_i b_j$, so $B<D_{ij}<2B$. All $w$ chains have the same finite real time set $T$. Within chain $i$, $(i,t)<(i,s)$ means $t<s$; between different chains set $(i,t)<(j,s)$ exactly when $s-t>D_{ij}$. This is a strict partial order: time increases; two cross steps gain more than $2B$, and a chain step before or after a cross step preserves the cross threshold. The width is $w$ by the chain cover and a fixed-time antichain.

For each $i\ne j$ and $t,t+D_{ij}\in T$, demand the reversal of the incomparable pair $x=(i,t)$, $y=(j,t+D_{ij})$, that is, order $y$ before $x$ in a partial linear extension (PLE). Every demand is indexed uniquely by its chronologically earlier and later endpoints. Fix a PLE and form the incidence graph of its realized demands. Call chronological earlier endpoints lows and chronological later endpoints highs. They are disjoint: a vertex with both roles would put $z$ before $y$ before $x$ while $x$ is earlier in time than $z$ by more than $2B$, forcing $x<z$. The graph is simple and bipartite.

Represent a low $(i,t)$ by the point $(a_i,t)$. When a high $(j,s)$ is encountered in the PLE, every participating low still later in that PLE is on or above its line
\[
                            t=s-B-b_j x .
 \tag{2}
\]
For a different chain, being below the line would force the wrong poset order; for the same chain, the low must have $t>s$ and is strictly above. Conversely the lows on the line still later in the PLE are exactly its incidence neighbors. Lines of distinct highs are distinct (the slope identifies $j$ and the intercept then identifies $s$). No two share two points, so the incidence graph has no 4-cycle.

The incidence graph is also planar. For each high of degree at least two draw the segment of (2) spanned by its low neighbors, marking all neighbors on it. If two such segments meet, the later segment's endpoints were still present at the earlier event, hence they are on or above the earlier line. Since the lines are distinct, the meeting is an endpoint of the later segment and a marked common low. Replace each segment by a thin triangle based on it, with apex close to its midpoint on the lower side. These triangles can have disjoint interiors: disjoint segments have positive separation; at common endpoints choose cones narrower than the angle between the distinct segment rays; if an older base meets a later one in its relative interior, the later triangle is above the older line when thin enough (the later other endpoint and midpoint are strictly above), while the older triangle is below. The finitely many low points outside each base can also be excluded from its triangle. Draw each high at its apex with straight spokes to marked lows (a spoke touches the base only at its endpoint, so unmarked points on an older base are harmless). Degree-one highs attach in small free angular sectors. This is a plane drawing.

## 2. A shortest incidence cycle has a nonzero formal constraint
If the incidence graph contains a cycle, take a shortest one. It has no chords. Enumerate its low points in cyclic order as $p_r=(a_{i_r},t_r)$, $1\le r\le k$, with high $(j_r,s_r)$ on the edge between $p_r$ and $p_{r+1}$; indices are cyclic. Draw **only** the straight segments between these cycle lows along their high lines. Consecutive lows have different horizontal coordinates because the lines are nonvertical and the low points distinct. This gives a simple polygon: even using shortened segments, every intersection between distinct high lines on their segments is an endpoint of the later segment and supplies an incidence with the earlier high, by (2). For nonneighboring edges this would be a chord in our shortest incidence cycle; neighboring segments meet only at their common endpoint, because distinct lines meet at most once. In particular no nonincident interior touching is allowed. At adjacent segments the slopes are different, since the lines are distinct and meet.

Orient this simple polygon counterclockwise. For the index $i_*$ of the leftmost occupied column, each low point on that column has both neighbors strictly to its right. The bounded polygonal interior lies in the same closed right half-plane, so the interior angle at this point must be the angle strictly below $\pi$ between the two rightward rays; the turn from the incoming to the outgoing edge is strictly positive in this counterclockwise orientation. If the respective slopes are $-b_{j_{r-1}}$ and $-b_{j_r}$, its turn determinant is the product of the negative incoming and positive outgoing horizontal increments times $b_{j_{r-1}}-b_{j_r}$, so $b_{j_r}-b_{j_{r-1}}>0$. This sign is the same at every point of the leftmost column, even if other columns repeat many times.

On the other hand, telescoping the times along the cycle requires
\[
 0=-\sum_r b_{j_r}(a_{i_{r+1}}-a_{i_r})
   =\sum_r a_{i_r}(b_{j_r}-b_{j_{r-1}}).
 \tag{3}
\]
The right hand side is **not the zero formal polynomial** in the labeled variables $a_i,b_j$. Otherwise the sum of coefficients times $b_j$ for each fixed $a_i$ would vanish identically, whereas for $a_{i_*}$ its actual value is the sum of strictly positive $b_{j_r}-b_{j_{r-1}}$ over the leftmost-column points.

## 3. Full leading constant via finite Følner time sets
Choose the $2w$ numbers $a_i,b_j$ algebraically independent over $\mathbb Q$ in $(1,2)$, and $B=5$. The $w(w-1)$ offsets $D_{ij}$ for $i\ne j$ are rationally linearly independent: a relation would be a polynomial relation in the distinct monomials $a_i b_j$ and the constant term. For integer $N\ge2$ take
\[
             T=\left\{\sum_{i\ne j}k_{ij}D_{ij}:1\le k_{ij}\le N\right\}.
\]
It has $|T|=N^{w(w-1)}$ by independence. For an offset $(i,j)$, exactly $(1-1/N)|T|$ of its times have $t+D_{ij}\in T$, by incrementing the corresponding coordinate. Therefore the number of demands is $w(w-1)(1-1/N)|T|$.

Algebraic independence makes (3) impossible by §2. Thus in this construction every reversal-incidence graph is a forest, and a PLE $L$ realizes at most $|L|$ demands. If $\omega_L$ are fractional local realizer weights of maximum point load $M$, each demand receives total weight at least one, while $\sum_L\omega_L|L|\le w|T|M$ by summing loads over points. Hence $M\ge(w-1)(1-1/N)$. Letting $N\to\infty$ at fixed $w$ proves $F(w)\ge w-1$. The upper bound follows from $\operatorname{fldim}(P)\le\operatorname{ldim}(P)\le\dim(P)\le w$, the classical width bound.

## 4. Polynomial-size approximants to the leading constant
For fixed integer $g\ge2$, sample $a_i,b_j$ independently and uniformly from $\{1,\ldots,R\}$. Among type words of length $2\le k\le g$ there are at most $\sum_{k\le g}w^{2k}$ choices of the two sequences of chain indices. For each nonzero polynomial in (3) its probability of vanishing is at most $2/R$ by the elementary degree-two Schwartz–Zippel bound (coefficients are integers and sampling is over a subset of the real field). A union bound, also excluding coincidences among the $a_i$ or among the $b_j$, gives a simultaneous choice with $R=O_g(w^{2g})$. By §2 this precludes a shortest incidence cycle of length at most $2g$. Use $B=R^2+1$ and integer times $T=\{1,\ldots,N\}$ with $N=\lceil 2(g+1)B\rceil$, so at least $1-1/(g+1)$ of times contribute to each demand family.

By §1 the incidence graph is simple planar with girth at least $2g+2$ (infinite if acyclic). Its number of edges is at most $(1+1/g)$ times its number of vertices: peel isolated vertices and leaves first, then in each remaining connected plane component a face walk has length at least $2g+2$, because immediate retracing is impossible at minimum degree two and any shorter nonbacktracking closed walk would contain a shorter simple cycle. Apply Euler's formula. The same weighted count gives
\[
 \operatorname{fldim}(P)\ge (w-1)\frac{g}{g+1}\left(1-\frac{1}{g+1}\right)
   = (w-1)\left(\frac{g}{g+1}\right)^2 .
\]
The size $wN=O_g(w^{4g+1})$ is polynomial at fixed $g$. Take $g\ge 2/\epsilon$ for the asserted finite-size version. The original small $O(w^4)$ construction remains preferable at its smaller leading constant.

## Priority boundary
Smith–Trotter literally ask for the maximum at fixed width; this settles its sharp leading constant only. The argument for the lower bound uses the integer PLE incidence graphs but sums fractional weights, so it applies to the fractional invariant without assuming an integer local realizer. It is not the fixed-$n$ leading-constant problem and does not supersede the different random two-level/ordered-regularity results. Targeted searches did not locate this absolute-width leading constant in earlier work.
