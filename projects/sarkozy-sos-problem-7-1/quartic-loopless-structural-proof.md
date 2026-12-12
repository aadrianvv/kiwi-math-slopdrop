# Structural proof for loopless residual graphs

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3e.md) (as part of entry P3e; statement, conventions and credit are in the [companion note](mixed-sign-quartic-loopless-88-and-eight-cycles.md#statement-added-in-the-verification-campaign)).

Let $`a,b`$ be coprime positive integers. Suppose that the ordered count $`R(n)`$ of $`a x_1+a x_2-b y_1-b y_2=n`$ on an infinite $`A\subseteq\mathbb Z_{>0}`$ is eventually the finite positive constant $`c`$.

**Proposition.** If $`a`$ is even, then $`c\ge 80`$. The same bound holds when $`a`$ is odd and $`A`$ omits a residue class modulo $`a`$. In particular, the bound applies unconditionally to $`(2,2,-3,-3)`$.

## A loopless residue and the gap bound

Write

```math
g(t)=\#\{(x,y)\in A^2: ax-by=t\},\qquad
h(k)=\#\{(x,y,z)\in A^3: ax-b(y+z)=k\}.
```

We first establish the preliminary facts. The support of $`g`$ is unbounded above (fix a negative value, then increase the positive value). An infinite $`g(t)`$ could be paired with a sufficiently high represented binary source, contradicting finite eventual full counts. Similarly an infinite $`h(k)`$ could be paired with a high element in the second positive slot. Pairing terms in $`R(n)=\sum_tg(t)g(n-t)`$ at large odd $`n`$ gives $`2\mid c`$. Pairing at $`n=2t`$ then makes $`g(t)`$ even for all sufficiently large $`t`$. At every sufficiently large $`n`$, each off-diagonal pair of summands contributes a multiple of four because at least one source is high and even; a diagonal summand is the square of an even count. Thus $`4\mid c`$. Finally the number $`B(M)`$ of ordered pairs in $`A`$ with sum $`M`$ is uniformly bounded, since each such pair gives a tuple at $`aM-2b\min A`$ by using two copies of $`\min A`$. This handles large $`M`$; there are only finitely many remaining positive $`M`$. The graph of $`h(k)`$ has an unordered edge $`\{y,z\}`$ labeled by the corresponding $`x`$ when $`ax-b(y+z)=k`$. An edge with $`y=z`$ counts once in the degree. The degree of any vertex $`y`$ is $`g(k+by)`$, so for sufficiently high $`k`$ all degrees are even. A nonempty high graph has at least three distinct labels. With at most two labels, each active vertex would have exactly two neighbors, counting a loop as one. The finite active set would be preserved by reflection through the midpoints of both distinct edge sums, hence by a nonzero translation.

If $`a`$ is even, use odd $`k`$. Then $`b`$ is odd, all edges join opposite parities, and both parities occur in $`A`$ since all large odd targets are represented. Choose $`p,q`$ to be the least members of $`A`$ in the two parities. If $`a`$ is odd and $`A`$ omits $`r_0\bmod a`$, use $`k\equiv-2br_0\pmod a`$. Edges join classes $`r,s`$ with $`r+s=2r_0\bmod a`$. Such classes are distinct if they occur in $`A`$, as a self-pair would have to be $`r_0`$. Eventual coverage implies that some complementary classes both occur. Choose $`p,q`$ to be the least members of $`A`$ in two such classes. Call residuals in the chosen progression loopless. Their graphs are bipartite, including when there are several complementary class pairs. Every high loopless graph has an even number of edges, since summing the even degrees on one side of the bipartition counts each edge once. Thus $`h(k)`$ is a multiple of four there, and a nonempty graph has $`h(k)\ge8`$.

For a fixed high loopless $`k`$, let $`x`$ range over the positive labels of its graph. Write $`M_x=(ax-k)/b`$, and let $`B(M)`$ count ordered pairs with sum $`M`$ in $`A`$. Since the graph is loopless, each $`B(M_x)`$ is even. For arbitrarily large $`u\in A`$ immediately after a sufficiently long gap, the graph of $`h(au-bM_x)`$ has at least $`2B(M_x)+2`$ total degree. Here is a direct count. For each $`y\in A`$ with $`M_x-y\in A`$, the edge with negative pair $`y,M_x-y`$ has label $`u`$. The high fiber $`g(au-by)`$ has a second witness $`(u_y,v_y)`$. The preceding gap of $`u`$ can be taken larger than $`b(y-\min A)/a`$, so $`v_y>y`$ and $`u_y>u`$. This gives $`B(M_x)`$ further ordered edges with first coordinate $`v_y`$ and second coordinate $`M_x-y`$, distinct from the original ordered edges. There is also at least one further edge obtained by a swap. Otherwise $`y\mapsto M_x-y-(v_y-y)`$ would permute the finite set of original $`y`$'s, although its sum is strictly smaller than their sum. Every positive label in this anchored graph is at least $`u`$, since a label below $`u`$ would be within $`b(M_x-2\min A)/a`$ of it. One gap can enforce these requirements simultaneously for all the finitely many labels of the original graph. Such gaps occur arbitrarily far out because bounded additive sum counts imply $`|A\cap[1,X]|=O(\sqrt X)`$.

The residual $`au-bM_x`$ remains in the loopless progression and is high. Its degree sum is a multiple of four, so the $`2B(M_x)+1`$ edges counted in ordered coordinates round up to at least $`2B(M_x)+4`$. Appending the old positive coordinate $`x<u`$ and using both positive orders contributes at least $`2(2B(M_x)+4)`$ tuples at $`au+k`$. These contributions are disjoint between different $`x`$, since the other positive coordinate is at least $`u`$. If the original graph has $`l(k)`$ distinct labels, this proves

```math
c\ \ge\ 4h(k)+8l(k). \qquad (1)
```

The anchored lower bound applies to each fixed sum $`M`$ for which $`B(M)>0`$ and $`au-bM`$ is in the loopless progression. The proof of that bound uses only $`M`$ and the large post-gap choice of $`u`$.

## For $`c\le76`$, every high graph through the two minimal anchors is a four-cycle

Suppose $`c\le76`$. By (1) and $`l(k)\ge3`$, every nonempty high loopless graph has $`h(k)\le 13`$. Its total degree is a multiple of four, hence eight or twelve. A finite even simple bipartite graph decomposes into edge-disjoint cycles of length at least four. A graph with four or six edges must therefore consist of one cycle, of length four or six respectively. All active degrees are two.

For any sum $`M`$ in this progression, the anchored lower bound and $`h\le12`$ give $`B(M)\le4`$. A six-cycle has three labels by (1), since $`4\cdot12+8\cdot4=80`$. Every label occurs on two edges, since there are six edges and no label can occur on more than $`B(M)/2\le2`$. The alternating sum of edge sums around the cycle is zero. Each repeated edge sum must occur once at an odd position and once at an even position. Otherwise some sum occurs twice on one side of the alternating identity and a different sum occurs twice on the other, while the third sum occurs once on each side. Equality would then force the two distinct sums to agree. Adjacent edges cannot have the same sum because the distinct neighbors of a vertex give distinct sums. As each label occurs at opposite parities, its two occurrences must then be three positions apart. The cyclic pattern is therefore $`L_0,L_1,L_2,L_0,L_1,L_2`$.

For every sufficiently large binary source $`t`$ whose negative coordinate is in the class of $`p`$ or $`q`$, a nonempty fiber has exactly two witnesses. For a witness with negative coordinate in the class of $`p`$, use the vertex $`q`$ in the graph of $`h(t-bq)`$. This residual is high and loopless, and the degree at $`q`$ is $`g(t)`$. For the class of $`q`$, use $`p`$ and $`t-bp`$. In the even-$`a`$ case the classes in this paragraph mean parity. Any second witness has negative coordinate in the same class as the first, since $`a`$ divides $`b`$ times the difference of those coordinates.

For all sufficiently large $`x\in A`$, define $`T_p(x)`$ as the other positive coordinate in the fiber of $`ax-bp`$, and $`T_q(x)`$ using $`q`$. These maps strictly increase $`x`$. For example $`a(T_p(x)-x)=b(p_x-p)>0`$, where $`p_x`$ is the alternative negative coordinate, distinct from the minimal $`p`$ and in its class.

Consider the edge $`p-q`$ labeled $`x`$ in the graph at $`k=ax-b(p+q)`$. If its graph is a six-cycle, read its edges in order from $`p`$ towards $`q`$. The successive labels are

```math
x,\quad T_p(x),\quad T_q(T_p(x)),\quad x,\quad T_p(T_q(x)),\quad T_q(x).
```

For example, the second edge uses $`p_x,q`$. The next edge uses $`p_x`$ and the alternate negative witness for the source $`aT_p(x)-bq`$. The same computation backwards from $`p`$ gives the final two labels. The three-periodic pattern implies $`T_q(T_p(x))=T_q(x)`$ and $`T_p(T_q(x))=T_p(x)`$. Strict increase at the arguments on the left would give both $`T_q(x)>T_p(x)`$ and $`T_p(x)>T_q(x)`$. Thus the graph through the two minima is always a four-cycle.

## An increasing grid yields at least ninety-six representations

The four-cycle through $`p,q`$ has the four labels

```math
x,\quad T_p(x),\quad T_q(x),\quad T_p(x)+T_q(x)-x.
```

Uniqueness of the alternative witnesses gives

```math
T_p(T_q(x))=T_q(T_p(x))=T_p(x)+T_q(x)-x.
```

Thus the increment of each map is unchanged by the other. Fix a sufficiently large $`x_0\in A`$. Repeated applications of the maps give $`x_{i,j}=x_0+U_i+V_j\in A`$ for every $`i,j\ge0`$, where $`U_i=T_p^i(x_0)-x_0`$ and $`V_j=T_q^j(x_0)-x_0`$. These sequences strictly increase, and their step sizes are unbounded. Bounded steps in either axis would produce positive lower density along that axis in contradiction with the additive sum bound. The alternate negative witnesses corresponding to the steps in the two directions are

```math
P_i=p+\frac ab(U_{i+1}-U_i),\qquad
Q_j=q+\frac ab(V_{j+1}-V_j).
```

All these values belong to $`A`$, with $`P_i>p`$ and $`Q_j>q`$.

Choose $`i<i'`$ with $`i+1<i'`$ and $`P_i\ne P_{i'}`$. Choose $`j<j'`$ with $`j+1<j'`$ and $`Q_j\ne Q_{j'}`$. For fixed $`i,i',j`$, one can take $`j'`$ arbitrarily large under these conditions, since the increments of $`V`$ are unbounded. Require $`V_{j'}-V_{j+1}>U_{i'+1}-U_i`$. Also require the gap to exceed $`U_{i'+1}-U_i+(b/a)(\max(P_i,P_{i'})-\min A)`$ and to make both $`ax_{i',j'}-bP_i`$ and $`ax_{i,j'}-bP_{i'}`$ sufficiently high for their fibers to have two witnesses.

Use the target

```math
n=a(2x_0+U_i+U_{i'}+V_j+V_{j'})-b(p+q),
```

which is in the eventual range for large $`j'`$. Choose the negative coordinates from any of the nine pairs in $`\{p,P_i,P_{i'}\}\times\{q,Q_j,Q_{j'}\}`$. For $`P_i`$ or $`P_{i'}`$, increase its corresponding $`U`$-index by one; for $`p`$, leave both $`U`$-indices unchanged. For $`Q_j`$ or $`Q_{j'}`$, increase its corresponding $`V`$-index by one; for $`q`$, leave them unchanged. Each advance cancels the increase of its negative coordinate. The two matchings between the resulting $`U`$-indices and $`V`$-indices give two distinct unordered positive pairs. The two columns of either matching are separated by the gap imposed above, and the lower-column entry is different between matchings because the two $`U`$-indices differ. Both positive orders and both negative orders now give $`9\cdot 2\cdot 4=72`$ ordered tuples.

Now fix any of the three choices $`Q\in\{q,Q_j,Q_{j'}\}`$, and denote its resulting lower and upper $`V`$-indices by $`J,J'`$. Use $`Z=x_{i+1,J}`$ and $`W=x_{i',J'}`$ with negative pair $`P_i,Q`$. The high source $`aW-bP_i`$ has an alternative witness $`(W',P')`$, with $`P'\ne P_i`$. Then $`Z,W';P',Q`$ is a tuple at $`n`$. The alternative $`P'`$ is in the class of $`p`$. If $`P'\notin\{p,P_i,P_{i'}\}`$, the tuple is new by its negative coordinates. If $`P'=p`$ or $`P_{i'}`$, the original tuples with that negative pair cannot have used $`Z`$. Their $`U`$-indices were $`i,i'`$ or $`i,i'+1`$, and their upper-column coordinates exceed $`Z`$. Also $`W'`$ is bigger than every lower-column entry under consideration, by the upper-column gap and $`a(W'-W)=b(P'-P_i)\ge b(\min A-P_i)`$. Thus this gives four orders. A second such construction uses $`Z=x_{i'+1,J}`$, $`W=x_{i,J'}`$, and $`P_{i'}`$ in place of $`P_i`$. Its four tuples are new for the same reasons. The two additional families for this $`Q`$ have different smaller positive coordinates, and families for different $`Q`$ have different negative coordinates in the class of $`q`$. In total $`R(n)\ge72+3\cdot2\cdot4=96`$, contradicting $`c\le76`$. Together with $`4\mid c`$, this proves the proposition.

The grid argument needs the four-cycle condition only at $`k=ax-b(p+q)`$ for every sufficiently large $`x\in A`$. This gives uniqueness of the alternatives for $`ax-bp`$ and $`ax-bq`$ by looking at the degrees of $`q`$ and $`p`$ in that graph. In the last counting step, high evenness suffices for the additional witnesses. Thus any example with $`c<96`$ must have arbitrarily large $`x\in A`$ whose graphs through $`p,q`$ are not four-cycles. If $`c=80`$ or $`84`$, (1) shows that each such graph is a six-cycle with four labels. A six-cycle with four labels is compatible with the local cycle conditions. For instance, take the three vertices on the first side at offsets $`0,d,e`$ from $`p`$, and those on the second at offsets $`0,e,d`$ from $`q`$, for positive distinct $`d,e`$ with $`2e\ne d`$. Consecutive edge sums relative to $`p+q`$ can be $`0,d,d+e,2e,d+e,d`$. Taking the offsets divisible by $`a`$ preserves the two residue classes and gives integral positive labels. This local pattern leaves open whether the six-cycles can coexist with an eventual plateau.

## Fixed-step progressions required at $`c=80`$ or $`84`$

Suppose $`c=80`$ or $`84`$ under the loopless residue hypothesis. Fix one high six-cycle through $`p,q`$ with four labels, at a residual $`k_*`$. Each edge sum has at most two edges, by the anchored bound and the upper bound $`h\le 12`$. There are two singleton sums and two double sums $`M_1,M_2`$. The sum $`M_0=p+q`$ is a singleton, since the cycle is contained in the component of the two minimal vertices. For $`i=1,2`$, write the two edges with sum $`M_i`$ as $`(p_1,q_1)`$, $`(p_2,q_2)`$, ordered so that $`p_2-p_1=q_1-q_2=d_i>0`$. Set $`\delta_i=bd_i/a`$. These steps are positive integers because vertices in a fixed side of this component are in the same class modulo $`a`$.

For any sufficiently large $`u\in A`$, anchor each of the four sums $`M`$ of the fixed graph at the residual $`au-bM`$. Every label in all four anchored graphs exceeds every label of the fixed graph, since each is at least $`u+b(2\min A-M)/a`$. Hence their contributions to $`R(au+k_*)`$ are disjoint after appending the corresponding old positive coordinate and counting both orders. If the graph at $`au-bM_0`$ is a six-cycle and both double sums have six-cycles at their anchors, the four contributions give at least $`2(12+12+12+8)=88`$ tuples. This is impossible. Therefore, whenever $`u`$ has a six-cycle through the minimal pair, at least one of the double sums $`M_i`$ has a four-cycle at its anchor. That four-cycle has the two old disjoint edges with sum $`M_i`$, and the other edges have sums $`M_i-d_i`$ and $`M_i+d_i`$. Their labels are $`u-\delta_i,u+\delta_i`$. In particular all sufficiently large $`u`$ whose minimum-pair graphs are six-cycles lie at the center of a three-term progression of one of two fixed steps, and there are infinitely many such $`u`$.

Join elements of $`A`$ separated by either of these two fixed steps. Its connected components have bounded size. Indeed, $`m`$ vertices in a connected subgraph have diameter at most $`(m-1)\max_i\delta_i`$. Their $`m^2`$ ordered sums are distributed over at most $`2(m-1)\max_i\delta_i+1`$ points, and each point has a uniformly bounded count. Thus arbitrarily large connected finite subgraphs are impossible. In each sufficiently high component containing a minimum-pair six-cycle center, take the least such center $`X_1`$ and choose a progression $`X_0,X_1,X_2`$ of step $`\delta_i`$ given above. Its predecessor $`X_0`$ has a minimum-pair four-cycle by minimality. Infinitely many components admit the same choice of step $`\delta`$.

Choose another such progression $`Y_0,Y_1,Y_2`$ with the same step, taken above all labels of the three minimum-pair graphs at $`X_0,X_1,X_2`$. At $`n=a(X_0+Y_2)-bM_0`$, consider the tuples fixing one of $`X_0,X_1,X_2`$ and the tuples fixing one of $`Y_0,Y_1,Y_2`$. Each family has at least $`2(8+12+8)=56`$ tuples from the three minimum-pair graphs at the complementary positive coordinates. Within one family the three contributions are disjoint, since each uses exactly one low positive coordinate and the other is high. This follows for the high graphs because their only component contains the two minima and no negative sum in that component is below $`M_0`$. Write $`w_\ell=B(M_0+\ell a\delta/b)`$ for $`\ell=1,2`$. The intersection of the two families consists precisely of positive pairs $`X_r,Y_s`$ with $`r+s\ge2`$ and the corresponding negative pairs. For $`r+s=2,3,4`$ there are respectively three, two and one choices of the pair, with negative counts $`2,w_1,w_2`$. The two positive orders give intersection size $`12+2(2w_1+w_2)`$. Thus the union has at least $`100-2(2w_1+w_2)`$ tuples.

The four-cycle at $`X_0`$ contains the labels corresponding to $`w_1,w_2`$ whenever those counts are positive, because $`X_1,X_2\in A`$. Its four edge sums relative to $`M_0`$ are $`0,\lambda,\mu,\lambda+\mu`$ with $`\lambda,\mu>0`$. A sum can occur twice only if the two middle sums coincide. It follows that $`w_1=4`$ forces $`w_2=2`$, and $`w_2=4`$ forces $`w_1=0`$. All remaining cases except $`(w_1,w_2)=(4,2)`$ give at least $`88`$ tuples, already too many. In the surviving case the union gives at least $`80`$; if either $`X_2`$ or $`Y_2`$ also has a minimum-pair six-cycle the count increases by another eight. For either candidate $`c`$, the repeated progression step must therefore give $`(w_1,w_2)=(4,2)`$, and its far endpoints have four-cycles.

For these progressions $`T_p(X_0)=T_q(X_0)=X_1`$ and $`T_p(X_1)=T_q(X_1)=X_2`$, by the four-cycle at $`X_0`$ with its repeated middle sum. That conclusion describes the surviving local six-cycle configuration. It does not force the pair of maps to commute at all later points.
