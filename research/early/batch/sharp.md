# Bounded error for four and five extra items

With $R=\sqrt{(s-1)k}$, $k\to\infty$ and $m-k\ge R$, we have
$$
 N(m+s,k,m)=m+k+2R+\lambda_s\sqrt R+O(1),\qquad
 \lambda_4=4/3,\quad\lambda_5=2.
$$
This strengthens [the weighted formula](four.md) for $s=4,5$. We use its notation. All error constants are absolute since only these two values of $s$ occur.

## An upper construction with finitely many secondary items

Choose $j,t,v,q$ as in the weighted construction. Use $2s$ individual items, and take as primary graph a complete bipartite graph with parts of size
$$
 u=s\left\lceil\frac{\sqrt{v/q}}{s}\right\rceil=\sqrt R+O(1).
$$
All $2u$ primary groups have size $w=\lfloor q/3\rfloor$ for $s=4$ and $w=1$ for $s=5$. The remaining $v-2s-2uw$ items go in $p=\lceil(v-2s-2uw)/q\rceil$ bulk groups as before. Use the same tree, bulk and individual servers as in the weighted construction, assigning distinct bipartite edges to the bulk groups.

Replace the primary triples as follows. In each part of the primary graph place a cycle through all $u$ vertices. Color its edges cyclically with $s$ distinct colors in periodic order, using disjoint color sets for the two parts. Identify colors with the $2s$ individual items. Each cycle edge gives a triple server storing its color and one designated item of each incident primary group. The number of primary triples is still $2u$, and total storage is
$$
 m+k+j+p+2u+s(s-1)
 =m+k+2R+\lambda_s\sqrt R+O(1).
$$

After completing touched groups, let $i$ individual items and $x,y$ primary groups from the two parts be included. Consider the graph of cycle edges with included ends and included colors. Its edge count is at most $x+y$, so if $i\ge s$ the individual servers alone ensure sufficient deficiency. For $i<s$ this graph consists of paths including isolated vertices. Let $d$ count paths, and let $a,b$ count included colors from the first and second cycle, so $a+b=i$. Paths in the first part have at most $a+1$ vertices by periodicity, and those in the second part at most $b+1$. The deficiency before counting bulk groups is $i+d$. Any violation with $l$ included bulk groups would therefore require
$$
     d\le s-1-i,\qquad l\le s-1-i-d+xy.                             \tag{4}
$$
With $i=0$ the weighted argument applies directly. Assume $1\le i<s$.

If $s=4$, then $d\le2$. If both parts are represented then $d=2$, $i=1$, and $x+y\le3$, $xy\le2$. Thus $(x+y)/3+l\le3$. If exactly one part is represented then $x+y\le(i+1)d$ and $(x+y)/3+l\le (i+1)d/3+3-i-d\le3$. The bound also holds when neither is represented. Thus at most $i+3q<t$ items can be present.

If $s=5$, then $d\le3$. With both parts represented, either $d=2$, giving $xy\le(a+1)(b+1)$ with $i\le2$, or $d=3$, giving $xy\le2(a+1)(b+1)=4$ since $i=1$. In each case $xy\le i+d$. Hence $l\le4$ in all cases. Also $i+x+y\le i+(i+1)(4-i)\le8$. Now the size bound $i+x+y+4q<t$ follows. This proves feasibility.

## A bounded loss in the graph estimates

Suppose a graph satisfies (1) of the weighted proof, with vertex costs at least $1/3$, total cost $C$ and $M$ edges. Then
$$
 M\le C^2/\lambda_s^2+O(C).                                         \tag{5}
$$
For $s=4$ the cheapest-neighbor proof there already gives (5) after removing costs below $1/2$ and $O(C)$ edges.

For $s=5$, let $b$ vertices have cost one and $l$ vertices have smaller cost. There are at most $b(b+1)/4$ edges on the former vertices as before. No pair among the latter can have two common neighbors in the full graph, as this would place the pair on a four-cycle. If $d_v$ counts neighbors of $v$ among these $l$ vertices, then $\sum_v\binom{d_v}{2}\le\binom l2$. Cauchy-Schwarz gives $\sum_v d_v\le b+l+l\sqrt{b+l}$. Since $b+l\le3C$ and $b\le C-l/3$, the count of all edges is at most
$$
 \frac{b^2}{4}+O(C)+l\sqrt{3C}
 \le \frac{C^2}{4}-\frac{Cl}{12}+O(C)+l\sqrt{3C}
 \le \frac{C^2}{4}+O(C),
$$
proving (5).

## Charging the discarded edges

Start from the necessity proof for (2) with the same $h,j,Q,z,T,B$. Put $X=j+s-1$. We have $X\sim h\sim R$, $B=O(\sqrt R)$, $T=O(\sqrt R)$, and
$$
 N\ge m+k+2R+\frac{(X-R)^2}{X}+T+B-O(1),\qquad h\ge R^2/X.         \tag{6}
$$
Indeed $j+(v-z)/Q\ge X+R^2/X-O(1)$ and $T=h-(v-z)/Q$.

Take $\epsilon=K/\sqrt R$ where $K$ is a sufficiently large absolute constant fixed below. Call a tree medium when $\epsilon<1-w_i/Q<1/3$, and let $L$ be their number. There are $O(\sqrt R)$ trees of cost at least $1/3$, and $L\le C_0 R/K$ for an absolute $C_0$ since negative costs have bounded total magnitude. Choose $K$ large enough that there are at least $R/2$ heavy trees. The heavy-tree padding arguments in the weighted proof only require at least $s$ heavy trees. They still give, after removing medium vertices, a simple graph with
$$
 M\ge h-O(\sqrt R)-O(L)
$$
edges. Indeed we lose at most $s+B$ in passing from $h$ to triples, and then at most a constant times the number of light trees in all subsequent discards. These constants are independent of $K$. Raise retained costs by $(s-1)\epsilon$ capped at one, as before. Their total $C$ satisfies
$$
 C\le T-KL/\sqrt R+O_K(1).
$$
By (5), $C\ge\lambda_s\sqrt M-O(1)$. Since $\sqrt h\ge\sqrt R/2$ eventually, subtraction of square roots gives
$$
 T\ge\lambda_s\sqrt h+(K-C_1)L/\sqrt R-O_K(1)
$$
for an absolute $C_1$ independent of $K$. Fix $K>C_1$ also satisfying the preceding requirement, so $T\ge\lambda_s\sqrt h-O(1)$.

Finally $\sqrt h\ge R/\sqrt X\ge\sqrt R-(X-R)/(2\sqrt R)$ by convexity. In (6) the linear loss in $X-R$ is absorbed up to a bounded error by $(X-R)^2/X$, since $X\sim R$. This gives the asserted lower bound. $\square$
