# All line graphs: calibrated transport forces uniformly bounded spheres

Proof-checked research draft, 17 December 2026. This removes the girth, regularity and bipartiteness restrictions of the earlier line-graph notes. It uses a midpoint potential and ratios of geodesic probabilities, not a new assumption on the curvature of the underlying graph. Priority remains provisional.

**Theorem.** Let $H$ be any connected simple graph, finite or infinite, of maximum degree at most $D<\infty$, and put $G=L(H)$. Suppose the half-lazy simple random walk on $G$ has nonnegative Ollivier curvature along every edge. Then every sphere of $H$ has cardinality at most $W=D^{(2D-2)(4D-1)}$ for $D\ge2$, uniformly in root and radius. Every sphere of $G$ has cardinality at most $2DW$. In particular both graphs have linear upper growth and counting-measure doubling, with constants depending only on $D$. The same conclusion holds if half-laziness is replaced everywhere by any one fixed idleness $0\le\alpha<1$. No condition on triangles, squares, pentagons or the degrees of individual vertices of $H$ is needed.

Components with at most one edge are immediate (there may be no line vertices). In all other cases $D\ge2$ and all degrees in $G$ lie between $1$ and $2D-2$. Write $Q_e$ for the half-lazy probability law at a line vertex $e$, positive on $e$ and every neighbor, and $\delta(e)=\sum_s Q_e(s)h(s)-h(e)$ for the drift of a function $h$ to be specified.

## 1. Midpoint height and flat transport

Fix a root $o$ of $H$ and write $l(x)=d_H(o,x)$. Set
\[
 h(xy)=\frac{l(x)+l(y)+1}{2}\quad(xy\in V(G)).
\]
This is $1$-Lipschitz for the line metric: for incident edges the two nonshared endpoints are at distance at most two in $H$. An edge of $H$ between layers $i-1,i$ has integer height $i$; one within layer $i$ has half-integer height $i+1/2$. Call the former radial and the latter horizontal.

When $e,f$ are adjacent in $G$ with $h(f)=h(e)+1$, nonnegative curvature gives
\[
 1+\delta(f)-\delta(e)
 =\sum_{s,t}\pi(s,t)\big(h(t)-h(s)\big)
 \le\sum_{s,t}\pi(s,t)d_G(s,t)\le1
\]
for an optimal coupling of $Q_e,Q_f$. It exists because both supports are finite. In particular $\delta(e)\ge\delta(f)$, and if equality holds, every pair with positive mass satisfies
\[
 h(t)-h(s)=d_G(s,t). \tag{1}
\]
A radial edge can only be paired with a radial edge in this equality, since graph distances are integers.

For a vertex $v$ of $H$ write $\mathcal P(v)$ and $\mathcal F(v)$ for its neighbors in the preceding and following layers, and $p(v),f(v)$ for their cardinalities. Take a geodesic segment $z,y,x$ on layers $i-2,i-1,i$, where $i\ge2$, and $e=zy$, $f_*=yx$. We claim
\[
 \delta(e)=\delta(f_*)\quad\Longrightarrow\quad
 \mathcal F(z)=N_H(z)\cap N_H(x)=\mathcal P(x). \tag{2}
\]
Common neighbors are necessarily in layer $i-1$. For the reverse inclusions, all **radial** members of the two supports are in the following lists, including the centers themselves (duplication does not matter):
\[
\begin{array}{c|c|c}
 \text{height}&Q_e\ \text{sources}&Q_{f_*}\ \text{targets}\\ \hline
 i-2& z v,\ v\in\mathcal P(z)& \\
 i-1& z v,\ v\in\mathcal F(z);\ yv,\ v\in\mathcal P(y)& yv,\ v\in\mathcal P(y)\\
 i& yv,\ v\in\mathcal F(y)& yv,\ v\in\mathcal F(y);\ xv,\ v\in\mathcal P(x)\\
 i+1&& xv,\ v\in\mathcal F(x).
\end{array}
\]
Every other supported edge is horizontal and unavailable for a radial partner by (1).

Suppose $w\in\mathcal P(x)$ is not adjacent to $z$; in particular $w\ne y$. The positive-mass target $xw$ has height $i$. A height-$i$ source would have to be identical, impossible because $w\ne y$. A height-$(i-1)$ source would have to be incident, which the list and layers allow only for $zw$ (excluded) or an edge at $y=w$ (excluded). A height-$(i-2)$ source $zv$ would need line distance two, hence an intermediate root edge joining one endpoint of $zv$ to one of $xw$. The pairs $z,x$ and $v,x$ and $v,w$ have layer gaps at least two; the only possibility would be $zw$, again excluded. Thus the target cannot receive its positive mass.

Conversely, suppose $u\in\mathcal F(z)$ is not adjacent to $x$, so $u\ne y$. The positive-mass source $zu$ has height $i-1$. A height-$(i-1)$ target cannot coincide with it because $u\ne y$. A height-$i$ target could be incident only via $xu$ or $u=y$, both excluded. A height-$(i+1)$ target $xv$ would require an edge joining the endpoint pairs, but $z,x$ and $z,v$ and $u,v$ are at layer gaps at least two and $ux$ is absent. This source cannot be transported. These contradictions prove (2). In particular $f(z)=p(x)$ for every such flat step, regardless of the sizes of the horizontal neighborhoods.

## 2. A bounded product along every geodesic

On a radial edge at line degree $M$, $\delta$ is of the form $a/(4M)$ for an integer $|a|\le2M$, since the ordinary neighbor height increments are half-integers in $[-1,1]$. Thus the number of drift values is at most
\[
 N=\sum_{M=1}^{2D-2}(4M+1)=(2D-2)(4D-1).
\]
Along any rooted geodesic $(v_0=o,\ldots,v_r)$ the $r$ radial edges have nonincreasing drifts. At most $N-1$ of the $r-1$ comparisons are strict, while all others give $f(v_{i-2})=p(v_i)$ by (2). Hence for $r\ge1$,
\[
 \frac{\prod_{j=0}^{r-1} f(v_j)}{\prod_{j=1}^r p(v_j)}
 =\frac{f(v_{r-1})}{p(v_1)}
   \prod_{i=2}^r\frac{f(v_{i-2})}{p(v_i)}
 \le D^N=W. \tag{3}
\]
All denominators and numerators in this path product are positive. The shift by **two** in (2) leaves just the one displayed endpoint factor; $r=1$ also satisfies (3).

Start at $o$ and move outwards by a uniform choice from $\mathcal F$ until reaching depth $r$ or stopping early if no outward neighbor exists. Each length-$r$ geodesic has probability $\prod_{j=0}^{r-1}1/f(v_j)$ in this procedure, with total mass at most one. In reverse, from each fixed endpoint of depth $r$, choose a uniform parent at every step. This reaches $o$ after exactly $r$ steps and gives the same paths probabilities $\prod_{j=1}^r 1/p(v_j)$ with sum one **for each endpoint separately**. The reverse-to-forward probability ratio on any path is (3). Summing proves $|S_H(o,r)|\le W$. The radius-zero assertion is immediate.

## 3. Line graph and doubling

For distinct edges $e,g$ of $H$, $d_G(e,g)$ is one plus the minimum distance in $H$ between their endpoint sets. One direction joins the endpoint sets by a shortest path; the converse follows by walking between consecutive shared vertices of a shortest incident-edge chain. Hence each line edge-vertex at distance $r\ge1$ from $e=xy$ is incident to a vertex from $S_H(x,r-1)\cup S_H(y,r-1)$. This gives $|S_G(e,r)|\le2DW$. Any connected graph with sphere bound $M\ge1$ has $|B(v,s)|\le1+M\lfloor s\rfloor$. Unless the inner ball is already the whole graph it contains at least $\lfloor s\rfloor+1$ points along a geodesic, while $|B(v,2s)|\le1+M(2\lfloor s\rfloor+1)\le2M(\lfloor s\rfloor+1)$. This proves the asserted counting doubling for arbitrary real radii. In particular a bound on the maximum degree of $G$ alone suffices by $d_H(x)-1\le d_G(xy)$ at any incident edge.

**Other fixed idleness.** In the theorem's extension take $Q_e$ to have mass $\alpha$ at $e$ and mass $(1-\alpha)/M$ at each line neighbor, for the same fixed $\alpha$ at all vertices. The drift values become $(1-\alpha)a/(2M)$ with the same integer bounds on $a$ and the same cardinality bound. The coupling proof is unchanged: for $\alpha=0$ omit self-mass from the support table; the contradictory source $zu$ and target $xw$ are always proper neighbors of their respective centers and retain positive mass for every $\alpha<1$.

## 4. Scope and prior comparison

The curvature assumption concerns the half-lazy walk on the **line graph**, not the simple walk on the underlying graph. The proof exploits the incidence description in a root graph. It does not cover all bounded-degree graphs of nonnegative Ollivier curvature. For general graphs, [Bai–Cheng–Hua](https://arxiv.org/abs/2612.08697) prove uniform polynomial volume growth and explicitly distinguish the open doubling question in [§6](https://arxiv.org/pdf/2612.08697#page=12); [Ding–Liu–Zhou, Theorem 2.1](https://arxiv.org/pdf/2612.15157#page=2) obtain polynomial volume growth for weakly reversible Markov kernels under their stated assumptions. The assertion here for the line-graph subclass is a uniform **sphere** bound, yielding both linear upper growth and relative volume doubling. [Chen–Liu–Zhang, Lemmas 3.2–3.3](https://arxiv.org/pdf/2602.10396#page=9) study positive-curvature restrictions on line graphs of regular roots of girth at least five and the strongly regular Moore cases. Their applicable local obstruction excludes strictly positive curvature on every line edge for such regular roots of diameter at least three; it does not exclude the flat steps used here. The path argument above applies with arbitrary triangles and nonconstant degrees.