# The minimum booksize function across high-density Turán intervals

Write $\beta(n,m)$ for the least possible maximum number of triangles through one edge in a graph with $n$ vertices and $m$ edges. This function was studied by Erdős, Faudree and Rousseau in 1994, as described by [Bollobás and Nikiforov, §§1–2](https://arxiv.org/abs/math/0405080). A standard lower bound is $\beta(n,m)\ge 4m/n-n$. Indeed the number of common neighbors of two adjacent vertices is at least their degree sum minus $n$, and the average degree sum over edges is at least $4m/n$.

**Theorem.** Uniformly for large integers $r$, $n\ge r^8$ and
$$
 1-\frac1r\le\frac{2m}{n^2}\le 1-\frac1{r+1},
 \qquad w=r\sqrt{\frac{2m}{n^2}-1+\frac1r},
$$
we have
$$
 \boxed{\displaystyle
 \frac{\beta(n,m)}n = \frac{4m}{n^2}-1
    + \frac{w(1-w)(3+w)}{r^3}+O(r^{-3-1/4}).}                      \tag{1}
$$
In particular this gives the first nonzero correction throughout the interior of every high-density Turán interval, uniformly on compact subintervals in the rescaled density. The error is absolute. It need not resolve the smaller correction near either endpoint. The [jump result](p7e-turan-thresholds.md) is sharper right above a threshold, in a fraction $O(r^{-2})$ of the interval.

The proof views the complement as a collection of near-cliques. The difficult part is that the leftover vertices may comprise several more clusters of order $n/r$. A second decomposition, followed by concave minimization with the sum of squared sizes fixed, shows that only one fractional cluster is needed at the precision of (1).

The [stability argument](supporting/densebooks/STABILITY.md) describes the fractional class and the crossing edges of near-extremizers away from the endpoints.

## 1. Construction

Throughout set $d=1/r$, $D=1-d$, $A=1-2d$, $\delta=w^2d^2$ and $h=d-\delta$. All masses are fractions of $n$, and all multiple integrals count ordered tuples with replacement. Let
$$
 g=(A+2\delta)/D,\qquad
 t=\frac{D-g+\sqrt{(D-g)^2+D\delta}}D .
$$
Thus $g-D=(2\delta-d^2)/D$, $t=wd+O(d^2)$ and
$$
 D(1-t)^2+2tg=D+\delta.
$$
The positive solution $t$ increases in $\delta$ because
$(2Dt+2(g-D))t'=1-4t/D>0$.
At $\delta=d^2/(1+d)$ one has $t=d/(1+d)$ and $g=1-t$. Thus $u=g/(1-t)\le1$.

Use a balanced complete $r$-partite graph on mass $1-t$ and an independent set on mass $t$, joining the two by independent edges of probability $u$. The limiting normalized codegrees on crossing edges and core edges are respectively $Dg=A+2\delta$ and $f=A(1-t)+tu^2$. Expanding uniformly in $0\le w\le1$ gives
$$
 \begin{aligned}
 f-A-2\delta
 &=t\left[d^2+(2D-4)(g-D)+2D(D-1)t+3D^2t^2+O(d^3)\right]\\
 &=d^3 w(3-2w-w^2)+O(d^4).
 \end{aligned}
$$
The first line uses $\delta=Dt^2+2t(g-D)$.

For finite $n$, when $1-u\ge d^{7/2}$ round the part sizes to integers with errors at most one, and increase $u$ by $d^{7/2}$. The edge density then has expected surplus $\Omega(d^{11/2})$, since $t\gg d^2$ and the rounding error is $O(r/n)$. For each pair in different core parts or crossing to the independent set, the codegree is a sum of independent bounded contributions from other vertices, with mean changed in normalized units by $O(d^{7/2}+r/n)$. Hoeffding's inequality and a union bound give simultaneously at least $m$ edges and all required codegree bounds with an additional $O(d^{7/2})$ error. Indeed $nd^7\gg\log n$ and $n^2d^{11}\to\infty$. Delete excess edges.

If $1-u<d^{7/2}$ then $t$ differs from $d/(1+d)$ by at most $d^{7/2}$, since both $t$ and $g$ increase and their endpoint sum is one. In particular $0\le d^2/(1+d)-\delta=O(d^{7/2})$. To allow for rounding of part sizes at the upper endpoint, apply the preceding random construction at $r+1$ and surplus zero. Its starting $t$ is of order $d^2$ and $1-u$ is of order $d$, so the probability increase is available. The same concentration estimates apply since $n\gg(r+1)^8$. This attains at least the endpoint density with booksize at most $1-2/(r+1)+O(d^{7/2})$ in normalized units.

## 2. A core in the complement

Take an extremal graph $G$, write $b$ for its booksize divided by $n$, and set $c=b-(1-2h)$. Put $\epsilon=d^{1/4}$ and $v=w+\epsilon$. By the upper bound $0\le c=O(vd^3)$. In the complement $H$ **including every loop**, write $N(x)$ for a neighborhood, $d_x=h+e_x$ for its mass and $p_{xy}=|N(x)\cap N(y)|$. The mean of $e$ is zero. On every nonedge of $H$ we have
$$
                   p_{xy}\le e_x+e_y+c .                            \tag{2}
$$
In particular $e_x\ge-O(d^3)$ everywhere. Indeed if the minimum is $-z$, the nonneighbors of a minimizing vertex have $e_y\ge z-c$, so $0\ge(1-2h+2z)z-c$. Thus $\int |e_x|\,dx=O(vd^3)$, keeping the factor $v$ in the same argument.

Set $L=\{e_x\le \epsilon d^2\}$ and $M=\{e_x\le d^{3/2}\}$. Then $|L^c|=O(vd/\epsilon)$ and $|M^c|=O(d^{3/2})$. The ordered measure of missing pairs in $N(x)$ satisfies
$$
 B_x=\int_{N(x)}(d_x-p_{xy})\,dy
    =\int_{N(x)^c}p_{xy}\,dy+\int_{N(x)}(e_x-e_y)\,dy
    \le (e_x)_++O(d^3).                                            \tag{3}
$$
The identity counts edges between $N(x)$ and its complement, with the correction for the degree difference. The bound follows from (2) and the $L^1$ estimate on $e$.

For each $x\in L$ put $C(x)=\{y\in M:p_{xy}\ge d/2\}$. This contains $x$ and lies in $N(x)$ by (2). All but $O(\epsilon d)$ mass of $N(x)$ consists of $z\in M$ with $p_{xz}\ge 0.9d$, by (3). Every such $z$ is adjacent to every $y\in C(x)$, since their intersections with $N(x)$ overlap in at least $0.3d$, contradicting (2) for a nonedge. Hence $C(x)$ is a clique, as any two of its members have at least $d-O(\epsilon d)$ common neighbors in $M$ and (2) applies again. Two such cliques meeting at $y$ overlap in $d-O(\epsilon d)$ mass since both lie in $N(y)$. Every vertex of either then has at least $d/2$ common neighbors with both centers, so the two cliques coincide.

Write the distinct cliques as $C_i$, their sizes as $s_i$, their number as $k$, and their union as $C$. Set
$$
 X=C^c,\qquad |X|=ad,\qquad a=O(1/\epsilon),\qquad
 d-O(\epsilon d)\le s_i\le h+\epsilon d^2 .
$$
For $x\in M\setminus C_i$, at least one member of $C_i$ is nonadjacent to $x$ or else $x$ would belong by the definition using its center. Thus
$$
                      |N(x)\cap C_i|=O(d^{3/2})                    \tag{4}
$$
by (2). If $x,y$ belong to different cliques, (4) and $|N(x)\setminus C_i|=O(\epsilon d)$ for $x\in C_i$ imply $p_{xy}=O(\epsilon d)$. Consequently the ordered edge mass $Q$ between different cliques is $O(d^2)$, by (3) integrated over $x$.

We need a bound on the sizes more precise than their individual errors:
$$
 \sum_i s_i(d-s_i)=O(d^2/\epsilon),\qquad
 \sum_i(d-s_i)^2=O(\epsilon d^2),\qquad
 k=r+j,\quad j=O(1/\epsilon).                                     \tag{5}
$$
For the first bound sum the degrees outside each clique. The total is at most $Q+\int_X d_x\,dx=O(d^2/\epsilon)$, and replacing $d_x$ by $d$ costs $O(d^2)$. The positive excesses $s_i-d$ are at most $\epsilon d^2$, so $\sum_i|d-s_i|=O(d/\epsilon)$. This proves the assertion on $k$ since $\sum_i s_i=1-ad$. For the squares, let $Q_i$ be the mass of edges from $C_i$ to other cliques. By (4) the edge mass between $C_i$ and $X$ is at most
$O(d^{5/2})$. To see this, the portion from $M^c$ is at most $s_i|M^c|$. For $x\in X\cap M$ average (2) over the nonneighbors in $C_i$, of mass at least $d/2$ by (4). Since every such nonneighbor shares all of $N(x)\cap C_i$ with $x$, we get
$$
 |N(x)\cap C_i|\le e_x+c+2d^{-1}\int_{C_i}|e_y|\,dy.
$$
Integration over $X\cap M$ thus costs only $O(d^3/\epsilon)$.
Using $d_x\ge d-O(d^2)$ gives
$$
 (d-s_i)_+\le Q_i/s_i+O(d^{3/2}).
$$
Multiply by $(d-s_i)_+$ and sum, using $\max_i |d-s_i|=O(\epsilon d)$ for the first term and the absolute sum bound for the second. This gives $O(\epsilon Q+d^{5/2}/\epsilon)=O(\epsilon d^2)$, and the negative deviations satisfy the same estimate.

## 3. Accounting for the exceptional vertices

On $Y=X\cap M$ use the rescaled measure $d\nu=dx/d$. Define
$$
 q_x=|N(x)\cap Y|/d,\qquad p=\int_Y q_x\,d\nu(x).
$$
Here $0\le q_x\le1+O(\sqrt d)$, $\nu(Y)=a+O(\sqrt d)$, and
$|N(x)\cap C|=d(1-q_x)+O(d^{3/2})$ for $x\in Y$. Counting all edges of $H$ gives
$$
 \begin{aligned}
 h&=\sum_i s_i^2+Q+2\int_X d_x\,dx-|E_H(X)|,\\
 Q/d^2&=p+j-w^2-d^{-2}\sum_i(d-s_i)^2+O(\epsilon^2).                                      \tag{6}
 \end{aligned}
$$
Indeed $|E_H(X)|$ denotes ordered edge mass, which equals $d^2p+O(d^{5/2})$ since $\int_{M^c}d_x\,dx=O(d^{5/2})$. Also $\int_X d_x\,dx=ad^2+O(d^3/\epsilon)$ and by (5)
$\sum_i s_i^2=2d(1-ad)-kd^2+\sum_i(d-s_i)^2$. In particular $p+j\ge w^2-O(\epsilon^2)$.

We claim
$$
 \int_X e_x\,dx\ge d^3\int_Y(1-q_x^2)\,d\nu(x)-O(\epsilon d^3).        \tag{7}
$$
Integrate (2) over **nonedges from $Y$ to $C$**. Its right side is at most $\int_X e_x\,dx+O(d^4/\epsilon)$ since $\int|e|=O(d^3)$, $|X|=O(d/\epsilon)$ and $e_x>0$ on $X$. To lower-bound the left side, count common neighbors.

* Each edge from $Y$ to a vertex in $C_i$ gives at least $s_i-O(d^{3/2})$ nonedges from its $Y$ endpoint to $C_i$ having the other endpoint as common neighbor, by (4). The total is at least $d^3\int_Y(1-q_x)\,d\nu(x)-O(\epsilon d^3)$. Indeed each $C_i$ receives $O(d^{5/2})$ such edge mass, and $\sum_i|s_i-d|=O(d/\epsilon)$.
* Each common neighbor $x\in Y$ contributes $d q_x |N(x)\cap C|$ before excluding edges between its neighbors. The integrated overcount is at most $\int_C |N(y)\cap Y|^2\,dy$, which is $O(\epsilon d^3)$ since for $y\in C_i$ the integrand is at most $(|d-s_i|+d^{3/2})^2$ and (5) holds. This gives another $d^3\int_Y q_x(1-q_x)\,d\nu(x)-O(\epsilon d^3)$.

Adding proves (7).

Now integrate (2) over **nonedges inside $C$**. Its right side is at most
$$
 c-2\int_X e_x\,dx+O(d^4/\epsilon),
$$
since $\int_C e=-\int_X e$, and for each core vertex the omitted mass is $O(d/\epsilon)$. To lower-bound the left side, count common neighbors separately.

* A vertex $x\in C_i$ contributes at least $2(s_i-O(d^{3/2}))|N(x)\cap(C\setminus C_i)|$, using pairs with one endpoint in $C_i$ and (4) for the other. The total is at least $2dQ-O(\epsilon d^3)$.
* A vertex $x\in Y$ contributes $|N(x)\cap C|^2$ minus the ordered edges in this neighborhood. Those within classes cost $O(d^{3/2}|N(x)\cap C|)$ by (4). Across classes the integrated loss is at most $Q\cdot O(\epsilon d)$ by the bound on $p_{yz}$ for $y,z$ in different classes. Thus this contribution is at least
$d^3\int_Y(1-q_x)^2\,d\nu(x)-O(\epsilon d^3)$.

Combining with (6) and (7), the linear terms in $p$ cancel and give
$$
 \frac{c}{d^3}\ge 2j-2w^2+\int_Y(3-q_x^2)\,d\nu(x)-O(\epsilon).
                                                                    \tag{8}
$$

## 4. A second decomposition and a scalar minimization

In $H[Y]$ with measure $\nu$, the mass $W$ of ordered triples inducing a two-edge path with the middle vertex specified is $O(v^2\epsilon^3)$. Indeed $\nu(Y)\le |L^c|/d=O(v/\epsilon)$, so integrating (2) over the possible endpoints gives
$$
 W\le d^{-3}\left(2|Y|\int_Y |e_x|\,dx+c|Y|^2\right)=O(v^2 d/\epsilon).
$$

We can edit $O(v\epsilon)$ ordered edge mass in this measure to turn $H[Y]$ into a disjoint union of cliques. While the remaining ordered edge mass exceeds $v\epsilon$, choose a vertex and remove its closed neighborhood as one clique. The cost of the step consists of adding all missing ordered pairs in that neighborhood and deleting all ordered edges between it and the remainder. Integrated over possible choices of center, this cost is at most $3W$ by counting the three possible positions of the center in a two-edge path. The integral of the neighborhood size exceeds $v\epsilon$. Thus we can choose a center whose cost is at most $3W/(v\epsilon)$ times its neighborhood size. Sum over disjoint steps using $\nu(Y)=O(v/\epsilon)$, then delete all nonloop edges left and take singleton cliques. This proves the edit bound.

All clique sizes are at most $1+O(\sqrt d)$ as the original degrees have this bound. Since the $L^1(\nu)$ change of degrees is $O(v\epsilon)$, if $\lambda_i$ denote the clique masses truncated above at one, then
$$
 p=\sum_i\lambda_i^2+O(v\epsilon),\qquad
 \int_Y(3-q_x^2)\,d\nu(x)=\sum_i(3\lambda_i-\lambda_i^3)+O(\epsilon).
$$
The truncations cost $O(v\sqrt d/\epsilon)$ because at most $O(v/\epsilon)$ cliques can have mass above one.

Define $P(x)=3\sqrt x-x^{3/2}$ on $[0,1]$ and extend it to the real line by $P(x+1)=P(x)+2$. The extension is continuous and nondecreasing. By concavity of $P$ on the unit interval,
$$
 \sum_i (3\lambda_i-\lambda_i^3)\ge P\left(\sum_i\lambda_i^2\right).
$$
Indeed, holding the sum of any two fractional squares fixed, the minimum is attained with at least one of the squares zero or one. Repeat until at most one fractional square remains. By (6), $j+\sum_i\lambda_i^2\ge w^2-O(v\epsilon)$. Since $v=w+\epsilon$, decreasing the argument of $P$ from $w^2$ by $O(v\epsilon)$ costs only $O(\epsilon)$. Indeed for $w=O(\epsilon)$ use the $1/2$-Hölder bound near zero, and otherwise use the derivative bound $O(1/w)$ above $w^2/2$ up to $w^2$. Thus the integer shift rule and (8) yield
$$
 c/d^3\ge P(w^2)-2w^2-O(\epsilon)
 =w(1-w)(3+w)-O(d^{1/4}).
$$
This proves (1).

## Scope and comparison

The parameter comes from P. Erdős, R. Faudree and C. Rousseau, *Extremal problems and generalized degrees*, Discrete Math. 127 (1994), 139–152. See also [Khadžiivanov](https://zbmath.org/721637) on bounds for the largest number of triangles through an edge. [Yan and Zhan](https://arxiv.org/abs/2010.09973) study the different regime of a bounded difference between the order and number of pages. Formula (1) is an asymptotic expansion over the full high-density range. Exact values at fixed density and the intermediate-density regime remain open. It extends our separate jump calculation. I checked the two comparison repositories and searched DataCite including dissertation and arXiv records, zbMATH, Zenodo, GitHub README metadata and accessible Crossref results under variants of booksize, book number, Turán, maximum number of triangles with a common edge and Edwards. I found no matching profile. Some Crossref and OpenAlex requests were rate limited and the older literature was incompletely accessible. These checks do not establish priority.

The [exact limiting formula](supporting/densebooks/EXACT.md) identifies the limit for every sufficiently large fixed $r$ when $0\le w\le1-\epsilon$ above the threshold, with the required lower bound on $r$ depending on $\epsilon$.
