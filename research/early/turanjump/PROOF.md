# Jumps in the minimum booksize function above Turán densities

Research draft. Let $\beta(n,m)$ be the minimum possible maximum edge codegree among $n$-vertex simple graphs with $m$ edges, and let $t_r(n)$ denote the number of edges of the balanced complete $r$-partite graph. The function is due to Erdős, Faudree and Rousseau (1994), as recorded by [Bollobás and Nikiforov, §§1–2](https://arxiv.org/abs/math/0405080). At $m=(1-1/r)n^2/2$ the classical Khadžiivanov bound on booksize is $(1-2/r)n$, attained when $r\mid n$ by the Turán graph. We ask how the value changes with the very next edge.

**Proposed theorem.** For every sufficiently large fixed integer $r$,
$$
 \lim_{n\to\infty}\frac{\beta(n,t_r(n)+1)}{n}
 =1-\frac2r+\frac{6+O(1/r)}{r^4}.
$$
More precisely we give an exact formula for the limit, including an interval of densities above this threshold. Write
$$
 d=1/r,\qquad D=1-d,\qquad A=1-2d.
$$
For $0\le\delta\le d^4$ put
$$
 g(x)=D(1-x/2)+\frac{\delta}{2x},
 \qquad f(x)=A(1-x)+x\left(\frac{g(x)}{1-x}\right)^2 .
$$
Let $t\in[d^2,3d^2]$ be the unique root of $Dg(t)=f(t)$ and put $b_*=f(t)$. For every $m>t_r(n)$ with $\delta=\max(0,2m/n^2-D)\le d^4$,
$$
 \frac{\beta(n,m)}n=b_*+o_{n\to\infty}(1).                    \tag{1}
$$
This is uniform in $m$ for fixed sufficiently large $r$. In particular the normalized booksize undergoes an upward jump at every one of these Turán thresholds. The improvement over the baseline bound $4m/n-n$ at the first edge is linear in $n$ for each such $r$.

The proof is independent of the graph limit classifications for the sparser regimes. We first find an induced $r$-partite core by looking at nearly coincident neighborhoods in the complement. The remaining small set must have appreciable size because the full graph is not $r$-partite. Two book estimates, on core edges and on edges from the small set, then determine the jump.

## 1. The root and construction

We have
$$
 f(x)=A+d^2 x+\frac{D^2 x^2}{1-x}+\frac{D^2 x^3}{4(1-x)^2}
       +\frac{D\delta(1-x/2)}{(1-x)^2}
       +\frac{\delta^2}{4x(1-x)^2}.                              \tag{2}
$$
On $[d^2,3d^2]$ the derivative is positive for small $d$, as the last term has derivative at least $-O(d^4)$ and all others have nonnegative derivative including $d^2$. Meanwhile $Dg$ is strictly decreasing. At the two endpoints $Dg(x)-A=d^2-D^2x/2+D\delta/(2x)$ is respectively at least $d^2/2$ and at most $-d^2/4$, while $f(x)-A=O(d^4)$. This proves the root assertion. At $\delta=0$, $t=2d^2+O(d^3)$, and (2) gives $b_*=A+6d^4+O(d^5)$.

Use a balanced complete $r$-partite core of mass $1-t$, and an independent set of mass $t$ outside. Round the sizes to integers. Place the edges between the two sets independently with probability $g(t)/(1-t)+n^{-1/4}$, which lies in $(0,1)$ for all sufficiently large $n$ at fixed $r$. Without the vanishing addition the directed edge density is, up to rounding,
$$
 D(1-t)^2+2t g(t)=D+\delta .
$$
The expected normalized common neighbor counts on core pairs in different parts and on crossing pairs are respectively $f(t)+o(1)$ and $Dg(t)+o(1)$. For each pair the summands over other vertices are independent. Standard bounded-sum concentration and a union bound give simultaneously all these estimates with $o(1)$ errors and at least $m$ edges, since the extra edge expectation is $\Omega_r(n^{7/4})$. Delete excess edges. This proves the upper bound.

## 2. A core of exactly $r$ independent sets

For the lower bound assume $n\ge r^6$, and throughout use normalized counting measure on the vertices, so all pair measures are **ordered** and all degrees are fractions of $n$. All constants in $O(\cdot)$ are absolute, and $o(1)$ in the lower-bound argument refers to $d\to0$ uniformly with $n\ge r^6$. Set $\rho=r/n^2$. The directed edge density of $G$ is at least $D+\delta-\rho$, since the sizes of the Turán parts differ from $n/r$ by at most one. Let $b$ be the larger of $A$ and the booksize divided by $n$. We can assume $b\le b_*$, so $0\le b-A=O(d^4)$.

Use the complement $H$ **including every loop**. Write $N(x)$ for its neighborhood, $d_x=|N(x)|=d+e_x$, and $p_{xy}=|N(x)\cap N(y)|$. The mean of $e_x$ is at most $\rho$. For every nonedge of $H$, the cap on $G$ gives
$$
 p_{xy}\le e_x+e_y+b-A.                                             \tag{3}
$$
Thus $e_x\ge-O(d^4)$ for all $x$. Indeed if the minimum is $-z<0$, every nonneighbor of a minimizing vertex has $e_y\ge z-(b-A)$, whence $\rho\ge(1-2d+2z)z-(b-A)$. It follows that $\int |e_x|\,dx=O(d^4)$.

Let $L=\{x:e_x\le d^{5/2}\}$, so $|L^c|=O(d^{3/2})$. The measure of missing ordered pairs in each neighborhood is
$$
 B_x=\int_{y\in N(x)}(d_x-p_{xy})\,dy
    =\int_{y\notin N(x)}p_{xy}\,dy+\int_{y\in N(x)}(e_x-e_y)\,dy
 \le (e_x)_++O(d^4).                                               \tag{4}
$$
Indeed $\int_{N(x)}(d_y-p_{xy})\,dy$ counts pairs from $N(x)$ to its complement in $H$, giving the identity after the degree correction. For the upper bound apply (3) on the first domain and $\int|e_y|\,dy=O(d^4)$ on both. Thus $\int B_x\,dx=O(d^4)$. For $x\in L$ all but $O(d^{5/4})$ of its neighbor mass lies in $L$ and has $p_{xy}\ge d_x-d^{5/4}$.

On $L$ define $x\sim y$ when $p_{xy}\ge d/2$. Such pairs are edges of $H$ by (3). They in fact satisfy $p_{xy}\ge d-O(d^{5/4})$, since among the common neighbors we can find $z\in L$ meeting the preceding stronger estimate for both vertices. Inside $N(z)$ the two intersections then overlap in at least $d-O(d^{5/4})$ mass. The improved bound implies transitivity by the same intersection argument, and reflexivity and symmetry are immediate. Its classes are cliques of sizes in $[d-O(d^{5/4}),d+d^{5/2}]$. The total measure of $H$ edges between distinct classes is $O(d^3)$ by (4), since on each such edge $d_x-p_{xy}\ge d/3$.

There are exactly $r$ classes. Indeed $r-1$ classes of maximum size cannot cover $L$. If the sizes are $s_i$, then
$$
 \sum_i s_i(d-s_i)_+\le
 O(d^4)+O(d^3)+\int_{L^c}d_x\,dx=O(d^{5/2}),
$$
by counting external degrees of vertices in undersized classes and using the lower bound on $e_x$. Hence $\sum_i(d-s_i)_+=O(d^{3/2})=o(d)$, excluding $r+1$ or more classes.

Enlarge each clique by attaching any vertex outside $L$ with $e_x\le d/4$ joined in $H$ to every member of that clique. No such vertex qualifies for two cliques by the size bounds. Any two attached to the same clique are adjacent by (3), since they have nearly $d$ common neighbors. Denote the resulting cliques by $C_i$, write $C=\bigcup C_i$ and $X=C^c$, and put $\tau=|X|$, $s=1-\tau$. Thus $G[C]$ is $r$-partite. Since $m>t_r(n)$, we have $\tau\ge1/n$.

For $x\in X$,
$$
 e_x\ge (1-o(1))d^2.                                                \tag{5}
$$
It suffices to treat $e_x\le d/4$. For each original clique the vertex misses some member $y$, so the mass of its neighbors in that clique is at most $p_{xy}\le e_x+O(d^{5/2})$. These $r$ masses sum to at least $d_x-|L^c|\ge d-O(d^{3/2})$, giving (5). In particular $\tau=O(d^2)$ by the integrated excess bound. On the other hand
$$
 d+\rho\ge\int d_x\,dx\ge
 d(1-\tau)^2+2\tau(d+(1-o(1))d^2)-\tau^2 .
$$
Here the core contributes its clique squares and the last term compensates for counting inside $X$ twice. As $\rho/\tau\le r/n=o(d^2)$, this gives $\tau\ge(2-o(1))d^2$.

## 3. Crossing edges control defects

From now on count edges of $G$. Set
$$
 a_i=|C_i|,\quad w=\sum_i(a_i-sd)^2,\quad
 Q=\text{measure of missing directed edges between different }C_i,
 \quad E=\text{directed edge measure inside }X.
$$
For $x\in X$ put $g_i(x)=|N_G(x)\cap C_i|$, $g_x=\sum_i g_i(x)$, and $\bar g=\tau^{-1}\int_X g_x\,dx$. The total edge bound reads
$$
 2\tau(\bar g-g(\tau))\ge Q+w-E-\rho .                             \tag{6}
$$
As $g_x\le D$ by (5), $E\le\tau^2$ and $g(\tau)=D+O(d^2)$, we have $Q+w=O(d^4)$.

Put $R_x=b+2Q-Dg_x$, $R=\int_X R_x\,dx$. We claim
$$
 R_x\ge0,\qquad E\le(1+o(1))R,\qquad
 \int_X\sum_i(g_i(x)-d g_x)^2\,dx\le o(1)(R+\tau Q).              \tag{7}
$$
Call $x$ regular if $e_x\le d^{3/2}$. Then $a_i-g_i(x)=O(d^{3/2})$ for each $i$, by the same nonneighbor argument as in (5) plus the total mass attached to original cliques. Hence $g_i(x)\ge d/2$ for all regular $x$. For $y\in C_i$ let $q_y$ be its missing degree to the other core parts, and $Q_i=\int_{C_i}q_y\,dy$, so $\sum_iQ_i=Q$.

Fix a regular $x$ and average the codegree inequality on its edges to $C_i$. In the core the codegree is at least $g_x-g_i(x)-q_y$. A regular neighbor $x'$ of $x$ in $X$ contributes to the average at least $1-O(\sqrt d)$ since at most $O(d^{3/2})$ of the $g_i(x)$ neighbors miss $x'$. Thus, for $u_x$ the degree from $x$ to regular vertices of $X$,
$$
 b\ge g_x-g_i(x)-2Q_i/d+(1-O(\sqrt d))u_x.
$$
Averaging over the $r$ parts gives $R_x\ge(1-O(\sqrt d))u_x$. For irregular $x$, $g_x\le D-e_x$ gives $R_x\ge D e_x-d^2\ge e_x/2$. This pays for all ordered edges incident to irregular vertices in $X$, since $2\tau=o(d^{3/2})$. This proves the first two claims.

For regular $x$ the negative deviations $(d g_x-g_i(x))_+$ sum to at most $(R_x+2Q)/d$ by the same individual inequalities. Positive deviations sum to the same, and every absolute deviation is $O(d^{3/2})$, since $w=O(d^4)$ and $s-g_x\le d_x$. Thus the sum of squares is $O(\sqrt d)(R_x+Q)$. For irregular $x$ the deviations are $O(d)$ in absolute value and their absolute sum is at most
$$
 \sum_i|a_i-sd|+2(s-g_x)\le\sqrt{rw}+2d_x.
$$
Multiplying by $O(d)$ gives $O(\sqrt d)R_x$ by the irregular lower bound on $e_x$. This proves (7).

## 4. Core edges force the balancing equation

Set $Z=R+Q+w$. Using (6), (7) and $b\le b_*=Dg(t)$ gives
$$
 \begin{aligned}
 \tau D(g(t)-g(\tau))
 &\ge R-2\tau Q+\tfrac D2(Q+w-E-\rho)\\
 &\ge (1/2-o(1))Z-\rho.                                          \tag{8}
 \end{aligned}
$$
In particular
$$
 \tau\ge t-O(\rho/d^2),\qquad
 Z\le (1+o(1))(\tau+\delta/t)(\tau-t)_++O(\rho),
 \tag{9}
$$
since $\tau D(g(t)-g(\tau))=(D^2\tau+D\delta/t)(\tau-t)/2$.

Now average codegrees on the $P=Ds^2-w-Q$ directed edges in the core. The measure of ordered triangles entirely within the core is at least
$$
 \begin{aligned}
 s^3-3s\sum_i a_i^2+2\sum_i a_i^3-3sQ
 &\ge D A s^3-(3+o(1))(w+Q).
 \end{aligned}
$$
Indeed the expression before subtracting $3sQ$ counts all triples in distinct classes, and a missing edge can affect three ordered slots. Expand $a_i=sd+(a_i-sd)$ and use $\max_i|a_i-sd|=O(d^2)$ to obtain the inequality. The contribution with the third vertex in $X$ is at least
$$
 \int_X\left(g_x^2-\sum_i g_i(x)^2-Q\right)dx
 \ge D\tau\bar g^2-o(1)Z
$$
by (7), Cauchy–Schwarz and $\tau=o(1)$. Applying the tangent inequality at $g(\tau)$ and (6) gives
$$
 bP\ge D A s^3+D\tau g(\tau)^2
       -(3+o(1))(w+Q)+Dg(\tau)(Q+w-E-\rho)-o(1)Z .
$$
The first two terms total $D s^2 f(\tau)$. On subtracting $P f(\tau)$ we gain another $f(\tau)(w+Q)$. Both $f(\tau)$ and $Dg(\tau)$ tend to one, and $P=1-o(1)$. Thus by (7)
$$
 b\ge f(\tau)-(1+o(1))Z-O(\rho).                                \tag{10}
$$

For $\tau\ge t$ formula (2) gives
$$
 f(\tau)-f(t)\ge
 \left[d^2+D^2(\tau+t)-O(d^4)\right] (\tau-t).
$$
Indeed the term in $x^2/(1-x)$ increases by at least the change in $x^2$, the other positive terms are increasing except the final one, and its derivative is bounded below by $-O(d^4)$ throughout the relevant interval. Subtracting $(1+o(1))(\tau+\delta/t)$ from the bracket leaves at least $d^2/2$ for all sufficiently small $d$, since $\tau=O(d^2)$ and $\delta/t\le d^2\le t$. Therefore (9)–(10) give $b\ge f(t)-O(\rho)$. For $\tau<t$, (9) and the upper derivative bound $f'=O(d^2)$ on $[d^2,3d^2]$ give the same conclusion. The artificial lower cutoff $b\ge A$ is immaterial as $f(t)-A\ge d^4\gg\rho$. This proves (1).

In fact when $2m/n^2\ge D$ the rounding allowance $\rho$ in the edge lower bound may be set to zero throughout. The resulting lower bound $b\ge b_*$ is exact, with no error term, for $n\ge r^6$ and $r$ sufficiently large.

## 5. Stability and scope

For fixed sufficiently large $r$, any sequence attaining (1) up to $o(n)$ in booksize has a core and an exceptional set as above with
$$
 \tau=t+o_{n\to\infty}(1),\qquad Z=o_{n\to\infty}(1).
$$
Indeed in (8)–(9) the additional error from replacing $b\le b_*$ by $b\le b_*+o_{n\to\infty}(1)$ tends to zero at fixed $r$. The strict margin $d^2/2$ in the last comparison forces the assertion. Consequently the core can be made balanced complete $r$-partite by $o(n^2)$ edits and $X$ can be made independent by $o(n^2)$ edits. The crossing degrees $g_x$ converge in mean absolute deviation on $X$ to $g(t)$ by the definition of $R$, and their splits among core parts become uniform by (7). No uniqueness of the crossing graph is claimed.

The classical parameter is due to Erdős, Faudree and Rousseau, *Extremal problems and generalized degrees*, Discrete Mathematics 127 (1994), 139–152. For the threshold theorem see [Khadžiivanov, On the maximal number of triangles with a common edge](https://zbmath.org/721637), Theorem 2 as cited in [Li, Liu and Ning, §5.2](https://arxiv.org/abs/2609.20225). [Yan and Zhan](https://arxiv.org/abs/2010.09973) study books with a bounded difference between the order and the number of pages, a different regime. The searches of the comparison indexes, zbMATH, arXiv records via DataCite, dissertation records, Zenodo and GitHub README metadata used variants of booksize, book number, Turán, maximum number of triangles with a common edge, and Edwards. They did not locate a corresponding jump or density formula. Crossref and OpenAlex searches were rate limited and the older literature was incompletely accessible. In particular we checked the 1991 work through secondary references and its zbMATH summary. Priority is not established.
