# The moving-walk prediction obstruction persists on simple cubic graphs

Research draft, 19 December 2026. A strengthening of the [single-hub construction](kanade-mallmann-trenn-sauerwald-moving-walk-prediction-counterexample.md) answering the same question, not a second claimed closure. [Kanade–Mallmann-Trenn–Sauerwald, Conjecture 4.11, §4.6 in the SODA manuscript](https://arxiv.org/pdf/1611.02460#page=52) ([Conjecture 4.9 in arXiv v1, 2016](https://arxiv.org/pdf/1611.02460v1#page=41)) is false even with $G$ connected, simple and 3-regular. There are such graphs of order $n\to\infty$ with maximum lazy hitting time $t_{\rm hit}\asymp n$, a deterministic start $u$, and a deterministic path $(x_t)_{0\le t\le T}$ with $T=\lfloor t_{\rm hit}\rfloor$, $x_0=u$, and only nearest-neighbor and stay moves, for which
\[
  \sum_{t=0}^T p_t(u,x_t)\ge c\log\log n,\qquad
  \sum_{t=0}^T\pi(x_t)=(T+1)/n=O(1).
\]
The [final ACM TOA article](https://doi.org/10.1145/3576900) omits this historical conjecture; the later general coalescence bounds do not assert this comparison. This is about the asserted upper bound on the expected number of hits of a deterministic moving path, not a counterexample to a moving-target hitting-probability lower bound or to a coalescence-time theorem.

### 1. Expanding core and sparse ports

Fix a large integer $K$. Use connected simple cubic expanders with lazy gaps uniformly positive, available at all sufficiently large even orders by [Friedman's random regular graph theorem](https://arxiv.org/abs/cs/0405020). In a core expander of size $N_0\asymp K^B$, choose $K$ edges at pairwise graph distance at least $R=\lceil b\log K\rceil$, where distance between edges means minimum endpoint distance. Choose $b$ below as a sufficiently large constant, and then choose $B$ large enough: greedily selecting one edge rules out at most $C 3^{R+2}$ edges by maximum degree 3. Subdivide the selected edges, writing $c_i$ for the $K$ new vertices, and $N=N_0+K$ for the core size. Subdivision does not decrease the separation.

On the core let $P_0$ have probability $1/6$ across each adjacent edge, with the remaining probability used for holding. It is symmetric and lazy, with uniform stationary measure. Its gap is bounded below by a constant $g>0$ independently of $K,R,N$. To see this, for an arbitrary function on the subdivided graph use its mean on the old vertices as a comparison constant. The sum of squared deviations on the old vertices is bounded by the original Poincaré constant times the sum of squared differences across old edges, which in turn is at most twice the new edge energy by the length-two replacements. For each new vertex, its squared deviation is bounded by twice its squared difference to one of its old neighbors plus twice that neighbor's squared deviation; each old neighbor is used at most three times. This gives a uniform Poincaré inequality on the new graph. Consequently
\[
 |P_0^t(x,y)-1/N|\le (1-g)^t\quad(x,y\text{ in the core}),\qquad
 \max_{x,y}\mathbb E_x H_y(P_0)\le 2N/g. \tag{1}
\]
The first follows from the \(\ell^2\) spectral operator norm; the second follows from the commute identity \(N\langle \delta_x-\delta_y,(I-P_0)^\dagger(\delta_x-\delta_y)\rangle\) with counting-measure coordinates. Choose $b$ with $gb\ge3$.

At each $c_i$ attach a separate expander bead by one edge to a new degree-two vertex $v_i$ obtained by subdividing one edge in a cubic expander of order $m_i$. This makes the full graph cubic. For the lazy walk an excursion in bead $i$ starting at $v_i$ has mean duration until the core return $6m_i+6$ (commute in the isolated bead with its one extra edge, where the edge is a unit cut and from the extra leaf to $v_i$ takes mean 2). Its mean from any starting vertex of the bead is at most $C m_i$, since the original expander has bounded effective resistance diameter, and subdividing an edge once changes resistances between the old vertices by at most factor 2 and adds at most a unit edge to access the new vertex. Thus the mean-square argument of the companion gives a fixed $c_0>0$ chance the excursion from $v_i$ lasts at least $3m_i$.

### 2. First entrance into a chosen family

For $j\in\{1,\ldots,K\}$, let $A=\{c_i:i\ge j\}$ and $\ell=|A|=K-j+1$. Start the walk at a uniform core vertex for now. Skip each excursion into a bead numbered $<j$, recording it as a holding step at its launch port. Kill at the first launch into a bead numbered $\ge j$, which takes one actual step across the corresponding bridge. In this core-step clock the substochastic matrix on the surviving core vertices is
\[
 P_A=P_0-q\,\operatorname{diag}(\mathbf1_A),\qquad q=1/6.
\]
Let $\zeta$ count core steps to the kill, including the killing step. A construction of this killed chain starts with a full $P_0$ path and marks each holding step at a vertex of $A$ independently with probability $q/(2/3)=1/4$, killing at the first mark.

For a start at $c_i\in A$ and $t\le N/\ell$, the expected number $V_t$ of visits to $A$ at baseline times $0,\ldots,t-1$ is bounded independently of $K,j$:
\[
 \mathbb E_{c_i}V_t \le t\ell/N+\sum_{s\ge0}(1-g)^s
              +(\ell-1)\sum_{s\ge R}(1-g)^s\le C .
\]
For the last sum we used port separation before time $R$ and (1) afterward; \(K(1-g)^R=O(1)\). Conditional on the baseline path, there are at most $V_t$ mark-eligible steps, so Jensen gives
\[
 \Pr_{c_i}(\zeta>t)\ge \mathbb E_{c_i}(3/4)^{V_t}\ge c,
 \qquad
 \mathbb E_{c_i}\zeta\ge c N/\ell .
\]
By symmetry of $P_A$, the probability, from the uniform core start, of being killed at a specified port $c_i\in A$ is exactly
\[
 \frac{q}{N}\sum_{s\ge0}\sum_x P_A^s(x,c_i)
       =\frac{q}{N}\mathbb E_{c_i}\zeta
       \ge c_1/\ell. \tag{2}
\]

For a simple uniform upper bound, keep the mark only at a single port of $A$. By (1) its baseline hitting time from any start is at most $C N$ in mean. At each visit to that port the next step kills with probability $q$, and a failed step requires at most another $C N$ expected steps to return. The expected number of attempts is $1/q$. This also bounds the mean core-clock time to the original kill by $C N$. Each actual sojourn corresponding to a core step before that kill has conditional mean at most $1+C m_{j-1}$ given the state and the past at the start of the step, using the excursion means in Section 1 (set $m_0=2$). Summing over the predictable pre-kill steps gives for the physical first entrance time $S_j$ into a bead of index at least $j$ the bound
\[
 \mathbb E S_j\le C N(1+m_{j-1}).\tag{3}
\]
Set $m_j=2L^j$ with integer $L=\lceil C' K N\rceil$ and choose $C'$ large. Then by (3), $\Pr(S_j>m_j)\le c_1/(2K)$. Together with (2) this gives probability at least $c_1/(2\ell)$ of early first entrance to bead $j$ itself. This subtraction does not assume that the entrance label and the clock are independent.

### 3. Deterministic path and the original clock

By the strong Markov property and the uniform excursion tail from Section 1, the walk is in bead $j$ over the whole integer window $[m_j,2m_j]$ with probability at least $c/\ell$. Its expected total time in this bead over the window is at least $c m_j/\ell$; averaging across its $m_j+1$ vertices gives a fixed vertex $z_j$ with expected window occupancy at least $c'/\ell$. These vertices are selected for the uniform core start. There is then one deterministic core start $u$ attaining at least their sum $c'\sum_{\ell=1}^K1/\ell$ in expected window occupancy.

Use these $z_j$ as the successive stationary predictions on the windows. Paths between beads via the core have lengths $O(\log m_i+\log m_{i+1}+\log N)$ by the expander diameter bound and the factor-two subdivision, so there is time to connect the predictions by graph edges in the gaps. The same applies from the selected $u$ to the first prediction before the first window (so $x_0=u$); stay at the last prediction after its window. For the full network the resistance diameter is $O(1)$ via at most two bead bridges and the bounded resistance diameters of the core and beads. The maximum lazy hitting time is therefore at most $C n$, and it is at least $6m_K+6$ by the last bead's mean excursion from its port to its neighboring core vertex. In particular all windows lie in the prescribed horizon. Since $\pi\equiv1/n$, the stationary budget is bounded. Finally $\log n\asymp K\log K$ because $N\asymp K^B$ and $L\asymp KN$, so the harmonic sum gives the asserted $\log\log n$ lower bound.
