# A deterministic predictor can beat the stationary collision budget by an unbounded factor

Research draft, 19 December 2026. **Literal scope:** a counterexample to Kanade–Mallmann-Trenn–Sauerwald's [Conjecture 4.9, §4.6 in the 2016 preprint](https://arxiv.org/pdf/1611.02460v1#page=41), numbered [Conjecture 4.11, §4.6 in the later SODA manuscript](https://arxiv.org/pdf/1611.02460#page=52). The latter explicitly requires each predictor step to be a graph edge or a stay. The walk is the lazy simple random walk in the source. Its conjectured deterministic-path **expected collision count** bound fails even on connected simple unweighted graphs. The [final ACM TOA article](https://doi.org/10.1145/3576900) omits this historical conjecture; the later general coalescence bounds do not assert this comparison. This does not claim failure of a lower bound for the probability of at least one meeting, of the source's estimates for two random walks, or of any coalescence-time theorem.

Let $T=\lfloor t_{\rm hit}\rfloor$, where $t_{\rm hit}=\max_{v,w}\mathbb E_v H_w$ for the lazy walk. There are graphs of order $n\to\infty$, starting vertices $u$, and deterministic nearest-or-stay paths $(x_t)_{0\le t\le T}$ with $x_0=u$ such that
\[
 \sum_{t=0}^{T}p_t(u,x_t)\ge c\log\log n,\qquad
 \sum_{t=0}^{T}\pi(x_t)\le C. \tag{1}
\]
All constants are absolute. Here $p_t$ and $\pi$ are the lazy transition kernel and its invariant law.

### Graph and excursion estimates

Fix $K\ge2$ and let $m_j=m_1 L^{j-1}$, $1\le j\le K$, where $L$ is a sufficiently large fixed integer and $m_1$ is an even integer of order $K^3$. Choose connected cubic expander graphs $D_j$ on $m_j$ vertices with uniform spectral gap. The needed existence for sufficiently large even orders follows for example from [Friedman's random regular graph theorem](https://arxiv.org/abs/cs/0405020). Join one designated vertex $v_j$ in each $D_j$ to a common new hub $u$ by one edge, leaving the beads mutually disjoint. The resistance diameter of an unweighted bounded-degree expander is uniformly bounded: effective resistance is the quadratic form of the Laplacian pseudoinverse at $e_x-e_y$, of squared norm 2. Thus the whole graph's resistance diameter is uniformly bounded by joining across at most two hub edges. The lazy commute-time identity gives $t_{\rm hit}\le C |E|$. We also use the logarithmic graph diameter of each bead, which follows from its constant edge expansion by growing balls from both endpoints.

Write $D^{\rm time}_j$ for the time from entry at $v_j$ until the next hub visit. The walk stopped on hitting $u$ has the same law as in the graph consisting only of that bead and its edge to $u$. Its exact mean at $v_j$ is
\[
\mathbb E D^{\rm time}_j=4\bigl(|E(D_j)|+1\bigr)-2=6m_j+2. \tag{2}
\]
Indeed the resistance from $v_j$ to $u$ in the one-bead graph is 1, and the mean lazy hitting time from $u$ to $v_j$ in that graph is 2. In particular $T\ge 2m_K$. The same resistance bound on this one-bead graph gives $\sup_{x\in D_j}\mathbb E_x H_u\le C m_j$. For an integer hitting time $D$, the identity $D^2=\sum_{s=0}^{D-1}(2(D-s)-1)$, followed by the Markov property at $s$, therefore gives $\mathbb E(D^{\rm time}_j)^2\le C m_j^2$. Paley–Zygmund yields
\[
 \Pr(D^{\rm time}_j\ge 3m_j)\ge c_0>0
\tag{3}
\]
uniformly.

### Choosing the predictor

The lazy walk starts at $u$. At each visit to the hub, a geometric hold of mean 2 until departure is followed by a uniform choice among the $K$ beads. The excursions are fresh conditional on these choices, by the strong Markov property. Write $\tau_j$ for the first entrance to any bead indexed at least $j$, and $\ell_j=K-j+1$. The successful label is uniform on the $\ell_j$ possible labels, independent of $\tau_j$: the number and labels of previous choices, lengths of their excursions, and all hub holding times can be fixed before revealing the successful mark within the qualifying set. The expected number of failed excursions to any specific bead $i<j$ is $1/\ell_j$, and the expected number of hub departures through the successful one is $K/\ell_j$. Hence
\[
 \mathbb E\tau_j=\frac{2K+\sum_{i<j}(6m_i+2)}{\ell_j}\le m_j/2
 \tag{4}
\]
by taking $L$ and the constant in $m_1$ sufficiently large.

With probability at least $c_0/(2\ell_j)$, the first entrance among the beads of index at least $j$ is into bead $j$, occurs by $m_j$, and the resulting excursion lasts at least $3m_j$. This uses (4), independence of the successful mark, and the strong Markov property at entrance for (3). On this event the walk is in bead $j$ at every integer time in $W_j=[m_j,2m_j]\cap\mathbb Z$. Summing the resulting lower bound for $\sum_{t\in W_j}\Pr_u(X_t\in D_j)$ over the possible predicted vertices shows there is a deterministic $z_j\in D_j$ with
\[
 \sum_{t\in W_j}p_t(u,z_j)
 \ \ge\ \frac{1}{m_j}\sum_{t\in W_j}\Pr_u(X_t\in D_j)
 \ \ge\ c_0/(2\ell_j).
 \tag{5}
\]
Make $x_t=z_j$ throughout $W_j$. Travel from the starting hub to $z_1$ before $m_1$ and between successive $z_j$ in the intervening gaps, using shortest graph paths and staying as necessary at the bead endpoint, not the hub. This fits because each route has length $O(\log m_{j+1})$ and the gaps are of linear size in $m_{j+1}$; after the last window stay in its bead. All windows lie below $T$ by (2). The allowed path uses the hub at most $K+1$ times. Summing (5) gives a numerator at least $c\sum_{j=1}^K 1/\ell_j\ge c\log K$. Since the hub degree is $K$, and every other degree is at most 4,
\[
 \sum_{t=0}^{T}\pi(x_t)\le\frac{4(T+1)+K(K+1)}{2|E|}\le C.
\]
Finally $n=1+\sum_j m_j\asymp K^3L^{K-1}$, so $\log K\asymp\log\log n$. This proves (1).
