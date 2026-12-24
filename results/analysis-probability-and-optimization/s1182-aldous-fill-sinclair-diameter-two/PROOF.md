# The Sinclair flow questions: a direct logarithmic proof and diameter-two obstruction

**Status.** Proof checked independently internally; not externally refereed. This answers both parts of [Aldous–Fill, *Reversible Markov Chains and Random Walks on Graphs*, Open Problem 4.49 and equation (4.49), printed p. 155](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=155), in the [online chapter dated 1994](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S7.html). The upper order itself is prior: they cite Leighton–Rao, and [Sinclair 1992, Theorem 9](https://people.eecs.berkeley.edu/~sinclair/flow.pdf#page=21) explicitly gives the product-demand extension for nonuniform stationary laws. The contribution to part (i) is the elementary new spectral proof requested in the question, not the logarithmic inequality anew. For weighted support the diameter replacement in part (ii) already fails by adding tiny positive weights on all missing edges of an expander: the gap stays bounded below, while the added length cost in its original graph metric is negligible. The substantive negative result here is stronger: a family of simple unweighted regular graphs of diameter exactly two and uniform spectral gap still has logarithmic congestion. Ordinary bounded-degree expanders already exhibit the logarithmic order with their usual logarithmic diameter (Sinclair, preceding Theorem 9). The higher-degree construction below keeps the obstruction while reducing the support diameter to two. A targeted search for the two exact questions, an argument based on centered metric kernels and the fixed-diameter example did not locate the same proof or counterexample.

## 1. The exact flow notion and its metric dual

Let \(X\) be an irreducible finite reversible continuous-time chain with \(N\ge2\) states, stationary law \(\pi\), generator \(q\), and relaxation time \(\tau_2=1/\gamma\), where \(\gamma>0\) is the smallest nonzero eigenvalue of \(-q\). The discrete-time convention in the source is recovered by Poisson continuization \(q=P-I\). On the undirected transition support use capacities \(c_{\{x,y\}}=\pi_x q_{xy}=\pi_y q_{yx}\). As in [Aldous–Fill §4.3.5, Lemma 4.21](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch4.S3.html), let \(f^{(a)}\) be an antisymmetric unit flow with divergence \(\delta_a-\pi\), and let
\[
         \psi({\bf f})=\max_e\frac{\sum_a\pi_a |f^{(a)}_e|}{c_e}.
\]
Capacities count each undirected edge once.

A family of nonnegative mixtures of simple paths from each ordered \(a\) to \(b\ne a\) carrying \(\pi_a\pi_b\) induces source flows with no larger congestion: take the net sum of outputs per source and divide by \(\pi_a\). Conversely, orient the nonzero net flow of each source by its sign, remove any directed cycles, and decompose what remains into paths from \(a\) to each \(b\ne a\) carrying \(\pi_b\). This uses the single positive source divergence and the other divergences \(-\pi_b\); removing cycles subtracts flow along positively oriented edges, so does not increase any load. Multiplying each source's path flows by \(\pi_a\) proves equality of the two congestion optima. The unused same-state product demand needs no edge.

For nonnegative edge lengths \(\ell_e\) write \(d_\ell\) for the corresponding shortest-path pseudometric. The finite metric dual is
\[
             \inf_{\bf f}\psi({\bf f})
              =\sup_{\ell\ge0,\ \sum_e c_e\ell_e=1}
                       \sum_{a,b}\pi_a\pi_b d_\ell(a,b).           \tag{1}
\]
For completeness, for any path flow, its edge congestion maximum is the maximum over \(\ell\) in this simplex of the sum of its edge loads weighted by \(\ell_e\). Both this simplex and the finite product of path-demand simplices are compact convex sets, and the objective is bilinear. Interchange the extrema by finite linear-programming duality. For fixed \(\ell\), each demand can independently take a shortest simple path, giving (1).

## 2. A short proof for every stationary law

Let \(d\) be any pseudometric on the states. Put \(m(x)=\sum_y\pi_y d(x,y)\), \(D=\sum_x\pi_x m(x)\), and \(k(x,y)=d(x,y)-m(x)-m(y)+D\). By the triangle inequality,
\[
 |d(x,y)-m(y)|\le m(x),\qquad |m(x)-D|\le m(x).
\]
The first follows by averaging the comparison of distances to \(y\) from \(x\) and from a stationary point, and the second by averaging the same comparison also over \(y\). Thus \(|k(x,y)|\le 2\min(m(x),m(y))\), and in particular
\[
                  \|k\|_{L^2(\pi\otimes\pi)}\le 2D                \tag{2}
\]
because \(\min(u,v)^2\le uv\) for \(u,v\ge0\). Centering is essential here: the bound does not require a lower bound on \(\pi_x\), or a uniform ratio between the maximum distance and \(D\).

Write \(P_t=e^{tq}\), \(D_t=\mathbb E_\pi d(X_0,X_t)\). The joint stationary endpoint density relative to \(\pi\otimes\pi\) is \(P_t(x,y)/\pi_y\); both marginals are \(\pi\). Consequently
\[
    |D_t-D|\le \|k\|_2\,
       \left\|\frac{P_t(x,y)}{\pi_y}-1\right\|_{L^2(\pi\otimes\pi)}
       \le 2D\sqrt{N-1}\,e^{-t/\tau_2}.                           \tag{3}
\]
For the last inequality, the squared norm is \(\sum_{j\ge2}e^{-2t\gamma_j}\), where the \(\gamma_j\) are the nonzero eigenvalues with multiplicities of \(-q\): it is the squared Hilbert–Schmidt norm of \(P_t\) minus the stationary projection in \(L^2(\pi)\).

Take \(t=\tau_2\log(4\sqrt{N-1})\) so that \(D_t\ge D/2\). The triangle inequality along the actual jump path, whose expected ordered edge counts are \(t\pi_xq_{xy}\), gives
\[
                      D_t\le 2t\sum_e c_e d(e).
\]
Apply this with \(d=d_\ell\), for which \(d_\ell(e)\le \ell_e\). Equation (1) now yields the explicit general bound
\[
                  \inf_{\bf f}\psi({\bf f})
                         \le 4\tau_2\log(4\sqrt{N-1}).            \tag{4}
\]
This proof of the known order uses just a triangle inequality, the finite reversible spectrum, and the elementary flow dual. For related existing metric Poincaré estimates, compare [Altschuler–Dodos–Tikhomirov–Tyros, equation (1.6)](https://arxiv.org/pdf/2509.25489v4#page=4), where the regular-graph bound is recalled via Bourgain embedding and extrapolation. The heat-trace form of (3) also gives a chain-specific bound \(2t/(1-2\sqrt{\operatorname{tr}P_{2t}-1})\) on the congestion whenever the denominator is positive; no sharp constant is claimed.

## 3. A simple regular diameter-two family with logarithmic congestion

Take a family of simple 3-regular expanders \(H_n\) on even \(n\to\infty\), with spectral gap of their unit-rate walk bounded below by an absolute \(\gamma_0>0\) (e.g. classical existence from [Friedman](https://arxiv.org/abs/cs/0405020)). Write \(m=\binom n2\), \(K=m-n>0\), and build a simple graph \(G_n\) as follows.

* Replace every vertex \(i\) of \(H_n\) by an independent cluster \(B_i\) of \(K\) vertices. Replace a base edge by the complete bipartite graph between its two clusters.
* Add one vertex \(h_{\{i,j\}}\) for each unordered pair of distinct clusters. Make the \(m\) such added vertices a clique, and join each \(h_{\{i,j\}}\) to every vertex of \(B_i\) and \(B_j\).

A base vertex has degree \(3K+n-1\), and an added vertex has degree \(2K+m-1\), the same number \(D_*=3K+n-1\) by the choice of \(K\). Thus the stationary law is uniform on \(N_n=nK+m\) vertices. Two different base clusters have a common added neighbor, and two base vertices in the same cluster also have a common added neighbor. An added vertex is adjacent to every other added vertex, so can reach any base vertex at distance at most two via an added vertex touching its cluster. There are nonadjacent distinct vertices, hence the support diameter is exactly two.

The spectral gap stays bounded below. The base-only graph on \(B=\bigcup_i B_i\) is \(3K\)-regular. Its walk, on functions constant inside each cluster, is the walk on \(H_n\); on functions of mean zero in each cluster the one-step transition is zero. Thus its gap is at least \(\gamma_B=\min(\gamma_0,1)\). For any function on \(G_n\), subtract its mean over \(B\), calling the shifted function \(g\). Then
\[
 \sum_{b\in B}g(b)^2\le \frac{1}{3K\gamma_B}
                              \sum_{\{b,b'\}\in E(B)}(g(b)-g(b'))^2.
\]
At any added vertex \(h\), average \(g(h)^2\le 2(g(h)-g(b))^2+2g(b)^2\) over its \(2K\) base neighbors. Each base vertex belongs to \(n-1\) of these neighbor sets. Summing gives
\[
 \sum_h g(h)^2
    \le K^{-1}\!\sum_{h\sim b\in B}(g(h)-g(b))^2
                         +\frac{n-1}{K}\sum_{b\in B}g(b)^2 .
\]
Since \(D_*/K\) is bounded, and uniform variance on the full graph is at most \(N_n^{-1}\sum g^2\), combining these inequalities gives variance bounded by a universal multiple of the full walk's Dirichlet form \((N_nD_*)^{-1}\sum_{\{u,v\}}(g(u)-g(v))^2\), establishing the claimed gap.

Use the following pseudometric \(d_\star\) as a lower certificate in (1). On base vertices take the \(H_n\) graph distance between their cluster indices; between any two added vertices use zero; between an added and a base vertex use \(n-1\). The triangle inequalities hold because the base diameter is at most \(n-1\), and the other cross distances are constant. Each base edge has length one, the added clique has zero lengths, and there are \(2Km=nK(n-1)\) cross edges. With capacities \(1/(N_nD_*)\), it follows that
\[
          \sum_e c_e d_\star(e)
                  \le \frac12+
                      \frac{nK(n-1)^2}{N_nD_*}=O(1),
\]
since \(D_*\asymp n^2\). On the other hand the independent stationary endpoint mean of \(d_\star\) is at least \((nK/N_n)^2\mathbb E d_{H_n}(I,J)\) for independent uniform cluster indices \(I,J\). This is \(\Omega(\log n)\): the balls in any graph of maximum degree three have size \(O(2^r)\), so for a radius of a small fixed multiple of \(\log n\) the fraction of pairs within that radius is at most \(1/2\) for all large \(n\). Assigning edge lengths \(d_\star(e)\) gives shortest-path distances no smaller than \(d_\star\) by its triangle inequality. Therefore their normalized dual value in (1) is \(\Omega(\log n)=\Omega(\log N_n)\).

We have \(\tau_2(G_n)=O(1)\) and \(\Delta(G_n)=2\) while the flow optimum diverges logarithmically. In particular no finite function of the support diameter times \(\tau_2\) can give a universal upper bound in the original problem, even in the unweighted regular setting.
