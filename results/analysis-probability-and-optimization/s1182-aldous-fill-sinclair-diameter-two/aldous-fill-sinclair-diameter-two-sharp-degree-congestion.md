# The sharp degree–congestion tradeoff at diameter two

For a finite connected simple \(d\)-regular graph on \(N\ge2\) vertices, use rate-one continuous-time simple random walk, \(\pi_x=1/N\), and relaxation time \(\tau_2\). Write \(\Psi=\inf_{\bf f}\psi({\bf f})\) for the source-to-stationarity congestion in [Aldous–Fill, Lemma 4.21](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch4.S3.html): each antisymmetric flow \(f^{(a)}\) has divergence \(\delta_a-\pi\), and \(\psi({\bf f})=\max_e c_e^{-1}\sum_a\pi_a|f_e^{(a)}|\), with undirected edge capacity \(c_e=1/(Nd)\).

**Theorem.** Every such graph of diameter at most two satisfies
\[
             \frac{\Psi}{\tau_2}\le C\min\{\log(2N),d^2/N\}.
 \tag{1}
\]
The two-parameter bound is attained up to absolute factors along an explicit family of simple **Cayley graphs of diameter two** with uniformly positive spectral gap. More precisely, for a sequence \(m\to\infty\), and for each integer \(W\in[m,m^2]\), there is a graph in the family with
\[
 N=mW,\quad d\asymp W,\quad \tau_2\asymp1,\qquad
 \frac{\Psi}{\tau_2}\asymp\min\{\log m,W/m\}.
 \tag{2}
\]
In particular a logarithmic loss requires \(d=\Omega(\sqrt{N\log N})\), and this minimum degree order is realized.

**Scope and prior.** The original [Sinclair/Aldous–Fill Open Problem 4.49](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=155) has already been addressed in the [earlier campaign manuscript](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/aldous-fill-sinclair-flow-diameter-two.md): its §2 supplies the simple general logarithmic proof requested in (i), and §3 gives a sharp-log, diameter-two regular counterexample to (ii) at degree \(\asymp N^{2/3}\). The logarithmic upper bound itself is older, from Leighton–Rao and [Sinclair, 1992, Theorem 9](https://people.eecs.berkeley.edu/~sinclair/flow.pdf#page=21). Here the new claim is the degree envelope, its minimum-degree threshold, and that this threshold is attained already on vertex-transitive Cayley graphs. This is a sharp tradeoff along the specified two-parameter families, not a realization for every admissible pair \((N,d)\).

## 1. Upper bounds

Route demand \(\pi_a\pi_b=1/N^2\) on any chosen simple path of length at most two for each ordered pair \(a\ne b\). Each undirected edge \(uv\) can serve at most two length-one ordered pairs, and at most \(4(d-1)\) ordered pairs via length-two paths: choose one of the two edge orientations and whether it is first or last, and then choose the other incident edge. Thus each edge's load is at most \((4d-2)/N^2\), giving congestion at most \(4d^2/N\). These path flows induce the required source flows by netting contributions with the same source and dividing by \(\pi_a\); netting can only decrease load. The rate-one reversible spectrum always gives \(\tau_2\ge 1/2\), since the eigenvalues of \(I-P\) are at most \(2\). This gives the degree term in (1). The logarithmic term is the established general bound \(\Psi\le C\tau_2\log(2N)\) cited above.

For the lower bound we use the elementary **one-sided** metric certificate: if \(\ell_e\ge0\) are edge lengths with shortest-path pseudometric \(d_\ell\), then
\[
       \Psi\ \ge\
       \frac{\displaystyle\sum_{x,y}\pi_x\pi_y d_\ell(x,y)}
            {\displaystyle\sum_e c_e\ell_e}.
 \tag{3}
\]
Indeed orient each source flow by its sign, cancel positive directed cycles, and decompose the remaining flow into that source's paths to each sink \(y\) with mass \(\pi_y\). The path-length sum is at least \(\sum_y\pi_y d_\ell(x,y)\) and at most \(\sum_e |f_e^{(x)}|\ell_e\). Average over sources and bound the load at each edge by \(c_e\psi({\bf f})\). No equality or nontrivial duality is needed for (3).

## 2. A Cayley realization of the upper envelope

Take finite groups \(\Gamma\) of order \(m\to\infty\) with loopless symmetric generating sets \(S\) of uniformly bounded size \(s\) and uniformly positive rate-one Cayley spectral gap. For instance use [Kassabov, *Symmetric Groups and Expanders*](https://arxiv.org/abs/math/0503204) on the alternating groups. Let \(D_H\) be the graph diameter of \(H=\operatorname{Cay}(\Gamma,S)\). Uniform bounded degree and the gap give
\[
             \mathbb E d_H(U,V)\ge c\log m,\qquad D_H\le C\log m
 \tag{4}
\]
for independent uniform base vertices \(U,V\). The lower bound is the bounded-degree ball count at a small multiple of \(\log m\); the upper follows by the gap applied to indicators (uniform edge expansion) and ball growth until the balls exceed half the vertices.

For any \(m\le W\le m^2\), let \(K=\mathbb Z/W\mathbb Z\). On \(\Gamma\times K\) take the disjoint symmetric generator sets
\[
  \{1\}\times(K\setminus\{0\}),\qquad S\times K,\qquad
          (\Gamma\setminus(\{1\}\cup S))\times\{0\}.
 \tag{5}
\]
The first set makes every fiber a clique, the second makes all pairs of neighboring base fibers complete bipartite, and the third supplies direct long steps in the base coordinate at the same fiber coordinate. The graph is simple \(d\)-regular with \(N=mW\) and
\[
                  d=(s+1)W+m-s-2\asymp W .
\]
Every pair can adjust the base and fiber coordinates in at most two steps, respectively; specifically \((g,0)\) is a permitted step for every \(g\ne1\). There are nonadjacent pairs with nonzero fiber difference and base difference outside \(\{1\}\cup S\), so the diameter is exactly two for all sufficiently large \(m\).

The first two generator sets already control the gap. If \(f\) is a function on \(\Gamma\times K\) and \(\bar f_u\) its mean over the fiber at \(u\), the clique-edge energy is \(W\sum_{u,k}(f(u,k)-\bar f_u)^2\). Across a base edge \(uv\), Jensen bounds its \(W^2\) biclique-edge energies from below by \(W^2(\bar f_u-\bar f_v)^2\). Using the base Poincaré inequality and the identity decomposing total squared deviations into within-fiber deviations plus \(W\) times squared deviations of the fiber means, we obtain
\[
       \sum_{u,k}(f(u,k)-\bar f)^2
            \le \frac{C}{W}\sum_{\{x,y\}\in E(G)}(f(x)-f(y))^2.
\]
For rate-one walk the ratio between the variance normalization and Dirichlet normalization is \(d\); consequently \(\tau_2\le C d/W=O(1)\). Together with the general spectral lower bound \(\tau_2\ge1/2\), this gives \(\tau_2\asymp1\).

Assign lengths \(0,1,D_H\), respectively, to the three generator families in (5). The resulting shortest-path pseudometric is exactly \(d_H\) of the projected pair. Paths using the third family cost at least \(D_H\), and paths not using it pay one for each projected base edge. Conversely a shortest base path and a free fiber adjustment realize \(d_H\). Under uniform independent stationary endpoints its mean is at least \(c\log m\). The length cost in the denominator of (3) is exactly
\[
           \frac{sW+(m-1-s)D_H}{2d}
                    =O(1+m\log m/W).
\]
Here each symmetric generator family contributes \(N\) times its cardinality in oriented edges, and each undirected edge is counted twice. Thus
\[
      \Psi\ge c\frac{\log m}{1+m\log m/W}
             \ge c'\min\{\log m,W/m\}.
\]
Since \(\log N\asymp\log m\) and \(d^2/N\asymp W/m\), comparison with (1) proves (2). Taking \(W=\lceil m\log m\rceil\) gives \(N\asymp m^2\log m\), \(d\asymp m\log m\asymp \sqrt{N\log N}\), and \(\Psi/\tau_2\asymp\log N\), as claimed.