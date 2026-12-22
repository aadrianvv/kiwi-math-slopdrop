# Eulerian percolation at the antiferromagnetic critical point

**Theorem.** Eulerian bond percolation on \(\mathbb Z^2\) percolates almost surely at \(p=1/\sqrt2\). Equivalently, the contours of every square-lattice Ising Gibbs measure at antiferromagnetic inverse temperature \(-\beta_c\) percolate, where \(e^{2\beta_c}=1+\sqrt2\). In fact the closed dual clusters for Eulerian percolation have a uniform exponential radius tail throughout \(12/17\le p<1\). Together with the earlier phase diagram, this gives percolation precisely for \(p>1-1/\sqrt2\).

**Exact question.** Garet, Marchand and Marcovici, [*Does Eulerian percolation on \(\mathbb Z^2\) percolate?*, ALEA 15 (2018), Conjecture 1.4, printed p.281](https://alea.math.cnrs.fr/articles/v15/15-13.pdf#page=3), also [arXiv:1607.01974 (2016)](https://arxiv.org/abs/1607.01974), ask for percolation at the one parameter \(p=1/\sqrt2\) not covered by their Theorem 1.3. We use their exact Ising representation, Theorem 1.1. Their separate finite-graph stochastic monotonicity conjecture (5.1) was already refuted by [Klausen, *On monotonicity and couplings of random currents and the loop-O(1)-model*, ALEA 19 (2022), §2.2](https://alea.impa.br/articles/v19/19-07.pdf#page=4), and no stochastic ordering in \(p\) is used here.

## 1. The energy of a fixed alternating path

Use the zero-field **ferromagnetic** nearest-neighbor Ising measure with inverse temperature \(\beta\ge0\), first in finite boxes with plus boundary, then its plus infinite-volume limit. A path is called alternating if its successive spins are opposite, so it travels on the ordinary disagreement edges of the spin lattice, not along its dual contours.

For a prescribed self-avoiding \(n\)-step path let \(S\) be its \(n+1\) vertices. Every possible alternating spin assignment \(s\) on this path is the checkerboard assignment on \(S\), up to a common sign. In particular every lattice edge internal to \(S\) has opposite endpoint spins in \(s\), even if not used by the path. Separate the internal bonds in the finite Gibbs weight. If \(Z_{\rm out}(s)\) is the partition function of the remaining bonds with \(S\) pinned to \(s\), then
\[
                       Z_{\rm out}(s)\le Z_{\rm out}(+).
\]
Indeed expand each remaining factor as \(\cosh\beta(1+\tanh\beta\,\sigma_x\sigma_y)\). Summing the free spins leaves only terms of even degree at each free spin; each term has a nonnegative coefficient times products of the pinned spins (including the outer boundary spins). All terms are nonnegative when all the pinned spins are plus, and the same unsigned terms occur for any \(s\). The internal weight for an alternating assignment divided by that for all plus is \(e^{-2\beta|E(S)|}\le e^{-2\beta n}\). Thus the probability that the path alternates is at most \(2 e^{-2\beta n}\) times the probability that all of \(S\) is plus.

The conditional probability of plus at any one site, even conditional on all other spins, is at most
\[
                         u_\beta=\frac{1}{1+e^{-8\beta}} .
\]
The bound holds given any previous subset of assigned spins by averaging. A chain rule on \(S\) therefore bounds the all-plus probability by \(u_\beta^{n+1}\). Passing to the infinite-volume plus state gives the fixed-path estimate
\[
              \mathbb P_\beta^+(\text{path alternates})
                    \le 2u_\beta(e^{-2\beta}u_\beta)^n .       \tag{1}
\]
The conditioning argument is important: the spins on the path themselves are not independent.

## 2. Shortest alternating paths and their entropy

If an endpoint at lattice distance at least \(n\) can be reached by alternating edges from \(v\), take a shortest alternating path between them. The square lattice is bipartite, so any lattice chord of this path joins opposite checkerboard parities and therefore opposite spins. It would be an alternating edge and would shorten the path. Thus the shortest alternating path is induced, and its first \(n\) edges are induced as well.

Record relative turns as \(S,L,R\) (straight, left, right) after choosing the first edge. Immediate reversal is impossible. The turn sequences \(LL\) and \(RR\) are also impossible: three consecutive edges would then go around three sides of a unit square, leaving a chord between their ends. The number of eligible turn sequences of length \(n-1\) is at most \(C(1+\sqrt2)^{n-1}\), since the transition matrix
\[
                 \begin{pmatrix}1&1&1\\1&0&1\\1&1&0\end{pmatrix}
\]
has Perron root \(\lambda=1+\sqrt2\), with positive eigenvector \((\sqrt2,1,1)\). Multiply by four for the first edge. Further induced-walk restrictions are not needed. By (1) and the union bound,
\[
 \mathbb P_\beta^+(v\text{ reaches lattice distance }n
                     \text{ by ordinary disagreement edges})
       \le C\bigl(\lambda e^{-2\beta}u_\beta\bigr)^n .         \tag{2}
\]
At \(\beta_c\), the two factors \(\lambda e^{-2\beta_c}\) cancel exactly, leaving the strict factor \(u_{\beta_c}<1\). More generally, writing \(t=e^{2\beta}\), the base on the right is \(\lambda t^3/(1+t^4)\). It decreases for \(t\ge12/5\), and at \(12/5\) it equals \(8640(1+\sqrt2)/21361<1\) (e.g. use \(\sqrt2<10/7\)). Thus (2) is uniform for \(t\ge12/5\).

## 3. The Eulerian consequence

Place the ferromagnetic spins on the dual square lattice. Multiplying them by the checkerboard sign turns the plus-state law into a Gibbs law at inverse temperature \(-\beta\). Contours of these staggered spins use a primal edge precisely when the original ferromagnetic spins agree across its dual edge. By the source's Theorem 1.1, the law of this primal edge set is Eulerian percolation at \(p=t/(1+t)\); it is also the contour law of any Gibbs state at \(-\beta\). Its **closed dual edges** are exactly the ordinary disagreement edges estimated in (2). The explicit range \(t\ge12/5\) is \(p\ge12/17\), containing \(1/\sqrt2\).

To pass from (2) to percolation, suppose no vertex of the primal box \([-m,m]^2\) belongs to an infinite open cluster. The union of the open clusters meeting that box is finite, is connected as an underlying lattice vertex set, and has closed edge boundary. Its external boundary supplies a closed dual circuit surrounding the box, by the usual planar bond duality (fill finite holes and take the outer cut). Such a circuit meets the positive horizontal ray on a vertical dual edge at abscissa \(j+1/2\), \(j\ge m\). From one of the endpoints of that edge it has a dual disagreement path to the opposite side of the vertical axis, hence to lattice distance at least \(j\). There are just two possible endpoints at each \(j\). By (2) the probability of any such circuit is at most \(C\sum_{j\ge m}\exp(-cj)\). In particular the probability the box misses all infinite open clusters tends to zero. This proves percolation almost surely and gives an exponential bound on that box-miss event. At \(p=1\) percolation is immediate. The remainder of the phase diagram, including nonpercolation at \(1-1/\sqrt2\) itself, is the source's Theorem 1.3.
