# A size-biased law of the number of big excursions

This companion to [PROOF.md](PROOF.md) gives a description of the limiting $S$ in [Aldous–Yu Conjecture 0.1](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=3). It in particular proves that **all** $2d$ possible values have positive probability. We give an algorithm for approximating the law with a certified error, not a simple closed form for the probabilities. We use the notation and conclusions of [PROOF.md](PROOF.md), especially §§2–3 and 6, with $d\ge3$, $q=2d$.

## 1. The limiting variable

On $G_R$, the bidirected cube of radius $R$ in $\mathbb Z^d$ with a single exterior vertex $\partial$, use the uniform interior pairing conditional on no extra cycles, leaving $o,\partial$ unpaired. Write $H_R$ for the number of paths from $o$ to $\partial$. It is also the number from $\partial$ to $o$, by balance.

**Claim.** We have $H_R\Rightarrow H$, $\mathbb E H=q/g_0$. The law of $S$ is
$$
 \Pr(S=k)=\frac{k\Pr(H=k)}{q/g_0},\qquad 1\le k\le q.            \tag{H1}
$$

Indeed for fixed $J$ let $H_R(J)$ count the root departures that do **not** have a return path to $o$ of length at most $J$. The joint law of indicators of specified short return trails has a limit as $R\to\infty$. As in §§2–3 one prescribes any compatible family $\Gamma$ of such trails with their starting arcs, and uses
$$
 \bigg(\prod_{v\in I}\frac{1}{(q)_{j_v(\Gamma)}}\bigg)
       \frac{C_{G_R-\Gamma}(1)}{C_{G_R}(1)}.
$$
The ratio tends to the determinant (4) with the lattice kernel $K$. Incompatible events have probability zero. Thus $H_R(J)$ converges to a bounded variable $H(J)$ in law. These limiting distributions decrease stochastically in $J$. By tightness of returning paths in §3 they converge to the law $H$ which is also the limit of $H_R$. Equation (5) gives $\mathbb E H=q/g_0$. In particular an error bound in total variation between the laws of $H(J)$ and $H$ is $\mathbb E H(J)-q/g_0$, by the ordered coupling. This bound uses only finite calculations and Green entries. These are computable to arbitrary accuracy, for example by integrating the Fourier formula in §4 off a small cube about the origin (ordinary derivative bounds there) and bounding the inner contribution by the integral of $C_d/|\theta|^2$. One can take $C_d=d/8$ from $1-\cos(2\pi t)\ge8t^2$ for $|t|\le1/2$. Increasing $J$ and the precision gives a terminating algorithm for arbitrary positive target error, also after size biasing since the weights and the normalizer in (H1) are bounded and computable.

Next pair the arcs at $\partial$ uniformly and condition on no extra cycles, to obtain the **one-boundary** Eulerian law on $G_R$. Given the two-boundary pairing, the chance of success is $H_R/D_R$ where $D_R$ is the degree of $\partial$. For instance label the $D_R-H_R$ departures that return to $\partial$ by their matched arrival labels, and complete this labeling arbitrarily by the other arrivals. In the random permutation every cycle must contain one of the $H_R$ other labels. Inserting the unmarked labels successively into a permutation starting with the marked labels gives probability $H_R/D_R$ (zero if $H_R=0$). Consequently this conditioning size-biases $H_R$, and exactly $H_R$ excursions visit $\partial$. Returning paths avoiding $\partial$ are still tight, since the change of law of the two-boundary routing has bounded density $H_R/\mathbb E H_R$ for large $R$.

To compare the one-boundary box with the torus, check the killed Green kernels for the original walks on vertices $u,v\ne o,\partial$. Let $g_{0,R}$ be the return Green entry at $o$ with only $\partial$ absorbing, let $K_R$ be the Green kernel with both absorbing, and set $h_R(u)=\Pr_u(T_\partial<T_o)$. With only $o$ absorbing, the Green kernel on those vertices equals
$$
 K_R(u,v)+g_{0,R}\,h_R(u)h_R(v).
$$
Indeed take the undirected unit-conductance Laplacian and ground $o$. The inverse of the interior block is $K_R/q$. Adding back the $\partial$ row and column gives a Schur correction $h_R h_R^T/c_R$, where $c_R$ is effective conductance between the two boundary vertices (the current at $\partial$ for potentials $1,0$). By symmetry or the same elimination grounding $\partial$, $c_R=q/g_{0,R}$. Multiplying by $q$ gives the formula. Since $h_R(u)\to1-g(u,o)/g_0$, the limiting kernel is
$$
 K(u,v)+g_0(1-g(u,o)/g_0)(1-g(v,o)/g_0)
 =g(u,v)-g(u,o)-g(o,v)+g_0,
$$
exactly the fixed-trail torus kernel in §6 of [PROOF.md](PROOF.md). Thus the laws of bounded-length counts have the same limits in both models. Paths through $\partial$ have diverging length, and the others are tight in the one-boundary box. Sending the fixed length cutoff to infinity proves (H1).

## 2. Strict positivity

We show $\liminf_R\Pr(H_R=k)>0$ for every $0\le k\le q$. Fix an inner cube $B=[-r,r]^d$ with $r$ large but independent of $R$. First pair only the vertices outside $B$ and different from $\partial$, conditional on no cycles entirely there. The exposed paths connect the **ports** (arcs between $B$ and its complement) and $\partial$. Let $h$ count paths starting with an outward port and ending at $\partial$.

We can make $\mathbb E h$ exceed any prescribed constant uniformly for $R>r$ by choosing $r$ large. In fact collapsing $B$ to a boundary vertex and discarding its internal arcs gives this very same experiment. By (2) of [PROOF.md](PROOF.md) at one and the cofactor formula used in §3, the expected number of such paths equals the degree of $B$ divided by the return Green entry there with $\partial$ absorbing, i.e. the effective conductance from $B$ to $\partial$. To see divergence without a capacity estimate, take $m$ sites $x_i$ sufficiently separated that $g(x_i,x_j)\le g_0/m$ for distinct pairs, possible by Fourier decay of the integrable Green multiplier. Choose $r$ containing them. For the unit-conductance Laplacian grounded at $\partial$, let $b$ inject current $1/m$ at each $x_i$ and let $f=L^{-1}b$. Then $b^Tf\le2g_0/(qm)$ by domination of the killed walk Green kernel by $g$. Any potential equal to one on $B$ and zero at $\partial$ thus has energy at least $qm/(2g_0)$ by Cauchy–Schwarz in the energy inner product. This proves the assertion. As $h$ is bounded by the fixed number of ports, for
$$
 K_*=q(2q)^d+q
$$
we can choose $r$ also larger than $2q$ so that $h\ge K_*$ with uniformly positive probability.

For any exterior routing with this property we can fill in the pairings in $B\setminus\{o\}$ so that there are no extra cycles and exactly $k$ paths from $o$ to $\partial$. First prescribe $q-k$ immediate two-arc returns along different spokes of $o$, and remove those spokes in both directions. Next send $k$ arc-disjoint paths from $o$ within the cube to distinct outward ports among the $h$ that lead to $\partial$. Here is a cut proof of feasibility, adjoining a sink with one unit arc per eligible port. For any vertex set $A\subset B$ containing $o$, either at least $k$ arcs go out of $A$ in the remaining cube, or fewer than $q$ do so in the original cube. In the latter case the complement has at most $(2q)^d$ vertices. Indeed mark in each coordinate the values of the endpoints of the crossing undirected edges, fewer than $2q$ values per coordinate. Each coordinate hyperplane at an unmarked value has no crossing edge inside it. These hyperplanes form a connected union by intersections between different directions. One of the $q$ axial rays from $o$ to the cube boundary is uncut, so this union belongs to $A$. The exceptional vertices have every coordinate marked. At most $q(2q)^d$ eligible ports can therefore lie outside $A$, proving the cut bound. Integral max-flow gives the desired paths, taken simple so they do not return to $o$. For $k=0$ no flow is needed.

Continue these paths along their exposed segments to $\partial$. Pair the remaining interior arcs arbitrarily, respecting the prescribed paths. Each leftover cycle touches some vertex of $B\setminus\{o\}$, as no exterior cycles were present. Any cycle sharing such a vertex with a boundary path can be spliced into the path by swapping successors there, preserving the path's two boundary endpoints. Repeating eliminates all cycles: if some remain but none meets a boundary path at a permitted vertex, consider the connected cube after deleting the vertex $o$ (connected since $d\ge2$). All neighbors of $o$ meet boundary paths, no extra cycle visits $o$, and the vertices met by the remaining cycles would be disjoint from those met by paths, with no possible edge across. This is impossible. Splicing need not preserve the initially prescribed lengths, only the endpoints.

Finally, any one such completion has conditional probability at least $(q!)^{-(|B|-1)}$ under independent uniform unexposed pairings. Further conditioning on no extra cycles overall can only increase the probability of the event of a successful completion with this $k$, since it already implies no extra cycles. This proves the desired positive lower bounds, and (H1) gives full support for $S$.
