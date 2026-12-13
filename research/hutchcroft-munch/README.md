# Hutchcroft–Münch pointwise diffusion

**Research drafts, 13 December 2026. The general conjecture remains open in these notes.** The arguments have had internal checks only. They are unranked, have no Lean verification, and make no claim of priority.

The question is [Hutchcroft and Münch, Conjecture 5.1](https://arxiv.org/abs/2512.03968v1), also [Zhou, Conjecture 1.2](https://arxiv.org/abs/2607.27162). Under nonnegative half-lazy Ollivier–Ricci curvature and a degree bound $D$, does every starting vertex satisfy
$$
\mathbb E_o[d(o,X_n)^2]\le C_D n?
$$
The polynomial upper bound on volumes, with a prefactor at radius one, is due to [Bai, Cheng and Hua](https://arxiv.org/abs/2612.08697), with further results by [Ding, Liu and Zhou](https://arxiv.org/abs/2612.15157). The stronger estimate sought here compares the volume of a ball to that of a ball of half the radius at the same center.

## Proposed proofs

| Scope | Argument |
| --- | --- |
| [Triangle-free graphs of any bounded degree](pointwise-diffusion.md) | A recursion on sets closed under taking parents gives uniform volume doubling and both lazy and ordinary pointwise diffusion. |
| [All simple graphs of maximum degree four](trees/degree4.md) | A separate argument counts shortest paths to families of targets. Triangles are allowed. |
| [Individual spheres](harnack/trianglefree.md) | An alternative triangle-free proof compares individual layers and gives an annular estimate. |
| [Additional classes with triangles](extensions.md) | Twin vertices, an edge curvature condition, or an auxiliary coupling. |
| [Restrictions on short cycles](coupling/short-incidences.md) | The weight bound holds if no edge belongs both to a triangle and to a four- or five-cycle. |
| [Localized exceptions](local.md) | It suffices to find a proportionally large ball without exceptional edges inside each proper ball. |
| [Several starting vertices](stationary/sources.md) | A local test for distance from a finite set can give diffusion even when every ball contains exceptional edges. |
| [Poincaré inequality](harnack/poincare.md) | A consequence whenever the uniform doubling and diffusion estimates hold. |

## An equivalent local question

The [fixed-center estimates](stationary/local-duality.md) reduce the remaining question to finding one nonempty finite set inside every ball $B(o,R)$ whose number of edges to its complement divided by its degree measure is at most $C_D/R$. They also give an equivalent finite optimization problem. Can a 1-Lipschitz function have expected one-step increase larger than $C_D/R$ at **every** vertex of the ball? A uniform negative answer would prove the conjecture. The equivalence alone supplies no such bound.

## Where the general proof stops

A [seven-vertex example](lit/triangle-obstruction.md) breaks the drift comparison. An [eleven-vertex example](lit/flat-obstruction.md) breaks the weak threshold even along an edge of zero curvature. Both concern the method only.

[Sorting exterior incidences](harnack/incidence.md) restores the comparison by adding positive integer weights on outward edges. [A bounded cap would suffice](bounded-flow.md), but **the required uniform bound is false**.

In the [staircase example](trees/seam.md), a single diagonal in a graph of maximum degree four creates a shortcut. Every shortest path to a large wedge follows the same initial path of length $L$. On the resulting hereditary set, the smallest possible upper bound on weights normalized to be at least one is $1+3L/7$ for real weights and $L+1$ for integers. Relative doubling fails on these sets. The ambient graph still satisfies the conjecture.

There is also a [finite version](coupling/finite-seam.md). Run `python3 coupling/finite_seam.py` to check its representative curvature calculation using integer arithmetic.

[Products of staircases](coupling/product-seam.md) show that allowing any fixed number of extra steps, independent of the degree, cannot restore the comparison for all intervals between two vertices. The same examples rule out uniformly bounded perturbations of the radial function for this purpose. Their ambient walks are diffusive.

The [79-regular example](doubling/regular-seam.md) shows that the obstruction persists even when every vertex has the same degree. Its Cartesian powers give a linear lower bound in the degree for a related comparison of spheres. The construction uses a [finite matching check](doubling/check_regular.py).

## A separate gradient-transport approach

A [finite-radius rigidity estimate](coupling/gradient-rigidity.md) bounds the Laplacian at a vertex by the gradient dissipation of routed optimal couplings on nearby edges. A parabolic variance identity is also available. Transferring this all-directions estimate to dissipation along one transported-edge process is **not proved**.

A local alternative that retains the hereditary layering can repair the drift comparison on retained vertices by subtracting the transition mass of missing same-layer neighbors. Reinjecting that mass locally at the receiving vertices need not preserve monotonicity: on a cycle with seven vertices in cyclic order, root $0$ and retained set $\{0,1,2,3\}$, the outward edge $5\to4$ has neither endpoint in the retained set. Neither endpoint has a parent in it, whereas the horizontal inflows are $0$ and $1/2$, respectively. Reweighting actual parental inflow cannot repair that comparison. This obstructs one local modification, not pointwise diffusion.

An [exact drift reduction](coupling/exact-drift-and-edge-obstruction.md) makes the local drift constant over the ball. The same note shows why a positive subinvariant weight on all transported edges cannot be assumed: the product of a seven-cycle and a three-vertex path has an absorbing set of horizontal edge directions receiving positive mass from outside it.

## Finite checks

Run `python3 check.py` from this directory. The script verifies all 27 transport certificates in the two examples by rational arithmetic, checks the failed comparisons, and searches the integer weights for every root and nonempty hereditary set. Weights in $\{1,2\}$ suffice for both graphs.

For a larger test, download the [NetworkX graph atlas](https://raw.githubusercontent.com/networkx/networkx/main/networkx/generators/atlas.dat.gz) and run `python3 check_atlas.py atlas.dat.gz` with NumPy and SciPy installed. The tested archive has SHA-256 `73fc416df0164923607751cb759f4ae81deb5f6550bf25be59c86de3b747e41d`. Of the connected simple graphs on three through seven vertices in the atlas, 820 satisfy the curvature test. Among their 137,429 choices of root and nonempty hereditary set, 137,397 admit unit weights and the other 32 admit weights in $\{1,2\}$. This calculation gives no bound for larger graphs.
