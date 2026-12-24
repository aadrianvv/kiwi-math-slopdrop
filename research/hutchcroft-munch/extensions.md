# Three further cases with triangles

Retain the degree and curvature hypotheses of [the main draft](pointwise-diffusion.md). Here the graphs are simple.

## Twins

The conclusion holds if every triangle contains two vertices with identical closed neighborhoods. This includes replacing vertices of a triangle-free graph by cliques with complete joins along the edges, provided the resulting graph meets the curvature hypothesis.

Use [the sphere comparison proof](harnack/trianglefree.md) and restrict its induction to hereditary sets invariant under automorphisms fixing the root. On $x\to y$ with $x\ne o$, any other child $z$ of $x$ adjacent to $y$ forms a triangle. Two vertices with identical closed neighborhoods can be interchanged by an automorphism. All three are different from $o$, so any such pair has equal distance from $o$. Thus the pair must be $y,z$. If $y$ belongs to the invariant set, $z$ already does too. Consequently the enlargement in the drift lemma leaves the counts unchanged.

At $x=o$ the actual drift comparison is unnecessary. The weak threshold always retains the root of a nonempty set and the strict threshold retains it whenever the set contains any child. Hence the two threshold operations preserve heredity as well as invariance. Use the general polynomial bound of [Ding, Liu and Zhou](https://arxiv.org/abs/2612.15157) for the finite height estimate. All later comparisons of parent counts use positive layers. This gives the sphere estimate and both conclusions.

## A curvature condition on triangle edges

Write $Q$ for the ordinary kernel, $P=(I+Q)/2$, and $\kappa(x,y)=1-W_1(P_x,P_y)$. It suffices that on every edge
$$
2\kappa(x,y)\ge \sum_{z\in N(x)\cap N(y)}\min\{Q(x,z),Q(y,z)\}.
$$

In Lemma 1 of the main draft, each excluded neighbor $z$ of $y$ in its own layer that is also a child of $x$ may be added at cost $Q(x,z)$ or omitted at cost $Q(y,z)$. Make the cheaper choice, adding ancestors of included vertices and all other horizontal neighbors as in the lemma. No further children of $x$ enter. The curvature comparison now gives $\Delta h(x)-\Delta h(y)\ge 2\kappa(x,y)$, which pays for all these errors. Thus Lemma 1 and the rest of the proof hold as written.

## Couplings supported at distance at most one

Suppose a connected graph of degree at most $d$ admits a reversible kernel on its closed neighborhoods, with integer conductances of incident total at most $D$, positive self-weights and all original edge weights positive. Suppose each pair of adjacent vertices admits a one-step coupling supported on pairs at distance at most one. Lift to two copies of each vertex, with edges going between opposite copies and weights the given conductances, including one edge between the two copies of each vertex. This bipartite graph has nonnegative Ollivier–Ricci curvature. Indeed, a one-step coupling in the base lifts with distance one between its paired outcomes, using the identical-base coupling for copies of a single vertex. Mixing with the same holding probability on both sides gives the lazy version.

The lifted ball about a copy of the root projects onto the whole original ball at the same radius and contains at most two copies of each vertex. The doubling estimate therefore transfers to the original graph, even if its curvature hypothesis for the target walk is imposed separately. In particular, if the original lazy simple walk has nonnegative Ollivier–Ricci curvature, its uniform pointwise diffusion estimate follows by Brena–Hutchcroft–Münch, Proposition 2.6, and the 1-Lipschitz martingale variance bound.

## Why the lift cannot finish the argument by itself

Let $H$ be the Petersen graph, realized as the two-element subsets of a five-element set, adjacent when disjoint. It is cubic, triangle-free, has no four-cycles, and has diameter two. Indeed adjacent vertices have no common neighbor and distinct nonadjacent ones have exactly one. Its half-lazy walk has nonnegative curvature. On an edge match the shared mass at both endpoints, send the remaining $2/6$ at the first endpoint to the second, and pair the two other neighbors on each side with cost at most two per unit. The total cost is at most $2/6+4/6=1$.

The Cartesian product of $H$ and a triangle is a simple graph of degree five with triangles. It also has nonnegative curvature. Its lazy kernel is the mixture of the lazy coordinate kernels with weights $3/5$ and $2/5$. Couple the changed coordinate by its curvature coupling when the starting edge lies in that factor, and use identical moves in the other coordinate.

Nevertheless **no** auxiliary kernel with full closed-neighborhood support on this product has the stated coupling property, even without demanding reversibility. Fix a triangle coordinate $i$ and an oriented Petersen edge $a\to b$. For any Petersen neighbor $c\ne b$ of $a$, the only possible partner for $(c,i)$ in the closed neighborhood of $(b,i)$ at distance at most one is $(a,i)$, by the absence of triangles and four-cycles in $H$. Thus
$$
\sum_{c\sim_H a,\ c\ne b} K((a,i),(c,i))\le K((b,i),(a,i)).
$$
Summing over all directed Petersen edges counts every positive within-fiber transition twice on the left and once on the right, a contradiction. This product is a counterexample to the auxiliary coupling criterion being necessary. It satisfies the conjecture.
