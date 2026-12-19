# Tagged skeletons give exponential size tails and uniform moments for Poisson nearest-neighbour components

Companion to [the marked high-dimensional component law](kozakova-meester-nanda-high-dimensional-nearest-neighbor-component-law.md). In dimension \(d\), use the unit-intensity Poisson process with an added root at zero, link each point by an arrow to its nearest neighbour, and take weak components. Let \(N_d\) be the number of vertices in the root component, and \(E_d\) the event that the root lies on the mutual pair of that component.

1. For each fixed \(d\ge1\), both \(N_d\) and its law conditional on \(E_d\) have a positive exponential moment. In particular \(\mathbb P(N_d\ge n)\le C_d e^{-c_d n}\).
2. There is an absolute \(C\) such that, if \(p\ge1\) is an integer and \( (2p-1)(3/4)^{d/2}\le1/10\), then
\[
                        \mathbb E[N_d^p\mid E_d]\le C^p p!.
\]
Every fixed moment is uniformly bounded in dimension (under either rooting). Combined with the [marked exponential-TV coupling](kozakova-meester-nanda-nearest-neighbor-exponential-coupling-rare-components.md), every fixed moment of the typical component size converges exponentially fast to the corresponding moment of the Yule-mixture size law. The moment bound is independent of the coupling; applying only a stretched-exponential TV rate would give the corresponding stretched-exponential moment rate.

[Kozáková–Meester–Nanda (2006), Theorems 1.1–1.3](https://arxiv.org/pdf/math/0605640#page=3) treat diameter, longest path through the root, and the high-dimensional generation law. Their stated fixed-dimensional path probability is **not** the probability that a component contains at least \(n\) vertices. The present upper bound concerns total size. It uses no fixed-dimensional tail for the diameter or a path. No new claim is made for radius or \(k\)-nearest percolation.

## 1. Count rooted tagged skeletons

The root component is finite and has a unique core pair: along any nonreciprocal forward chain edge lengths strictly decrease, and \(j\)-point Mecke integration of decreasing marks bounded by \(L\) gives \(L^j/j!\), excluding infinite forward chains. Every vertex therefore reaches a mutual pair, and every weak edge connects vertices reaching the same pair. By Palm mass transport, sending half a unit to each endpoint of the pair, no pair can have infinitely many senders. Also, writing \(\omega_d\) for the relative intersection volume of two unit balls one radius apart, the two-point Mecke formula gives \(p_d=\mathbb P(E_d)=1/(2-\omega_d)\ge1/2\). The identical transport with a nonnegative function \(f(N_d)\) gives
\[
                  \mathbb E f(N_d)
                     = \tfrac{p_d}{2}\mathbb E[N_d f(N_d)\mid E_d],    \tag{1}
\]
first for bounded tests and then by monotone convergence.

On \(E_d\), tag an ordered \(p\)-tuple of component vertices, allowing repetitions and tags on either core endpoint. The skeleton is the union of both core endpoints, their connecting edge, and the forward routes from the tagged vertices to the core. It is a tree, with the two portions outside the core oriented toward their respective endpoint. Every noncore leaf is tagged; every branch has at least one tag among its descendants.

Contract the untagged noncore vertices with exactly one child, keeping the core edge distinguished. There are at most \(p\) distinct noncore tagged vertices and at most \(p-1\) noncore vertices with at least two children (bound the branch count by the leaves in the two rooted forests). Including both core vertices, the reduced tree has at most \(2p+2\) vertices and \(2p+1\) edges. It admits a canonical plane version by ordering incoming branches according to the least tag label in their descendants, and keeping the root endpoint and its mate distinguished. The number of plane tree shapes in this size range is at most \(C_0^p\) by the Catalan bound. Assigning the \(p\) ordered labels to vertices, including several labels to the same vertex, costs at most \((2p+2)^p\le C_1^p p!\). For a reduced tree with \(k\) edges, reinstating a total of \(n\) edges costs at most \(\binom{n-1}{k-1}\), by the positive lengths of the subdivided edges (allowing all core lengths in this count only overcounts).

Order the marks (ball volumes) of the \(n\) edges from smallest to largest. The core edge comes first, and on each inbound branch the marks must increase away from the core. In extending a partially sorted order, the available next edges form a frontier of disjoint descendant subtrees, each containing at least one tag, so at most \(p\) choices are available at every step after the core. Thus there are at most \(p^{n-1}\) compatible complete orders. These two counts are separate: the first selects the abstract marked-routing skeleton but not the relative mark order; the second bounds the order simplices in the mark integral. Every actual ordered tuple is represented, with no omission when tags repeat or are internal vertices.

## 2. Bound the void using a fixed number of the largest balls

For each of the \(n\) edges use the nearest-neighbour ball centered at its outgoing source, taking the root's ball for the mutual edge and not using the mate's ball for that edge. These are \(n\) distinct sources. Any two centers are separated by at least the maximum of their two nearest-neighbour radii: each center has the other among its possible neighbours. Consequently the balls with half radii are pairwise disjoint in their interiors. For any chosen subset of source balls, their union has volume at least \(2^{-d}\) times the sum of that subset's volumes.

There is also a sharper bound for high dimension. Expand the smaller of any two balls to the larger radius, keeping its center fixed. Their intersection is inside the midpoint ball of radius at most \(\sqrt3/2\) times that radius. The original intersection volume is therefore at most
\(\epsilon_d\max(s_i,s_j)\), where \(\epsilon_d=(3/4)^{d/2}\). For a subset of at most \(j\) balls, the first two inclusion–exclusion terms give union volume at least \([1-(j-1)\epsilon_d]\) times their volume sum.

Using Mecke for the \(n\) nonroot skeleton vertices, impose the void of the unprescribed process in these source balls. Any further restrictions on prescribed points may be ignored for an upper bound after applying the union estimate on configurations satisfying the required separations. Rooting the undirected skeleton at zero, vertex positions can be parametrized by the independent edge displacements (unit Jacobian); each edge radial-volume variable has measure \(ds\) after integrating its directions. On one of the compatible complete orders \(0\le s_1\le\cdots\le s_n\), use a union bound from the largest \(\min(j,n)\) balls at coefficient \(c>0\). For \(n\ge j\), the resulting integral is
\[
 \int e^{-c(s_{n-j+1}+\cdots+s_n)}\,d s_1\cdots d s_n
       =(cj)^{-n}\frac{j^{j-1}}{(j-1)!}.                                \tag{2}
\]
Indeed in the successive gaps between these sorted marks the rates are \(cj\) for the first \(n-j+1\) gaps and \(c(j-1),\ldots,c\) for the remaining ones. For \(n<j\) the same integral is \(c^{-n}/n!\).

For a fixed \(d\), use \(c=2^{-d}\) and \(j=\lceil 2p/c\rceil\). For the high-dimensional hypothesis of the theorem, use \(j=2p,c=9/10\). In either case \(j=O_c(p)\) and \(p/(cj)\le2/3\). Summing the upper estimates over skeleton shapes and marks, for each reduced edge count \(k\) the contribution for \(n\ge j\) is bounded by the common \(C_2^p p!\) factor times
\[
  \frac{j^{j-1}}{(j-1)!}\sum_{n\ge k}\binom{n-1}{k-1}(2/3)^n
                    \le e^j 2^k .
\]
When \(n<j\), using \(\binom{n-1}{k-1}\le2^n\) bounds the analogous sum by \(\sum_n(2p/c)^n/n!=\exp(2p/c)\). Since \(k\le2p+1\) and \(j=O_c(p)\), these factors cost only \(C_c^p\). This proves \(\mathbb E[N_d^p{\bf1}_{E_d}]\le C_c^p p!\); the constant is absolute when \(c=9/10\). Dividing by \(p_d\ge1/2\) preserves the claimed form.

## 3. Tails and moment convergence

At fixed \(d\), summing the exponential power series gives a finite positive exponential moment under core conditioning. By (1), the typical law has a positive exponential moment as well (for example take half the core exponent and absorb the size factor). Markov's inequality gives the stated upper tail. In the high-dimensional regime (1) similarly gives a \(C^p p!\) bound for typical-root moments whenever the core estimate holds with \(p+1\); in particular every fixed moment is uniformly bounded, including the finitely many remaining small dimensions by the fixed-\(d\) proof.

For any fixed integer \(p\), the limiting typical Yule-mixture law has all moments finite. If its TV distance from \(N_d\) is at most \(C e^{-c d}\), truncate the \(p\)-power at a size cutoff \(e^{\delta d}\) with \(0<\delta<c/(p+1)\). The bounded contribution differs by \(O(e^{-(c-p\delta)d})\). The two discarded expectations are \(O(e^{-\delta d})\) by the next uniformly bounded moment. This proves exponential convergence of each moment under the stated coupling. No passage from TV to moment convergence without uniform integrability is used.