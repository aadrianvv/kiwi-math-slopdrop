# Tóth’s square-grid graph-spanner weight has order \(\varepsilon^{-3/4}\) per city

**Campaign priority.** The [earlier square-grid graph manuscript](PROOF.md) already has this identical weight order by the same sparse Farey interpolation mechanism, and also gives the sharp degree order. Keep the earlier result as canonical; this independent derivation is not a second closure.

Let \(S_N=\{0,\ldots,N-1\}^2\), \(N\ge2\). The Euclidean weight of an ordinary graph on these fixed cities is the sum of its edge lengths. Paths may change edges only at cities, not at geometric intersections elsewhere. For \(0<\varepsilon\le1\), let \(W_G(N,\varepsilon)\) be the smallest weight of a \((1+\varepsilon)\)-spanner in this convention.

**Theorem.** Uniformly in \(N\ge2\) and \(0<\varepsilon\le1\),
\[
 W_G(N,\varepsilon)\asymp N^2\min\{\varepsilon^{-3/4},\,N^3\}.
\]
This closes [Tóth’s explicit gap following Theorem 2](https://arxiv.org/pdf/2206.14911#page=3) in the planar integer grid, replacing the earlier \(O(\varepsilon^{-1}\log(1/\varepsilon)N^2)\) upper bound by the exact matching order. The source appeared at WG 2022 and in [*European Journal of Combinatorics* 118 (2024), 103927](https://doi.org/10.1016/j.ejc.2024.103927). We credit its existing lower bound and Farey-neighbor facts; the new upper uses sparse, nonuniform steps among intermediate directions and ordinary monotone graph paths. Searches did not locate the matching upper. The [earlier Steiner grid result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/aldous-lando-steiner-stretch-length-sharp.md) allows intersection junctions and is not the graph result proved here. No higher-dimensional grid conclusion or new number-theoretic algorithm is asserted.

## 1. Short directions and sparse refinements

Fix \(Q=\lceil 10\varepsilon^{-1/4}\rceil\). Work first with vectors in the closed octant \(\{(x,y):0\le y\le x\}\). For each reduced Farey fraction \(p/q\in[0,1]\) of denominator \(q\le Q\), allow the direction vector \((q,p)\) as an undirected unit of travel (of Euclidean length \(\sqrt{q^2+p^2}\), not necessarily length one). Their total weight is \(O(Q^3)\) by the elementary count in a radius-\(\sqrt2 Q\) disk.

Adjacent Farey vectors form a unimodular pair and their denominators sum to more than \(Q\); see [Tóth §6.1](https://arxiv.org/pdf/2206.14911#page=21). For each such pair call the shorter vector \(u\), set \(t=|u|\), and call the other \(w\). Every integer vector in their closed cone can be written \(a u+b w\) with nonnegative integers \(a,b\), since the determinant is \(\pm1\). There is no assumption about which vector has greater slope. In the axis along \(u\), the vectors \(w+k u\), \(k\ge0\), have axial projection \(A(k)=A_0+kt\), \(A_0=\langle w,u/t\rangle\ge Q/(2\sqrt2)\), and a common signed transverse projection of absolute value \(B=1/t\). We also have \(t\le\sqrt2 A_0\) because \(t\le|w|\) and their angular separation is at most \(\pi/4\).

For this pair put \(k_0=0\). As long as \(A_j=A(k_j)<B/\sqrt\varepsilon\), add the next integer
\[
  k_{j+1}=k_j+\max\left\{1,\left\lfloor \kappa\varepsilon t A_j^3\right\rfloor\right\},
       \qquad \kappa=1/10.
\tag{1}
\]
Stop at the first \(J\) with \(A_J\ge B/\sqrt\varepsilon\). Each step increases \(k\) by at least one, so this is finite. Allow the vectors \(w+k_j u\) for this sequence. The case \(J=0\) adds nothing, since \(w\) was already allowed. Finally take the reflections and coordinate interchanges of all allowed vectors to cover the plane. On \(S_N\) add each edge whose endpoint difference is an allowed vector (or its negative), provided both endpoints are in \(S_N\).

## 2. Exact stretching bound and the finite square

By symmetry take a target displacement \(v\) in the starting octant, and write \(v=a u+b w\) using an adjacent Farey pair whose cone contains it. If \(b=0\), use \(a\) copies of \(u\). Otherwise put \(x=a/b\ge0\).

* If \(x\in[k_j,k_{j+1}]\) and the gap is one, \(r=a-bk_j\) is an integer in \([0,b]\). Use \(b-r\) copies of \(w+k_j u\) and \(r\) copies of \(w+(k_j+1)u\). The two vectors have determinant of magnitude one and lengths at least \(A_0\). Their angle is at most \((\pi/2)A_0^{-2}\le\sqrt\varepsilon\), by the choice of \(Q\). The angle to their resultant of either vector used is no larger. Projection onto \(v\)'s axis gives path length at most \(\sec(\sqrt\varepsilon)|v|\le(1+\varepsilon)|v|\). The last inequality follows from \(\cos(\sqrt\varepsilon)\ge1-\varepsilon/2\) and \((1+\varepsilon)(1-\varepsilon/2)\ge1\).
* If \(x\in[k_j,k_{j+1}]\) and the gap is at least two, use \(b\) copies of \(w+k_j u\) and \(a-bk_j\) copies of \(u\). Put \(h=(x-k_j)t\). Per copy of \(b\), the path has length \(\sqrt{A_j^2+B^2}+h\), versus the target \(\sqrt{(A_j+h)^2+B^2}\). For \(g(A)=\sqrt{A^2+B^2}-A\) one has \(0\le-g'(A)\le B^2/(2A^2)\). By (1),
\[
  g(A_j)-g(A_j+h)\le \frac{B^2 h}{2A_j^2}
       \le \frac{\kappa\varepsilon A_j}{2}
       \le \varepsilon\sqrt{(A_j+h)^2+B^2}.
\]
* If \(x\ge k_J\), use the same second decomposition with \(J\). The direction of \(w+k_Ju\) is at angle \(\arctan(B/A_J)\le\sqrt\varepsilon\) from \(u\), so use the first case's projection estimate.

All displayed decompositions are identities with nonnegative **integer** multiplicities. Every vector used has both coordinates nonnegative in this octant, so any order of taking the steps stays in the coordinate rectangle between the two prescribed cities. The same holds in signed coordinates after symmetries. All vertices of the route are actual integer cities in \(S_N\), regardless of whether edges geometrically cross.

## 3. Total extra weight

Fix a Farey pair, and charge only the newly added vectors, not its starting \(w\). Before the stopping index, (1) gives
\[
 A_j+t\le A_{j+1}\le A_j+t+\kappa\varepsilon t^2 A_j^3\le 3A_j,
\tag{2}
\]
using \(A_j<B/\sqrt\varepsilon=1/(t\sqrt\varepsilon)\) and \(t\le\sqrt2 A_j\). Write \(A_*=\max\{t,(2/(\kappa\varepsilon t))^{1/3}\}\), which is comparable to \((\varepsilon t)^{-1/3}\) because \(t\le\sqrt2 Q=O(\varepsilon^{-1/4})\). The length of an allowed vector at axial projection \(A\ge A_0\) is \(O(A)\), as \(B\le1\).

The contributions at \(A_j<A_*\) total \(O(A_*^2/t)\), by the minimum step \(t\) and \(A_*\ge t\). For \(A_*\le A_j\) and \(j<J\), the floor in (1) is at least half its argument, so
\[
 A_j
 \le C\frac{A_{j+1}-A_j}{\varepsilon t^2 A_j^2}
 \le \frac{C'}{\varepsilon t^2}\int_{A_j}^{A_{j+1}}\frac{dA}{A^2}
\]
by (2). Summing those disjoint intervals gives \(O(1/(\varepsilon t^2 A_*))\). The final vector, if new, costs \(O(B/\sqrt\varepsilon)\) by (2), and
\[
  \frac{B}{\sqrt\varepsilon}
     =\varepsilon^{-1/2}t^{-1}
     =O(\varepsilon^{-2/3}t^{-5/3})
       \quad(t=O(\varepsilon^{-1/4})).
\]
Both earlier bounds are also \(O(\varepsilon^{-2/3}t^{-5/3})\). Each \(u\) can be the shorter member of at most two Farey pairs. Applying the disk count on dyadic shells therefore bounds the total extra vector length by
\[
 C\varepsilon^{-2/3}\sum_{0<|u|\le\sqrt2 Q}|u|^{-5/3}
     \le C'\varepsilon^{-2/3}Q^{1/3}
     =O(\varepsilon^{-3/4}).
\]
The starting vectors have the same order \(O(Q^3)\), and symmetries multiply by at most eight. Each vector contributes at most \(N^2\) copies in the finite graph. Independently the complete graph has weight \(O(N^5)\). This proves the claimed upper bound.

Finally, [Tóth’s Lemma 5](https://arxiv.org/pdf/2206.14911#page=5) gives \(W_G(N,\eta)\ge cN^2\eta^{-3/4}\) for \(N\ge2\eta^{-1/4}\), \(0<\eta\le1\). Set \(\eta=\max\{\varepsilon,(2/N)^4\}\) and use monotonicity \(W_G(N,\varepsilon)\ge W_G(N,\eta)\) to obtain the matching uniform lower, including the finite-size crossover.
