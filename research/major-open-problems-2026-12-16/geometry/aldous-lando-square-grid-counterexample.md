# A counterexample to Aldous–Lando's square-grid length conjecture

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** There is a periodic straight-line Steiner network on the cities \(\mathbb Z^2\) that has stretch exactly \(\sqrt2\) and normalized length
\[
2-\frac{4-2\sqrt2}{9}=1.869825\ldots<2.
\]
This disproves [Aldous–Lando 2015, Conjecture 8.1, p.22](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=22). The paper's alternating diagonals construction controls only adjacent city pairs (Proposition 8.2); the sparse replacement below controls **all** pairs. This does not determine the minimum possible square-grid length, or give an upper bound on their worst-case function over all city configurations. Targeted primary and project catalogue searches found no earlier proof/counterexample to this exact assertion.

**Network.** Start with the ordinary unit horizontal/vertical grid. For every unit square with lower-left corner \((3i,3j)\), \(i,j\in\mathbb Z\), delete its four unit sides and insert the two full diagonals, with the common center a switching vertex. These modified squares are pairwise disjoint. The four unit roads removed per modified square are all different; the new total road length per square is \(2\sqrt2\). Hence the density is \(2-(4-2\sqrt2)/9\). Each nearest-city pair still connects with length at most \(\sqrt2\), by using the retained unit side, or in a modified square the two half-diagonals through its center. So the network is connected. For a missing unit side its endpoints have no single network edge between them, and every edge has length at least \(1/\sqrt2\) (after subdividing diagonals at centers). Thus the route of length \(\sqrt2\) through the center is optimal for that pair.

**Local diagonal rule.** Any two opposite corners of any unit cell have a route of length at most 2, contained in that cell. In a modified cell use its diagonal. In an unmodified cell at most one of its sides was removed: its adjacent modified squares would otherwise be at cell-grid distance exactly two, impossible for the \(3\mathbb Z^2\) selection. Of the two ordinary two-side L-routes, one therefore survives. This rule applies to either diagonal direction.

**All-pair bound.** By swapping axes and reflecting about the lines \(x=1/2\) or \(y=1/2\), all of which preserve the network, let the displacement be \((m,n)\) with \(m\ge n\ge0\). The case \(n=0\) follows by concatenating \(m\) nearest-city routes, each of length \(\le\sqrt2\). Let \(n\ge1\).

If the inclusive interval between the starting and ending row contains a row \(y\equiv2\pmod3\), that row has no removed horizontal unit road. Take positive diagonal unit steps to reach it, take all \(m-n\) additional horizontal steps on that row, then complete the remaining positive diagonal steps. Each diagonal costs at most 2 by the rule above, and each horizontal costs 1, giving route length at most \(m+n\le\sqrt2\sqrt{m^2+n^2}\). In particular this always applies for \(n\ge2\).

The only remaining case is \(n=1\) and the rows are \(3j,3j+1\). On these two rows the missing horizontal sides lie in the same columns \(x\equiv0\pmod3\) (a side from \(x\) to \(x+1\) is indexed by its left endpoint). Put the one diagonal step at one missing-side column in the horizontal span if there is one; otherwise put it anywhere in the span. Before and after it travel horizontally on the respective rows. There are at most \(\lceil m/3\rceil\) missing-side columns in the span before using the diagonal; each of the others, if used horizontally, costs at most \(\sqrt2\) instead of 1. Thus the route length is at most
\[
m+1+(\sqrt2-1)\max(0,\lceil m/3\rceil-1).
\]
For \(1\le m\le3\) this is \(m+1\le\sqrt2\sqrt{m^2+1}\). For \(m\ge4\) it is at most \(m+1+(\sqrt2-1)m/3\le\sqrt2\,m\), since \(2(\sqrt2-1)m/3\ge1\). These cases exhaust every lattice pair, proving the stretch bound.

The same bound holds for finite square-grid blocks by retaining the network in a square enlarged by one lattice unit: the displayed routes stay in the endpoint coordinate rectangle except for a detour at most one adjacent cell wide (the center route for a missing unit side). The boundary correction to total length is \(O(\text{side length})\).
