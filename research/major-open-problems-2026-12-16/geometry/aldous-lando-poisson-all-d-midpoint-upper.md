# Sharp average length of small-stretch Euclidean networks in every dimension

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

Fix \(d\ge2\), and sample \(N\) independent uniform cities in a cube \(Q_N\subset\mathbb R^d\) of volume \(N\). Write \(L^{\rm graph}_{N,d}(\epsilon)\) for the minimum total length of a \((1+\epsilon)\)-spanner whose vertices are just the cities, and \(L^{\rm St}_{N,d}(\epsilon)\) for the corresponding optimum when arbitrary Steiner vertices are allowed. In the first case no switching at a crossing is needed or assumed.

**Theorem.** For fixed \(d\) and sufficiently small \(\epsilon>0\),
\[
\begin{split}
c_d\epsilon^{-(d^2-1)/(2d)}
&\le \liminf_{N\to\infty}N^{-1}\mathbb E L^{\rm St}_{N,d}(\epsilon)\\
&\le \limsup_{N\to\infty}N^{-1}\mathbb E L^{\rm graph}_{N,d}(\epsilon)
\le C_d\epsilon^{-(d^2-1)/(2d)}.
\end{split}
\]
Thus the exponent is sharp in the averaged, volume-normalized problem, whether or not Steiner vertices are allowed. In dimension 2 this gives exponent \(3/4\) for the [Aldous–Lando 2015 §1 scaling question](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=3) and its plain graph analogue. Aldous–Lando already had exponent \(3/4\) as an **upper** bound for the planar *Steiner* case ([Corollary 6.5](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=17)); their lower exponent was only \(3/8\) ([Proposition 7.1](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=19)). Our graph upper replaces a planarity-specific intersection argument with a midpoint graph. It does not assert a sharp constant, or limit existence for graph networks or in higher dimensions. Arbitrary deterministic point sets can have different exponents; we do not identify the worst-case Steiner exponent.

The lower side is proved in the [companion lower bound](aldous-lando-poisson-sharp-exponent.md): at \(R_0=\epsilon^{-(d-1)/(2d)}\), there are in expectation of order \(R_0^d\) per unit volume isolated pairs of length comparable to \(R_0\) in cylinders of aspect \(\sqrt\epsilon\). Every short route pays order \(R_0\) almost-parallel road length, and any two such pairs paying for the same road would force the other pair's endpoints into the isolated cylinder. We now prove the matching upper without switches at any crossings.

## 1. A deterministic midpoint graph

Let \(S\) be any finite point set in Euclidean \(d\)-space. Put \(R_0=\epsilon^{-(d-1)/(2d)}\). Fix \(0<c\le\min(1/144,1/(4d),1/24)\) and \(0<\epsilon\le1\). For a pair \(u,v\) with \(r=|v-u|\ge R_0\), set
\[
e=(v-u)/r,\qquad \delta(r)=c\epsilon R_0/r,\qquad h(r)=r\sqrt{\delta(r)} .
\]
Call a city a candidate midpoint if it lies in
\[
A(u,v)=\{u+t e+w:\ r/3\le t\le 2r/3,\ w\perp e,\ |w|\le h(r)\}.
\]
Neither endpoint lies in this cylinder. Add the direct edge for every pair with \(r<R_0\) and for every \(r\ge R_0\) whose cylinder contains no candidate city. We claim this graph always has stretch at most \(1+\epsilon\).

For a pair with a candidate \(z\), split through it. Each child distance is at most \(\sqrt{(2/3)^2+c}\,r<3r/4\), and
\[
|z-u|+|v-z|\le r+\frac{h(r)^2}{2}\left(\frac1t+\frac1{r-t}\right)
\le (1+3\delta(r))r.
\]
Recursively split any nonedge; child distances shrink by a fixed factor, so this stops in finite depth at edges of the graph. Along any branch, list nonterminal distances \(r_0,\ldots,r_k\). Then each \(r_i\ge R_0\) and \(r_{i+1}\le3r_i/4\); going backwards gives
\[
\sum_{i=0}^k\delta(r_i)
=c\epsilon\sum_{i=0}^k R_0/r_i
\le c\epsilon \sum_{j\ge0}(3/4)^j
=4c\epsilon.
\]
The concatenation of leaf edges is a walk. To bound its length, assign a branch transition to each child with probability its distance divided by the sum of the two child distances. For a leaf at distance \(r_\ell\), its probability times the root distance times the product of the actual elongation ratios (sum of child distances divided by their parent's distance) equals \(r_\ell\) by telescoping. Thus sum of leaf lengths is at most root distance times the maximum product of elongations along a branch. The last display bounds that product by \(\exp(12c\epsilon)\le 1+\epsilon\): use \(c\le1/24\) and \(\log(1+\epsilon)\ge\epsilon/2\) on \([0,1]\). The walk may be shortened if it repeats vertices. This is the asserted bound. A uniform per-split loss would accumulate with depth; the distance-dependent budget is essential.

## 2. Length expectation in the cube, including boundary endpoints

For any fixed \(u,v\in Q_N\) and \(r\ge R_0\), the candidate cylinder meets the cube in volume at least \(c_d' r h(r)^{d-1}\). Indeed \(h(r)\le r/12\), so along the inner axial segment with coordinates in \([5r/12,7r/12]\) one can pack at least \(C r/h(r)\) disjoint Euclidean balls of radius \(h(r)\), with centers separated by \(2h(r)\) (take the appropriate integer part plus one). All lie in the candidate cylinder and all their centers lie on the segment in \(Q_N\). Each ball retains at least a fraction \(2^{-d}\) of its volume inside \(Q_N\): in every coordinate use the direction towards the farther face, which is at distance at least half the cube side, and \(h(r)\le\sqrt c\, r\le r/(2\sqrt d)\le\text{side}/2\). The corresponding orthant of the ball lies in the cube. This establishes the volume bound uniformly, even for pairs on faces.

Since \(\epsilon^{(d-1)/2}R_0^d=1\), it reads
\[
|A(u,v)\cap Q_N|\ge c_d''\, (r/R_0)^{(d+1)/2}.
\]
Conditional on the distinct pair locations, the other \(N-2\) cities are uniform iid. For \(N\ge4\), the chance the long pair edge is included is therefore
\[
(1-|A(u,v)\cap Q_N|/N)^{N-2}
\le \exp\{-c_d''' (r/R_0)^{(d+1)/2}\}.
\]
For short pairs the conditional probability is 1. Summing the expectation over all unordered pairs, dividing by \(N\), and enlarging the displacement integral to \(\mathbb R^d\), bounds the expected length density of this particular graph by a \(d\)-dependent constant times
\[
\int_0^{R_0} r^d\,dr
+\int_{R_0}^\infty r^d e^{-c_d'''(r/R_0)^{(d+1)/2}}\;dr
=O_d(R_0^{d+1}).
\]
There are no unproved finite/infinite or expectation exchanges; this is a uniform expectation bound for \(N\ge4\). Together with the lower companion this proves the theorem.

**Priority comparison.** [Frieze–Pegden, §2](https://arxiv.org/abs/2111.09875) already use mandatory ‘lonely’ edges to lower-bound the number of edges of planar random-city graph spanners; their argument for the complete underlying graph, restricted to its characteristic distance shell, also gives the same order of weight lower bound in that graph-only setting. It does not apply to the Steiner lower bound or provide this upper weight bound.  The network can be viewed as a deterministic empty-cylinder rule, but the absence condition narrows relative to \(r\), with \(h(r)\) growing only as \(\sqrt r\) at this scaling; the variable angular budget is what gives a summable geometric stretch loss. Related fixed-cone constructions appear in Aldous–Lando §§4,6, but their near-quadratic angle estimate in §6 is for a Steiner union with switches at plane crossings, not the graph-only paths here. Worst-case sharp plain graph results of [Bhore–Tóth, *Minimum weight Euclidean (1+\(\varepsilon\))-spanners*, 2024](https://doi.org/10.1016/j.ejc.2024.103927) concern different quantifiers. Searches located these and modern deterministic lightness/sparsity results, but no matching random volume-normalized theorem with this upper mechanism.
