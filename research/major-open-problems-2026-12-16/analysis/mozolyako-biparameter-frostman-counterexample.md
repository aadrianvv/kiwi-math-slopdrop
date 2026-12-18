# There is no biparameter dyadic Frostman constant

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed. [Pavel Mozolyako, Six Topics in Analysis, §2](https://www.mathnet.ru/ConfLogos/2557/Program_014s.pdf#page=18) (Sirius, February 2025) asks whether for all separately dyadic-subadditive nonnegative costs \(\varphi\) on dyadic rectangles there is a finite Borel measure with \(\mu(R)\le C\varphi(R)\) and total mass \(\varphi(\text{root})\), for a universal \(C\). **No, even when \(\varphi\) is strictly positive, monotone under inclusion, and uniformly tends to zero as either side length tends to zero.** The obstruction is a large gap between the cost of a dyadic cover and the cost of any dyadic splitting partition.

The printed dyadic cells are half-open, while the mass line uses \([0,1]^2\). We use the meaningful normalization on the dyadic root \(U=[0,1)^2\) (or use the usual partition of \([0,1]\) which gives \(1\) to the last interval at every level, with the same proof). Mass placed outside the half-open root, while never tested, would vacuously satisfy a closed-square normalization and gives no Frostman statement.

### 1. The alternating-strip cover and its cost

Fix \(n\ge2\), put \(h=2^{-n}\) and \(N=2^{n-1}-1\). Partition \([0,1)\) into \(N\) disjoint stripes \(S_i=[(2i-1)h,2ih)\), \(1\le i\le N\), alternating with \(N+1\) gaps \(G_0,\ldots,G_N\): the first \(N\) gaps are \([2ih,(2i+1)h)\) for \(i=0,\ldots,N-1\), and the final gap is \([2Nh,1)\) of width \(2h\). All these intervals are dyadic. The following dyadic rectangles cover \(U\):
\[
\text{paid: } H_i=[0,1)\times S_i,\ V_i=S_i\times[0,1),\qquad
\text{free: }G_i\times G_j.
\]
A piece contained in a free rectangle costs zero; a piece contained in a paid strip costs one. No other piece may occur as a leaf.

For each dyadic rectangle with coordinate depths at most \(n\), let \(f(R)\) be the minimum total cost of a partition obtained by successive binary dyadic splits in either coordinate, depths never exceeding \(n\), with every leaf an allowed piece. There is always such a partition by refining to the depth-\((n,n)\) grid. Grafting two child partitions proves the two separate subadditivity inequalities. To restrict a splitting partition of \(R\) to a dyadic subrectangle \(R'\subset R\) in this grid, intersect each node with \(R'\), deleting empty branches and contracting a split with only one remaining child. Each retained split is precisely a dyadic split of the intersection: in that coordinate the test interval is either wholly in one child or contains the split interval. Each retained leaf remains contained in its original cover rectangle, so its cost cannot increase and no leaf fragments. Thus \(f(R')\le f(R)\); in particular \(f\) is monotone.

### 2. Crossing count

For each horizontal stripe \(H_i\), choose its horizontal representative line strictly inside the stripe, and on this line mark one sample point in the interior of each gap \(G_0,\ldots,G_N\) in the horizontal coordinate. Choose the same gap representatives for every horizontal line. Do the transposed construction on each vertical stripe \(V_j\). Every horizontal sample belongs to a paid leaf contained in that particular \(H_i\): it is outside all \(V_j\) and all free squares. Similarly a vertical sample belongs to a paid leaf contained in its own \(V_j\). No paid leaf is used by sample points from two lines, or by both types of sample: different strips of the same type are disjoint, and a horizontal sample lies outside every vertical strip. Along each line the samples in any one leaf form a consecutive run, because the intersection of a rectangle and the line is an interval.

In a disjoint partition subordinate to the cover, define a break along a sample line when two consecutive samples are in different leaves. At the crossing of \(H_i\) and \(V_j\), compare the horizontal pair of samples in gaps \(G_{j-1},G_j\) and the vertical pair in \(G_{i-1},G_i\). If neither is a break, the horizontal leaf and the vertical leaf must both contain the intersection of the two representative lines, by the interval property. These leaves are different (they contain different types of gap samples), contrary to disjointness. Thus every one of the \(N^2\) crossings gives a break, and each such break is associated to that single crossing. The used paid leaves number at least \(N^2+2N\) (sum the number of runs along the \(2N\) lines), even without assuming the partition came from successive splits. Conversely the slicing partition that keeps each \(V_j\) whole and then subdivides each gap column by the horizontal stripe/gap cut uses exactly \(N+(N+1)N=N^2+2N\) paid leaves. Thus \(f(U)=N^2+2N\), whereas \(f(H_i),f(V_i)\le1\) and \(f(G_i\times G_j)=0\).

### 3. All depths, positive costs, and failure of domination

Extend \(f\) to all dyadic rectangles by clamping each coordinate deeper than \(n\) to its depth-\(n\) ancestor: for \(R=I\times J\), with clamped rectangle \(\bar R=\bar I\times\bar J\), put
\[
\widetilde f(R)=\frac{|I||J|}{|\bar I||\bar J|} f(\bar R).
\]
Clamping preserves inclusion, and each length ratio is nondecreasing with inclusion. A split in a coordinate before depth \(n\) uses the finite subadditivity inequality; a split at or beyond depth \(n\) divides the corresponding factor exactly in two. Thus \(\widetilde f\) is monotone and separately subadditive. It tends uniformly to zero as either side length tends to zero (with \(n\) fixed). Set \(\varphi(R)=\widetilde f(R)+|R|\), preserving these properties and making every value strictly positive. Then
\[
\varphi(U)=(N+1)^2,\qquad
\sum_{\text{cover rectangles}}\varphi(R)\le2N+2,
\]
since the sum of cover areas is \(2p+(1-p)^2\le2\) for \(p=Nh\). For any Borel measure satisfying \(\mu(R)\le C\varphi(R)\), the cover therefore gives \(\mu(U)\le C(2N+2)\). Equality \(\mu(U)=\varphi(U)\) would force \(C\ge (N+1)/2\), unbounded as \(n\to\infty\).

The one-parameter separately subadditive principle is unaffected. The result uses only a fixed dyadic grid and no side-length restrictions beyond the exact problem. The stated conference problem and ordinary tree-based Frostman references were located; a targeted search did not find this monotone rectangular obstruction.
