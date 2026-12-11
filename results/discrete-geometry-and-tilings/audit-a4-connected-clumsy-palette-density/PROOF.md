> **ID:** `Audit A4` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2014
> **Target / Source:** [Walzer–Axenovich–Ueckerdt (2014), §4 connected palettes](https://iag.math.kit.edu/downloads/discrete-math/MA-papers/a-walzer-ueckerdt-clumsy-domino.pdf)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Supporting Proofs:** [`supporting/root-clumsy-a4-audit.md`](supporting/root-clumsy-a4-audit.md)
> **Scope & Prior-Work Credit:** Credits Walzer–Axenovich–Ueckerdt Thm. 4 / §4 for the sharp single-connected-shape inequality and aperiodic examples. Scoped to sharp minimum over connected mixed palettes at fixed area (not exact density of each individual palette; disconnected §4 case unclaimed).
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and kernel-checked in Lean 4. Peer review remains open.

---

# Exact minimum clumsiness of connected polyomino palettes

**A4: sharp lower bound for connected palettes and an attaining packing.** Among all nonempty palettes of edge-connected lattice polyominoes with at most $`k`$ cells, the smallest occupied-cell density of a maximal translational packing equals $`k/Q_k`$, where

```math
Q_k=k^2-\lfloor(k-1)/2\rfloor^2-\lceil(k-1)/2\rceil^2 .
```

The lower bound holds for lower density over growing squares, hence also for the paper's upper-density convention. [Walzer–Axenovich–Ueckerdt](https://doi.org/10.1016/j.comgeo.2013.08.011), Theorem 4, already supply the attaining single L. Wave 52 proved the odd-case lower bound for arbitrary connected palettes. We close the even-case gap, not the unrestricted §4 question allowing disconnected polyominoes, nor the question of prescribed rotational orbits.

## Forest and surplus counts

Normalize each type $`A`$ at a fixed anchor. Choose an adjacency spanning tree, with $`h_A`$ horizontal edges and $`v_A`$ vertical edges. For types $`A,C`$, in the fiber $`a-c=z`$ join pairs that advance along the same unit step on the two trees. The graph is a forest by its injective projection into either tree. Across fibers, the number of edges is $`h_Ah_C+v_Av_C`$, so

```math
\delta_{AC}:=|A||C|-h_Ah_C-v_Av_C-|A-C|\ge0
```

is the sum over nonempty fibers of the number of components minus one.

Write $`p_A`$ for limiting placement frequencies along a subsequence of squares on which occupied-cell density tends to its liminf. The finite palette guarantees such a convergent subsequence. Let $`P=\sum_Ap_A`$, $`d=\sum_Ap_A|A|`$, $`H=\sum_Ap_Ah_A`$, $`V=\sum_Ap_Av_A`$, $`s=d/P`$, and $`m=(H-V)/P`$. Here $`P>0`$, since otherwise the translates of any fixed type would not all be blocked.

For a test type $`C`$, let $`N_C(x)`$ be the number of packed tiles meeting the test translate anchored at $`x`$. Maximality gives $`N_C(x)\ge1`$. Let $`e_C`$ be the limiting average of $`N_C(x)-1`$ on the same subsequence. Counting blocker incidences gives

```math
1+e_C=\sum_A p_A|A-C|. \qquad (1)
```

An incidence between a test anchor and an actual tile anchor can occur only at bounded distance; counting with either of them inside an $`n`$-by-$`n`$ square differs by $`O(n)`$. This also gives existence of the surplus limit. Every charge below is bounded in distance from its actual tile anchor, so it obeys the same boundary estimate. No periodicity, global regularity, or removal of zero-density defects is assumed.

Multiply (1) by $`p_C`$ and sum over $`C`$, dropping the nonnegative surplus and forest deficits. Since $`H+V=(s-1)P`$, this yields

```math
1\le d\left(f(s)-\frac{m^2}{2s}\right),\qquad f(s)=\frac{s}{2}+1-\frac1{2s}. \qquad (2)
```

For odd $`k`$, $`Q_k/k=f(k)`$, so this recovers the old lower bound. Now let $`k`$ be even and assume $`d<k/Q_k`$. Then $`f(s)-m^2/(2s)>Q_k/k=f(k)-1/(2k)`$. Since $`f`$ increases and $`f(k-1)<Q_k/k`$, we have $`s>k-1`$. Also $`m^2/(2s)<f(s)-f(k)+1/(2k)\le1/(2k)`$, yielding $`|m|<1`$.

If any test type has size $`b\le k-1`$, its forest bound, $`|h_C-v_C|\le b-1`$, and $`|m|<1`$ give

```math
\begin{aligned}
1 &\le d b-\tfrac{P}{2}[(s-1)(b-1)+m(h_C-v_C)] \\
&\le d[(b+1)/2+(b-1)/s]
\le d[k/2+1-1/(k-1)] <d Q_k/k<1 .
\end{aligned}
```

The middle bound uses $`s>k-1`$ and $`b-1\le k-2`$, including $`k=2`$. Hence all palette types have area $`k`$ and $`d=kP`$ under the assumption.

## Two surplus charges

**Fixed displacement.** If $`z=c_1-c_0\ne0`$ for two cells of test shape $`C`$, then

```math
e_C\ge\sum_{A:z\notin A-A}p_A. \qquad (3)
```

For each actual tile of such a type $`A`$, translate that tile by $`-z`$. It is disjoint from its original, so maximality supplies a hit $`y`$ in the translated tile belonging to a different packed tile. The test translate of $`C`$ anchored at $`y-c_0`$ meets the hitting tile at $`y`$ and the original tile at $`y+z`$. At a given test anchor every such charge has its original tile occupying the same cell $`y+z`$, so at most one charge is made there and at least one surplus incidence is available.

**A straight run.** If test shape $`C`$ has a horizontal run of $`\ell+1`$ consecutive cells, then

```math
e_C\ge\sum_A p_A(\ell-\mathrm{span}_x A)_+ . \qquad (4)
```

Here horizontal span means maximum minus minimum horizontal coordinate. For each actual tile $`A`$ of span $`a<\ell`$ and each integer $`j\in\{a+1,\ldots,\ell\}`$, translate it left by $`j`$ and pick a hit cell $`y_j`$ in a different packed tile. The fixed run of $`C`$ can cover the horizontal pair $`y_j,y_j+(j,0)`$ at exactly $`\ell-j+1`$ test anchors. For the fixed original tile, all its list sizes are distinct positive integers, so for any subcollection the largest list is at least as large as the subcollection. Hall's condition holds, and all its shifts can be charged at distinct test anchors. At any test anchor, each charged original tile has a strictly smaller-minimum-$`x`$ blocker: the hitting tile contains $`y_j`$, strictly to the left of the entire original tile because $`j>a`$. Therefore the blocker of smallest minimum $`x`$ cannot be charged. Charges come from distinct original tiles and number at most $`N_C(x)-1`$. The vertical version follows by interchanging coordinates.

## A dichotomy for the chosen test shape

Each type has $`h_C+v_C=k-1`$, so its imbalance $`u_C=h_C-v_C`$ is a nonzero odd integer. Choose $`C`$ with $`m u_C\ge0`$, which exists because $`m`$ is the placement-weighted mean of the imbalances.

**Case 1: $`\delta_{CC}>0`$.** A disconnected self-fiber contains two vertex pairs, say $`(c_1,d_1)`$ and $`(c_2,d_2)`$, in different components. Thus $`z=c_2-c_1=d_2-d_1\ne0`$. The two unique tree paths $`c_1\to c_2`$ and $`d_1\to d_2`$ have different ordered words of signed unit steps: if the words agreed, synchronizing steps would connect the pairs in that fiber. For any $`A`$ realizing $`z=a_2-a_1`$, its tree path from $`a_1`$ to $`a_2`$ disagrees with at least one of the two words. The corresponding two pairs in an $`A,C`$ fiber are disconnected. In fact a simple connecting path would project injectively to the unique paths in the two trees, synchronizing their words. Hence $`\delta_{AC}\ge1`$ for every $`A`$ realizing $`z`$. All remaining $`A`$ are covered by (3), so $`\sum_A p_A\delta_{AC}+e_C\ge P`$. By (1),

```math
1\le P\left[k^2-\frac{(k-1)^2+m u_C}{2}-1\right]\le P(Q_k-\tfrac12)<1 .
```

**Case 2: $`\delta_{CC}=0`$.** The cell adjacency graph of $`C`$ has no cycle. Otherwise use *all* adjacency edges in the first copy and the chosen tree in the second: each fiber is still a forest by projection to the second tree, and at least one extra edge of the first graph matches a tree edge of its direction in the second. The latter exists because a spanning tree must connect cells with distinct coordinates in that direction. This improves the self-bound, contradicting $`\delta_{CC}=0`$.

If there are horizontal edges, the unit-horizontal self-fiber consists of their starts. It is connected because the self-deficit is zero. A vertical step between two such starts in that fiber would require all four adjacency edges of a unit square, impossible in an adjacency tree. Hence this fiber joins starts only within the same row, and connects them by horizontal unit steps. They are all consecutive in one row, so there is a complete horizontal run of $`h_C+1`$ cells. The same holds for the vertical edges and $`v_C+1`$.

If $`u_C\ge1`$, then $`m\ge0`$ by the choice of $`C`$. Every tile $`A`$ has $`\mathrm{span}_x A\le h_A`$ because its spanning tree connects cells at both extremes. Applying (4) to the complete horizontal run gives

```math
e_C\ge\sum_A p_A(h_C-h_A)=P(u_C-m)/2 .
```

Combining with (1), dropping the nonnegative forest deficits, gives

```math
1\le P\left[Q_k+\frac12-\frac{m u_C+u_C-m}{2}\right]\le P Q_k<1
```

because $`m u_C+u_C-m=u_C+m(u_C-1)\ge1`$. If $`u_C\le-1`$, exchange the axes, negating both $`m,u_C`$, and use the vertical run. This proves the claimed lower bound.

## Attainment and priority

Put $`a=\lfloor(k-1)/2\rfloor,b=\lceil(k-1)/2\rceil`$ and use the prior L with cells $`(i,0)`$ for $`0\le i\le a`$, and $`(0,j)`$ for $`1\le j\le b`$. Let $`M=b(a+1)+a`$ and $`Q_k=2M+1`$. The map $`(x,y)\mapsto x-(a+1)y\pmod {Q_k}`$ is injective on the L, whose values lie in an interval of span $`M`$. The positive mixed-arm differences give every value $`0,\ldots,M`$, and their negatives fill the remaining residues. Placing copies at all anchors in the kernel is disjoint and maximal, of occupied density $`k/Q_k`$; this independently verifies the prior witness.

The original paper's [public text, §4 and Theorem 4](https://iag.math.kit.edu/downloads/discrete-math/MA-papers/a-walzer-ueckerdt-clumsy-domino.pdf), and the [authors' talk](https://kam.mff.cuni.cz/workshops/mcw/work19/axenovich.pdf#page=43), give the one-shape sharp value, not the all-connected-palette lower bound. The $`k=2`$ result is already covered by [Gyárfás–Lehel–Tuza](https://www.renyi.hu/~gyarfas/Cikkek/34_GyarfasLehelTuza_ClumsyPackingOfDominoes.pdf) and Goddard. Publication and public proof/Lean searches using title, authors and connected-palette formulas, direct GitHub default-tree check of Davis (22,513 paths, no matching problem path), and the complete immediate `problems` directory of Sniper (1,294 target folders/files; its two polyomino entries are unrelated), plus indexed TrueTuring and Is it solved? results, found no earlier all-connected mixed-palette theorem. This is a priority screen, not proof of novelty.
