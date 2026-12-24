# High-density product domination on every infinite connected bounded-degree graph

**Research draft, 19 December 2026.** [Liggett and Steif (2006), §8, Questions 3–4, p. 242](https://www.numdam.org/article/AIHPB_2006__42_2_223_0.pdf#page=20) ask whether at high infection rates the upper invariant law of the symmetric contact process on a bounded-degree graph percolates whenever Bernoulli site percolation has critical value less than one, and whether it dominates every prescribed Bernoulli density below one. Both answers are yes for infinite connected graphs, in the intended scope (the abstract explicitly says infinite graphs). The latter comparison is uniform over the graph at a fixed degree bound, including graphs with leaves and arbitrarily large finite bushes. No fixed-rate comparison to the half-line (their Question 5) or claim about unbounded degrees is made.

## 1. Statement

Let \(G\) be an infinite connected graph of maximum degree at most \(D<\infty\), with recovery rate one at each vertex and infection rate \(\lambda\) independently on each ordered edge. Write \(\bar\nu^G_\lambda\) for the limit of the contact process from all ones and \(\pi^G_\rho\) for Bernoulli product measure. For any slab length \(h>0\), define
\[
 K=2(D+1),\qquad q=1-(1-e^{-h})^{1/K},\qquad
 p=q^2(1-e^{-\lambda h}).
\]
If \(p\ge3/4\), then
\[
 \bar\nu^G_\lambda\succeq \pi^G_{\Theta(p)},\qquad
 \Theta(p)=1-\left(\frac{1-p+\sqrt{1-p}}p\right)^2.                 \tag{1}
\]
Taking \(h=\lambda^{-1/2}\) gives \(\Theta(p)\to1\) as \(\lambda\to\infty\), uniformly over all \(G\) of this degree bound. With \(h=(\log\lambda)/\lambda\) for large \(\lambda\), the displayed bound is \(1-O_D((\log\lambda/\lambda)^{1/[2(D+1)]})\); this rate is not asserted sharp.

Indeed, Question 4 is (1) with \(\Theta(p)\) chosen above an arbitrary \(\rho<1\). If the Bernoulli site threshold \(p_c^{\rm site}(G)<1\), first choose \(\rho\in(p_c^{\rm site}(G),1)\); the increasing event of an infinite occupied component then gives Question 3. If one allows a countable disconnected graph, uniform domination holds componentwise when every component is infinite; an isolated finite component instead precludes domination at any positive density. The percolation implication remains valid for a countable disconnected graph with \(p_c^{\rm site}<1\), by restricting to an infinite component percolating at some \(\rho<1\).

## 2. A bounded-repetition walk through any finite test set

Fix an arbitrary finite test set \(A\subseteq V(G)\). In a rooted spanning tree of \(G\), take a ray from the root (by local finiteness) and retain only this ray and the finitely many root-to-\(A\) paths. The retained tree consists of the ray and finitely many finite bushes. Starting at the initial ray vertex, walk through each bush in depth-first order, returning to the ray after traversing that bush, then advance one step along the ray. This produces \(x_0,x_1,\ldots\), with consecutive vertices adjacent, meeting every vertex of \(A\). Each directed edge is traversed at most once: a bush edge is traversed once in each direction and a ray edge only forward. Each vertex occurs at most \(D+1\) times (first arrival or initial observation, plus at most one arrival along each incident tree edge).

The walk need not be injective, nor does it have to visit the whole graph. For every \(v\in A\) choose an index \(j(v)\) at which \(x_{j(v)}=v\). Distinct \(v\)’s have distinct chosen indices. Measuring only a finite \(A\) is enough to get stochastic domination on the countable product space, since it suffices to compare increasing cylinder functions.

## 3. Independent oriented percolation inside the graphical construction

Use the Harris construction on the retained tree. In the slab \(((n-1)h,nh]\), let \(R_{v,n}\) indicate no recovery at \(v\) and \(I_{j,n}\) indicate an infection arrow from \(x_{j+1}\) to \(x_j\). The former are independent Bernoulli(\(e^{-h}\)); the latter are independent Bernoulli(\(1-e^{-\lambda h}\)), independently of the former, because the reversed ordered edges for different \(j\) are distinct. If \(R_{x_j,n}=R_{x_{j+1},n}=I_{j,n}=1\), then either of \(x_j,x_{j+1}\) occupied at \((n-1)h\) forces \(x_j\) occupied at \(nh\). When starting at \(x_j\) it suffices to follow its vertical line; when starting at \(x_{j+1}\) use an arrow between the two death-free lines.

The same recovery indicator could be used at many \(j\)’s, not necessarily near one another. We avoid that dependence by splitting it *from below*. A given vertex appears as one of the two ends of \((x_j,x_{j+1})\) at most \(K\) times. For each fixed \(v,n\), assign an independent Bernoulli(\(q\)) copy to each of its \(k\le K\) incidences. Couple these with \(R_{v,n}\) so that a one in any copy entails \(R_{v,n}=1\): the chance that any copy equals one is \(1-(1-q)^k\le e^{-h}\), so if all copies are zero, set \(R_{v,n}=1\) with the extra probability needed to give the marginal \(e^{-h}\). Do this independently for every vertex and slab and separately from the arrow processes. The recovery Poisson process in each slab can be drawn conditionally on its resulting indicator, with the original independent Poisson law after averaging; no clock law is changed.

For each \((j,n)\) take the product \(Z(j,n)\) of the two copies assigned specifically to its two ends and of \(I_{j,n}\). These are independent Bernoulli(\(p\)) across *all indices and slabs*: all copy labels are distinct, even if the corresponding original vertex repeats, and each ordered edge clock is used only once per slab. The \(Z\)’s are smaller than the good events just described.

Start the contact process from all ones at time zero. On the index set \(\mathbb Z_{\ge0}\), start \(\eta_0\equiv1\) and iterate
\[
           \eta_n(j)=Z(j,n)\max\{\eta_{n-1}(j),\eta_{n-1}(j+1)\}.
                                                                  \tag{2}
\]
Inductively \(\eta_n(j)\le {\bf1}_{\{x_j\text{ occupied at }nh\}}\) simultaneously for every \(j,n\), even when several indices represent one physical vertex. The original process on \(G\) can be coupled above the retained-tree process simply by adding back its other infection arrows.

Extend the \(Z\)’s independently to negative \(j\). Starting both systems from all ones, the full-line (2) agrees *jointly* with the half-line (2) on every nonnegative index at every time, since the recursion there never reads a negative index. The full-line process is exactly \(d=1\) of [Ráth–Valesin (2022), Definition 3.5 and equation (24), p. 1816](https://pure.rug.nl/ws/portalfiles/portal/663834783/21_AIHP1214.pdf#page=10). Its upper invariant row law dominates Bernoulli product of density \(\Theta(p)\) by their [Theorem 3.8, p. 1817](https://pure.rug.nl/ws/portalfiles/portal/663834783/21_AIHP1214.pdf#page=11). Pass to the limits of the two finite-dimensional marginals as \(n\to\infty\) and select the indices \(j(v)\), \(v\in A\). This proves (1).

## 4. Prior scope

[Liggett–Steif §3(a)–(c), p. 231](https://www.numdam.org/article/AIHPB_2006__42_2_223_0.pdf#page=9) already give high-density domination on \(\mathbb Z^d\), a half-line, and graphs that have a spanning disjoint union of half-lines. They explicitly single out extension beyond this case, and their asymmetric examples do not contradict (1), which uses arrows in both directions on each retained bush. Their remark after Theorem 2.1 anticipates the discrete-time analogue proved by Ráth–Valesin. Ráth–Valesin use it on a lattice of good blocks for the separate spread-out threshold problem; here only their one-dimensional row comparison is imported. The new ingredient is the bounded-repetition tour and simultaneous independent splitting of shared recovery clocks, enabling comparison on arbitrary finite subsets of every bounded-degree graph. This is a fixed-time statement for the upper law, not domination throughout continuous space-time, and does not address near-critical Questions 1–2.
