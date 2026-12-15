# Independence from the volume and face-count Gaussian block

Dependent addendum to [POLYTOPE.md](POLYTOPE.md). This uses the repository's [mixed continuous–lattice theorem, display (1)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/2c4901063d72edfc30d99fa1556b6fc3892ebbc3/research/random-hull-mixed-gaussian/MIXED-TV.md), abbreviated M. No new marginal Gaussian approximation is claimed.

Take **uniform** sampling in a fixed full-dimensional polytope $K$, normalized to volume one, in either model. Put $q=\lfloor d/2\rfloor$ and
$$
 X_n=\big(n(1-|P_n|),f_0(P_n),\ldots,f_{q-1}(P_n)\big),\quad
 \Sigma_n=\operatorname{Cov}X_n,\qquad
 S_n=\Sigma_n^{-1/2}(X_n-\mathbb EX_n).
$$
Write $Y_n$ for the vector on the left of (1) in POLYTOPE.md. Then
$$
                (Y_n,S_n)\Longrightarrow ((Z_j)_{j<d},G)
 \tag{G1}
$$
with $G$ standard Gaussian in $\mathbb R^{q+1}$ independent of the entire lower intrinsic-volume vector. Here and below the indices $j$ start at one. The assertion is joint **weak** convergence, not total variation for the enlarged vector.

By M, $\lambda_{\min}(\Sigma_n)\to\infty$ and $S_n\Rightarrow G$. Indeed the wet-part parameter there diverges, and the rounding error becomes negligible after applying $\Sigma_n^{-1/2}$. It remains to prove independence. We work at fixed finite windows first.

## 1. Resampling a bounded set of windows

Use the coordinates of §3 of POLYTOPE.md. Fix a finite $M>0$ and let $D_n$ be the union over faces $F$ of dimensions $0,\ldots,d-2$ of the sets $|w|\le M$ in their respective coordinates. Thus $n|D_n|\le C_{K,M}$, since the Jacobian from physical to window coordinates is exactly $n$ and each tangential range is bounded. Write $\Theta_{n,M}$ for the family of image point processes in the windows.

We couple the sample to an identically distributed sample independent of $\Theta_{n,M}$. For Poisson sampling keep the exterior and resample $D_n$ independently. For iid sampling first generate two independent inside configurations, each with count $\operatorname{Bin}(n,|D_n|)$ and with independent uniform points inside given the count. Independently take **one common stream** of iid uniform points outside $D_n$. Complete each sample with as many entries from the start of the stream as it requires. The second sample has the right law and is independent of the first inside configuration. Only a tight number of points differ between the two samples. Denote by $X'_n,S'_n$ the quantities for the second sample.

We prove
$$
                        X'_n-X_n=O_{\mathbb P}(1).
 \tag{G2}
$$
Call the common exterior points the base. Its hull tends to $K$ in Hausdorff distance in probability: any fixed neighborhood of any vertex still has a volume bounded below outside $D_n$. In the iid case the base count is $n-O_{\mathbb P}(1)$ and, conditionally on the two inside counts, the additional stream entries are independent of the base. With probability tending to one none of those additional exterior points changes its hull. Indeed their number is tight and the relative exterior volume missed by the base tends to zero in probability, by Hausdorff convergence and volume continuity. Thus it suffices to compare each hull formed from the base by inserting its inside points to the base hull.

## 2. Localization of the changes

For any prescribed small error probability, choose compact sets
$$
                 A_F\subset\operatorname{relint}F\times
                   (\operatorname{int}_{U_F^\perp}C_F\cap\{|w|\le M\})
$$
so that, with at least the prescribed success probability for large $n$, all the inside points of both samples belong to a good window $A_F$ in their corresponding coordinates. This follows from the $L^1$ intensity convergence in §3 of POLYTOPE.md and the union bound, since the excluded boundaries have zero limiting measure. For each face the entire corresponding compact set lies a fixed positive distance inside the transformed body for large $n$. In fact the incident facet inequalities in those coordinates are fixed and strict there; the nonincident ones have positive slack on the compact tangential set. Thus a fixed ball about every good point is contained in the transformed body. Take a common lower bound $\rho>0$ on these radii.

In the coordinates of any face, consider any closed cap containing a good point $x$ and with open interior side free of base points. Except with probability tending to zero as $R\to\infty$ after $n\to\infty$, **all** such caps are contained in the radius-$R$ neighborhoods of the corresponding good sets. To see this, suppose the cap extends to a point $y$ with $|x-y|\ge R$. Move from $x$ by $\rho/2$ in the direction pointing into the cap halfspace. The closed ball of radius $\rho/4$ there is strictly inside the cap. The convex hull of that ball and $y$ contains, in the open halfspace, a cylinder of radius $\rho/8$ and length at least $R/4$ for large $R$, by using the first half of the segment towards $y$. Its starting center ranges over a fixed bounded set. A fixed spatial net of mesh sufficiently small compared with $\rho$ and a direction net of mesh $c\rho/R$ give $O_{K,M,\rho}(R^d)$ test cylinders of radius $\rho/32$ and length $R/8$, one contained in the displayed cylinder. Indeed approximate its initial center and unit direction and use the smaller length and radius, staying inside the swept balls on that first segment.

Each such test cylinder contained in the transformed body has original volume at least $c_\rho R/n$. Even on removing $D_n$ it has volume at least $(c_\rho R-C_{K,M})/n$. The probability of no base point there is at most $C_{K,M}e^{-c'_\rho R}$ in the Poisson model or in the iid model conditional on the inside counts with base count at least $n/2$. The complementary count event has vanishing probability. The union bound over the nets and finitely many faces proves the assertion.

Now insert a good point into the base or any intermediate hull along our comparison. Every visible old facet lies in a cap of the specified type: take the exterior halfspace of its plane, containing the inserted point. The same holds for each new facet, whose plane contains the inserted point and whose open exterior side has no old points. With probability tending to one the base is full dimensional, and general position holds almost surely, since the laws have densities. The change in volume is covered by the pyramids from the new point over the visible facets. By localization these lie in one bounded set in the chosen coordinates, of original volume $O_{K,M,\rho,R}(1/n)$. Also the union over all windows of the fixed enlarged neighborhoods has original volume $O_{K,M,\rho,R}(1/n)$; the number of points of the two samples in it is tight for fixed parameters. Every lost face belongs to some visible facet, since a nonvisible old facet persists together with all its subfaces. Every new face belongs to a new facet. Thus the changes in each face count are tight as well: a bound by the number of subsets of the local points suffices. With a tight number of insertions, first choosing the compacts and then $R$ for arbitrarily small error probability proves (G2).

## 3. Passing to the whole face processes

It follows that $S'_n-S_n\to0$ in probability. For fixed $M$, if $\psi$ is any bounded measurable function of the windows and $f$ is bounded Lipschitz, the independence in §1 gives
$$
 \mathbb E[\psi(\Theta_{n,M}) f(S_n)]
       -\mathbb E\psi(\Theta_{n,M})\,\mathbb E f(G)\ \to0 .
$$
In the coupling of POLYTOPE.md, for each fixed $M$ we may replace $\Theta_{n,M}$ by the corresponding limiting Poisson windows at vanishing error, since these agree with probability tending to one. The preceding expectation identity uses only the original joint law and does not require that the auxiliary resampling coupling coincide with this latter coupling. Every bounded continuous function of $(Z_j)_{j<d}$ is measurable with respect to the full family of limiting processes. Its conditional expectations on their increasing integer-radius windows converge in $L^1$ by martingale convergence. Apply the fixed-window conclusion to these conditional expectations, then let the radius increase. Finally $Y_n\to(Z_j)_{j<d}$ in probability in that same coupling, as proved in POLYTOPE.md. This proves (G1) by bounded product tests.
