# The Bukh–Matoušek–Nivasch triangle-stabbing deficit has sharp order in dimension

For \(d\ge2\) let \(c_{d,d-2}\) be the largest leading constant for the number of sample triangles that some affine \((d-2)\)-flat must stab in any large \(n\)-point subset of \(\mathbb R^d\), normalized by \(n^3\). Use ordinary closed triangles; all sample constructions below can be taken in general position.

**Theorem.** For every \(d\ge2\),
\[
 \frac{9}{100000(d-1)^2}
 \ \le\ \frac{1}{24}-c_{d,d-2}\
 \le\ \frac{1}{24(2d-1)^2}.
 \tag{1}
\]
In particular the deficit from the universal planar ceiling is \(\Theta(d^{-2})\); this does not determine the sharp constant at any previously unresolved fixed dimension or the limiting coefficient of \(d^{-2}\).

The second inequality is [Bukh–Matoušek–Nivasch, §1.2 Theorem 1.6](https://arxiv.org/pdf/0804.4464#page=4), which raises the optimal \(c_{d,k}\) problem and gives this lower bound for \(c_{d,d-2}\). The earlier \(1/24\) upper comparison just projects onto the complementary plane. The planar \(d=2\) value \(1/27\) is known, and [Daum-Sadon–Nivasch, §§1.2 and 3–4](https://arxiv.org/pdf/2001.00782#page=2) give \(c_{3,1}=1/25\) by analyzing the stretched grid and stretched diagonal. Their higher-dimensional line problem does not concern \((d-2)\)-flats for \(d\ge4\). The new part of (1) is the uniform-dimensional upper construction for triangle stabbing.

## 1. Generic centers and the affinity budget

Take \(K=10(d-1)\) points \(p_1,\ldots,p_K\) in generic position. They can be chosen to satisfy the following joint property: if an affine \((d-2)\)-flat \(L\) contains \(z\) specified centers and intersects each line of a collection of \(m\) disjoint pairs of other centers, then
\[
 2z+m\le2d-2.
 \tag{2}
\]
It suffices even to impose the weaker incidence condition that the two projected endpoint vectors relative to \(L\) be linearly dependent: choose a surjective affine map \(\pi_L:\mathbb R^d\to\mathbb R^2\) with zero fiber \(L\), and require \(\det(\pi_L p_i,\pi_L p_j)=0\) for each pair. The affine-flat parameter space has dimension \(2(d-2)+2=2d-2\). For each fixed \(L\), each prescribed zero fiber condition costs two dimensions, and each determinant costs one, since the rank-at-most-one pair in \(\mathbb R^2\times\mathbb R^2\) has dimension three. The pairs and single labels use disjoint coordinate blocks, so the dimensions add. In a finite system of graph charts for the Grassmannian this is a semialgebraic incidence set of dimension at most \(Kd+2d-2-2z-m\). Its projection to the list of centers has at most that dimension. When \(2z+m>2d-2\), the projection is null. A finite union over label choices proves (2). We may also require the centers distinct and confined to a fixed bounded region.

For any \(L\), group the nonzero vectors \(\pi_L p_i\) by their projective directions. In each group designate its two opposite rays arbitrarily and let their label counts be \(n_j^+,n_j^-\). Pair as many opposite labels as possible within each group. This supplies \(m=\sum_j\min(n_j^+,n_j^-)\) disjoint pairs between distinct nonzero projections. The corresponding ambient lines meet \(L\) (in fact at a point of their open segment). By (2), \(m+2z\le2d-2\), where \(z\) is the number of zero projections. Hence
\[
 \sum_j |n_j^+-n_j^-|=K-z-2m\ \ge\ K-4(d-1)+3z .
 \tag{3}
\]
In particular an additional completely arbitrary angular mass of size \(z/K\) cannot remove the positive unmatched mass bound \(1-4(d-1)/K=3/5\).

## 2. A planar deficit bound detects unmatched angular mass

Let \(\nu\) be an absolutely continuous angular law on the circle about zero for a planar probability distribution. Write \(A(\theta)=\nu((\theta,\theta+\pi))\), \(D(\theta)=A(\theta)-1/2\), and \(p_3\) for origin absorption by three independent vectors. Almost surely there are no angular ties or antipodal pairs. Failure occurs precisely when some one of the three angles starts an open semicircle containing the other two, and that starter is unique when it exists. Also \(\int A\,d\nu=1/2\), by interchanging two iid angles. Thus
\[
 \frac14-p_3=3\int D^2\,d\nu .
 \tag{4}
\]
Let \(J\) be an open circular arc of length less than \(\pi\), with endpoints \(l,r\) in orientation order. The opposite arc is \(J+\pi\). For \(f=d\nu/d\theta\), one has \(D'=f(\cdot+\pi)-f\) a.e. and \(D(\theta+\pi)=-D(\theta)\). Consequently
\[
 \begin{split}
 \int_{J\cup(J+\pi)} D^2\,d\nu
 &\ge\int_J D^2|D'|\,d\theta
 \ge \tfrac13|D(r)^3-D(l)^3|\\
 &\ge \tfrac1{12}|\nu(J+\pi)-\nu(J)|^3 .
 \end{split}
 \tag{5}
\]
Indeed \(D(r)-D(l)=\nu(J+\pi)-\nu(J)\), and a prescribed difference \(v\) between two numbers makes their absolute cube difference at least \(|v|^3/4\). The integrals are legitimate because \(D\) is absolutely continuous.

## 3. Uniform control of all flats and passage to a point set

Replace every generic center by an arbitrarily small, smooth unit-mass bump in an \(\eta\)-ball about it, giving weight \(1/K\) to each bump. Write \(\mu_\eta\) for this sampling law. With the Euclidean orthogonal projection onto the complementary plane followed by subtraction of the projected position of \(L\), stabbing a triangle is exactly origin absorption. The angular law \(\nu_{\eta,L}\) of each projected bump mixture is absolutely continuous. We claim
\[
 \liminf_{\eta\downarrow0}\inf_L
       \Bigl(\frac14-\Pr_{\mu_\eta}\{L\text{ stabs the random triangle}\}\Bigr)
 \ \ge\ \frac{27}{50000(d-1)^2}.
 \tag{6}
\]

To prove it, take an arbitrary contrary sequence of \(\eta\downarrow0\) and flats. The planes can be represented by orthonormal two-row maps and two-dimensional offsets. If the offset norm exceeds a common support radius, the stabbing probability is zero. Otherwise the frame/offset parameters are compact; pass to a limit giving \(L\) and its angular frame. For every center with nonzero limiting projected vector, all directions from its entire small bump converge uniformly to the corresponding limiting ray. For each of the at most \(K\) limiting projective groups, choose a small arc \(J_j\) about one ray so that the arcs \(J_j,J_j+\pi\) are pairwise disjoint. Eventually the bumps from all nonzero limiting centers have their mass in the corresponding arcs. The \(z\) remaining labels may contribute anywhere, but their entire mass is \(z/K\). Therefore (3) and disjointness yield
\[
 \sum_j\big|\nu_{\eta,L_\eta}(J_j)-\nu_{\eta,L_\eta}(J_j+\pi)\big|
 \ \ge\ \frac{K-z-2m-z}{K}\ \ge\ \frac35
\]
along this subsequence for all sufficiently small \(\eta\). Jensen’s inequality, (4) and (5) now give a deficit at least \(\tfrac14(3/5)^3/K^2=27/[50000(d-1)^2]\), a contradiction. This proves (6), without assuming angular convergence for the exceptional zero-projection labels.

For completeness, compactly supported smooth sampling laws transfer to deterministic point sets uniformly over \(L\). Parameterize the relevant projections by the same compact frame/offset space. For each fixed parameter, the indicator of triangle stabbing is a.s. stable under small changes of parameter: the projected law has a density, and zero can lie neither on a projected vertex nor a projected pair’s line with positive probability. If it is not on the projected triangle boundary, membership is stable. For any error tolerance \(\epsilon>0\), around each fixed parameter choose a small closed parameter ball for which the expected supremum of the indicator change relative to its center is at most \(\epsilon\), by dominated convergence. These oscillation indicators are measurable: use the continuous distance from zero to the convex hull of the projected triple and its minimum or maximum over the compact parameter ball. Finitely many interiors of such balls cover the parameter space. For an iid \(n\)-point sample, the U-statistics for these finitely many center indicators and oscillation indicators converge in probability to their respective means, since the fraction of overlapping pairs of triples is \(O(1/n)\), and nonoverlapping triples are independent. Uniformly over all parameters, the empirical triangle fraction is thus eventually at most the largest continuous probability plus \(O(\epsilon)\) with probability tending to one. Generic position and distinct points hold a.s.

First choose \(\eta\) using (6) and then let \(n\) tend to infinity in this uniform transfer. The tolerances can be arbitrarily small. Since \(\binom n3/n^3\to1/6\), division of the continuous deficit in (6) by \(6\) gives the first inequality of (1).
