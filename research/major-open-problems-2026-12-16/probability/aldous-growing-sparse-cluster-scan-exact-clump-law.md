# Exact sparse growing-cluster scan limits and the typical-cell clump law

**Research draft, 19 December 2026.** [Aldous, *Probability Approximations via the Poisson Clumping Heuristic* (1989), H1(b), (H1f), H1.1 and §H3](https://www.stat.berkeley.edu/~aldous/Book2/book.pdf#page=159) proposed the closest \(k\)-point cluster problem, predicting a Poisson-line clump constant as \(k\) grows in the planar disk case. We give a simultaneous \(k\to\infty\), sparse-tail limit, including the actual compound-Poisson distribution of the total exceedance volume and an exact determinant constant, for all fixed centrally symmetric convex windows.

**Priority boundary.** [Penrose (2002)](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/focusing-of-the-scan-statistic-and-geometric-clique-number/77657F25804E5F51AB02A125AAABDBCB) proved two-adjacent-integer focusing for scans with large domains. [Chan (2009), Theorems 2.1–2.2](https://doi.org/10.1239/aap/1253281058) proved fixed-ratio Poisson scan tails and a local inverse-volume representation. His [2007 preprint, Corollary 1](https://arxiv.org/pdf/0708.2764#page=10) also discusses a subsequent infinite-ratio limit. Neither result is a simultaneous sparse-array law; here the mean in one window may even tend to zero. The new claims are the joint sparse scan law and its typical-cell compound-Poisson volume, not the original straightening heuristic or sequential large-tilt limit by itself.

## 1. Statement

Let \(d\ge2\) be fixed and \(B=-B\) be any fixed compact convex body with interior in \(\mathbb R^d\). Sample either a Poisson process of intensity \(n\) or \(n\) iid uniform points on a unit-volume flat torus, or in the unit cube. In the cube require the whole scanning window to lie in the cube. Write \(S_n\) for the set of centers \(x\) where \(x+r_n B\) contains at least \(k_n\) points. Suppose
\[
 k_n\to\infty,\quad r_n\to0,\quad
 \mu_n=n|B|r_n^d,\quad \frac{\mu_n}{k_n}\to0,\qquad
 s_n=(k_n/r_n)^d\,P(\operatorname{Poi}(\mu_n)\ge k_n)\to s\in(0,\infty).
 \tag{1}
\]
Let \(S_B(du)\) be the surface area measure, including possible atoms. Define
\[
 \chi_B=\frac1{2^d d!\,|B|^d}
         \int_{(S^{d-1})^d}|\det(u_1,\ldots,u_d)|\prod_i S_B(du_i).
 \tag{2}
\]
Let \(P_B\) be the typical cell of the stationary Poisson hyperplane mosaic with signed normal–distance intensity \(S_B(du)\,ds/(2|B|)\) on \(S^{d-1}\times\mathbb R\), pushed forward to unoriented hyperplanes. “Typical” means a cell counted once, not the cell containing a uniformly chosen location. Then, with independent marks,
\[
 \Pr(S_n=\varnothing)\longrightarrow e^{-s\chi_B},
 \qquad
 (k_n/r_n)^d |S_n|\ \Longrightarrow\
       \sum_{j=1}^{N}|P_{B,j}|,\qquad N\sim\operatorname{Poi}(s\chi_B).
 \tag{3}
\]
For the unit ball \(\chi_B=(d/2)^d\,\mathbb E|\det(U_1,\ldots,U_d)|/d!\), with iid uniform sphere normals. In the planar unit disk this is \(1/\pi\): the relative-coordinate typical clump has mean area \(\pi\), giving precisely Aldous's predicted \(\pi r^2/k^2\) at original scale. For \(k\to\infty\), \(k=o(\log n)\), the threshold radius in (3) can equivalently be chosen by the unique small-\(\mu\) solution
\[
 n |B|\,k^d\,\mu^{k-1}e^{-\mu}/k!=s,\qquad r=(\mu/(n|B|))^{1/d}.
 \tag{4}
\]
This gives the critical survival distribution of the smallest scanning radius that encloses \(k\) sampled points.

## 2. Conditional local field and two-window bound

Work first on the torus in the Poisson model, writing \(k,r,\mu,p\) for the parameters and \(p=\Pr(\operatorname{Poi}(\mu)\ge k)\). At a fixed occupied test center the overshoot \(J=(\#(rB)-k)\), under \(\#(rB)\ge k\), satisfies \(P(J\ge j)\le [\mu/(k+1)]^j/(1-\mu/(k+1))\). This follows by term-to-term ratios. In particular \(J=0\) with probability tending to one and its fixed positive exponential moments are uniformly bounded. Conditioned on exactly \(k\), the points in \(rB\) are iid uniform and its exterior retains its original independent Poisson intensity.

Consider any fixed finite list of proposed nearby shifts \(z_i r/k\) in center position. The mean number of exterior points that might enter any of these windows is \(O(\mu/k)=o(1)\): line slicing in the shift direction bounds each translated symmetric difference of \(B\) by a constant times the shift. On the event with none of these entering points and \(J=0\), every proposed window on a specified sublist is occupied iff all \(k\) interior points lie in its intersection with the original. The conditional probability is thus, up to \(o(1)\), the \(k\)-th power of the relative volume of \(B\cap\bigcap_i(B+z_i/k)\). The elementary first variation is
\[
 k\bigl(|B|-|B\cap\bigcap_i(B+z_i/k)|\bigr)
      \longrightarrow \int_{S^{d-1}}\max(0,\max_i[-u\cdot z_i])\,S_B(du).
 \tag{5}
\]
For clarity, use radial coordinates about an interior point. At a boundary point with unique normal \(u\) on the radial ray of direction \(e\), the first radial change under \(t z_i\) is \(t\,u\cdot z_i/(u\cdot e)+o(t)\). The two bounds follow from the support inequality at the original point and at the translated radial point's original preimage; its normals converge to \(u\). Uniform first-order bounds follow by containing each translate between two \(1\pm O(t)\) scaled copies, using an interior ball. For the intersection, take the minimum over the finite radial functions, including the original, in the polar volume formula. Dominated convergence and the radial surface Jacobian give (5). This applies to every convex \(B\), including polytopes. It also applies when the finitely many \(z_i\)'s converge, by the same slicing bound.

Since \(S_B\) is even, the joint limits of occupied indicators in the relative coordinates are exactly those of membership in the zero cell \(C\) containing \(0\) of the stated hyperplane mosaic. Indeed the hyperplanes can be presented with distance \(v\ge0\), normal \(u\) pointing away from zero and intensity \(S_B(du)\,dv/|B|\); the cell is the intersection of \(\{z:u\cdot z\le v\}\). Its void probability for all proposed points gives the exponential of minus (5) divided by \(|B|\). The joint probabilities of joint membership determine the binary vector law, and no fixed point other than \(0\) falls on a random boundary hyperplane with positive probability.

We also need a uniform two-window estimate. For centers differing by \(y\) within \(C_B r\), put \(q=|rB\setminus(y+rB)|/(r^d |B|)\). Slicing along \(y\), a fibre of length \(L\) loses \(\min(|y|,L)\); the fibres through a smaller inscribed ball show that \(q\ge c_B\min(|y|/r,1)\). Given count \(k+J\) at the origin the lost points have law \(\operatorname{Bin}(k+J,q)\) and the gained points independent \(\operatorname{Poi}(\mu q)\). Their difference must be at most \(J\) for the second count to reach \(k\). Chernoff at a fixed positive parameter, with the overshoot exponential moment bound, gives
\[
 \Pr(y\text{ occupied}\mid0\text{ occupied})
       \le C\exp(-c k q)\le C\exp(-c_B' k |y|/r)
       \quad(|y|\le C_B r).
 \tag{6}
\]
For example the conditional exponential factor is at most \(\exp[-kq(1-e^{-1})+\mu q(e-1)]\,\mathbb E e^J\). This bound includes disjoint original windows within the bounded multiple of \(r\).

## 3. Grid clumps, weak dependence and the marks

Use a periodic cubic grid of mesh \(\delta_n\sim a r/k\), with fixed \(a>0\). There are \(m_n=\delta_n^{-d}\) centers and \(m_n p\to s a^{-d}\). Distances between grid points measured by the corresponding lattice \(a\mathbb Z^d\), modulo the grid period, tend to the scaled physical distances. Fix \(R>0\). Give every grid point an independent continuous priority. Accept an occupied point only if it has least priority among occupied points at lattice distance \(<R\) from it (including itself); write \(D_{x,R}\) for the number of such occupied points. A nonempty occupied set always has an accepted representative. For any function \(f:[0,\infty)\to[0,1]\), further keep an accepted point independently with probability \(f(a^d D_{x,R})\), using an extra uniform mark. From §2 the expected number kept tends to
\[
      s\,a^{-d}\mathbb E\left[\frac{f(a^d D_{a,R})}{D_{a,R}}\right],
      \qquad D_{a,R}=\#(C\cap a\mathbb Z^d\cap B_R(0)),
      \tag{7}
\]
where the neighbor stencil uses the open Euclidean ball. Only a fixed finite set of relative shifts is involved.

The keep indicators have a dependency graph of range \(C_B r+O(Rr/k)\), since they inspect only the union of input windows about their inspected grid neighbors and independent priorities there. Each event implies occupancy, so the first [Arratia–Goldstein–Gordon Chen–Stein](https://doi.org/10.1214/aop/1176991491) error sum is \(O(m_n(k/a)^d p^2)=o(1)\) by (1) and \(r\to0\). Two accepted points cannot be at lattice distance \(<R\). For the remaining dependency pairs (6) bounds the second error sum, in limsup, by
\[
           C s a^{-d}\sum_{h\in\mathbb Z^d:\ a|h|\ge R} e^{-c a|h|},
 \tag{8}
\]
which tends to zero as \(R\to\infty\) for fixed \(a\). Thus the probability of no kept point is asymptotic in the successive limits \(n\to\infty,R\to\infty\) to the exponential of minus (7) with \(D_{a,\infty}=\#(C\cap a\mathbb Z^d)\). The zero cell is bounded almost surely: the even normal measure spans the space and supplies hyperplanes in finite opposite direction neighborhoods with bounded random distances.

Using \(f\equiv1\) gives the grid void law. For the grid's scaled occupied volume \(a^d\sum_x \mathbf1_{\{x\ {\rm occupied}\}}\), apply (6) also to all pairs with scaled lattice distance in \([R/2,2R]\). The chance of any such pair has the same vanishing tail as (8) with \(R/2\). When there is no such pair, distance \(<R/2\) on the occupied points is an equivalence relation, by the triangle inequality. These groups have diameter \(<R/2\) and are separated by \(>2R\). They each have one accepted point and their size is its \(D_{x,R}\). Hence the grid occupied volume is the sum of those representatives' marks \(a^dD_{x,R}\), apart from an event with probability tending to zero in the successive limits. For \(f(v)=1-e^{-\zeta v}\), \(\zeta\ge0\), the no-kept probability is exactly the Laplace transform of that marked representative sum. This proves the grid version with the exponents in (7).

## 4. Finer grids and actual scanning

The intensity of cells of the limiting mosaic is exactly \(\chi_B\). For example each cell can be counted at its vertex minimizing a fixed generic linear height. Such a generic height avoids the edge directions almost surely by Fubini, including facet-normal atoms. The mosaic has bounded cells and almost surely no extra hyperplane through an independent \(d\)-tuple's intersection, because the offsets have continuous distributions. At each vertex exactly one of the \(2^d\) incident cells has that vertex as its height minimum (choose the incident cone whose edge rays all increase height). The intensity of these vertices is (2) by the Poisson formula on unordered \(d\)-tuples and the Jacobian \(|\det(u_1,\ldots,u_d)|\) of the signed offsets; the factor \(2^{-d}\) is the passage from outward unsigned offsets to signed offsets with full-sphere normals.

Use a uniformly shifted \(a\)-grid independent of this stationary mosaic. Each lattice point divides one unit per occupied cell evenly with the other lattice points in its cell; weight this unit by \(f(a^d\,\#\{\text{lattice points in cell}\})\). Stationary mass transport from lattice points to the cell's representative vertex gives
\[
 a^{-d}\mathbb E\left[\frac{f(a^dD_{a,\infty})}{D_{a,\infty}}\right]
 =\chi_B\,\mathbb E^{\rm typ}
       \big[f(a^d\#(P_B\cap\text{grid}))\mathbf1_{\{P_B\cap\text{grid}\ne\emptyset\}}\big].
 \tag{9}
\]
On the sending side the lattice Palm sees the (volume-biased) zero cell; on the receiving side each cell is counted once. Every fixed cell has a ball inside and boundary of Lebesgue measure zero, so it is hit by every sufficiently fine grid and \(a^d\#\to|P_B|\), uniformly in the shift. Dominated convergence makes (9) tend to \(\chi_B\) for \(f\equiv1\) and to \(\chi_B\mathbb E^{\rm typ}(1-e^{-\zeta |P_B|})\) for the Laplace functions. In particular no unjustified inverse-volume uniform integrability over thin cells is needed.

For continuum scanning, a point and the nearest grid center are within \(C\delta_n\). Since \(B\) contains a fixed ball, compare centered windows at radius \(r\) with grid windows at radii \(r\pm C_B\delta_n\) by containment in either direction. At each changed radius the ratio of upper-tail probabilities to \(p\) tends to \(\exp(\pm d C_B a)\): it suffices to take the ratio of the respective \(k\)-point Poisson masses by the overshoot bound, use \(k\log(\mu_\pm/\mu)\to\pm d C_B a\), and \(\mu_\pm-\mu=o(1)\). The hypothesis (1) thus holds for the changed radii with those modified \(s\)'s. A grid void test at the original radius is one side of the continuum void sandwich and a grid test at the enlarged radius supplies the other. Let \(a\downarrow0\) in (7)–(9). For volumes, the same nested-radius comparison holds for all test points in the grid voxel. Hence the expected absolute difference between the scaled continuum occupied volume and the grid-voxel occupied volume is bounded in limsup by \(s(e^{d C_B a}-e^{-d C_B a})\), which tends to zero. The factor \((k\delta_n/r)^d\) in the voxel volume tends to \(a^d\) and the expected count stays bounded for each fixed \(a\). This proves both formulas in (3) on the torus.

For the cube, couple the torus and cube using the same sample. Windows centered farther than \(C_B r\) from the boundary coincide in both models and fit in the cube. The scaled expected exceedance volume on the discarded boundary strip is \(O(r\,s_n)=o(1)\). Occupancy anywhere on that strip is also negligible: the inflated-radius grid bound uses \(O(rm_n)\) candidate centers and probability \(O(p)\) each at each fixed \(a\). The limit therefore holds with windows contained in the cube.

Finally (1) implies \(k=o(\log n)\). In fact \(s_n=n|B| k^d p/\mu\le C n k^{d-1}e^k(\mu/k)^{k-1}\), which for any fixed \(M\) is eventually at most \(C_M n k^{d-1}e^{-Mk}\). Since \(s_n\) stays bounded away from zero, let \(M\) grow. Thus replacing intensity \(n\) by \(n\pm n^{2/3}\) at the same \(k,r\) changes the critical parameter by \(1+o(1)\), again by the ratio of the \(k\)-point Poisson masses. Coupling counts along a single iid arrival sequence sandwiches the fixed-count model by those two Poisson models with probability tending to one; void events and occupied volumes are monotone in sample size. This gives (3) for fixed counts. For (4), the left side increases up to \(\mu=k-1\); at any fixed positive ratio \(\mu/k<1\) it diverges when \(k=o(\log n)\), by Stirling. Its small solution has \(\mu/k\to0\), \(r\to0\), and gives (1) by the overshoot estimate. This completes the stated growing-\(k\) scan law.
