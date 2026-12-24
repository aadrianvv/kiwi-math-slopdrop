# Planar Brownian path soup: subcritical decay and convergence of the lattice threshold

Proposed proof, 19 December 2026. This is the reverse direction to the [planar critical nonpercolation and supercritical transfer](erhard-martinez-poisat-planar-critical-nonpercolation-and-transfer.md), answering the global threshold comparison for the planar version of [Erhard–Martínez–Poisat’s question (4), §1.3](https://arxiv.org/pdf/1311.2907#page=6). We use the exact finite-window contact coupling of the [earlier companion](erhard-martinez-poisat-finite-walk-cloud-contact-sets.md). Neither dimension three nor convergence within a shrinking critical window is asserted.

## 1. Statement

Fix \(T>0\). The planar Brownian path soup is the union of duration-\(T\) independent standard Brownian traces \(K_x\) from a Poisson cloud of intensity \(\lambda\). Write \(\lambda_c=\lambda_c(T)\) for its occupied percolation threshold. In the lattice version, independent \(\operatorname{Poisson}(\lambda h^2)\) clouds at sites of \(h\mathbb Z^2\) take \(\lfloor2T/h^2\rfloor\) simple nearest-neighbor steps. Its edges indicate two traces visiting a common vertex. We use the interpolated traces in geometric events; two nearest-neighbor lattice segments that intersect share a lattice endpoint, so this does not change the graph.

For sup-norm boxes \(B_r(x)=x+[-r,r]^2\), let \(\theta_n(\lambda)\) be the probability that a connected occupied path touches \(B_1(0)\) and \(\partial B_n(0)\) in the Brownian model. Denote the analogous lattice probability, with initial box about any \(x\), by \(\theta_n^{(h)}(\lambda,x)\). Local finiteness ensures the equivalence of contact components and occupied components as in the companion.

**Theorem.** There are \(a,C>0\) such that \(\theta_n(\lambda)\le Cn^{-a}\) for all \(\lambda\le\lambda_c\). For any fixed \(0<\lambda<\lambda_c\), there are \(c,C,b>0\) with \(\theta_n(\lambda)\le C\exp(-c n^b)\). For that fixed \(\lambda\), there are also constants \(c',C',h_0>0\) such that
\[
 \sup_{0<h<h_0}\sup_x\theta_n^{(h)}(\lambda,x)
   \le C'\exp(-c'n^{\log 2/\log 10}).
\]
In particular the lattice is nonpercolating at every fixed subcritical Brownian intensity for all sufficiently small \(h\), and \(\lambda_c^{(h)}(T)\longrightarrow\lambda_c(T)\).

The annulus recursion in §4 is the elementary two-independent-box form of the finite-size method already used for **ball** Boolean percolation in [Erhard–Martínez–Poisat, Proposition 2.2, Lemma 2.3 and Appendix A](https://arxiv.org/pdf/1311.2907#page=8); it is recorded here for traces and uniformly in \(h\). The random-boundary exploration in §3 follows the strategy of [Duminil-Copin–Raoufi–Tassion, *Subcritical phase of \(d\)-dimensional Poisson–Boolean percolation and its vacant set*, §3](https://arxiv.org/pdf/1805.00695#page=7). Their result is for balls. Here a preliminary planar power bound and a growing Gaussian-radius truncation yield uniformly small revealment without their comparison of different radius classes of pivotal balls. The key input for that preliminary bound is the companion's planar digital exact-contact mechanism, not the lack of an infinite component alone.

## 2. Uniform planar power bound through the critical point

For a fixed physical \(L\), use the digital rectangles of the companion's §3 with half-width \(L/4\) and half-length \(5L/4\), and meshes \(\delta=L/(4m)\), integral \(m\to\infty\). At \(\lambda_c\) there is an \(\varepsilon>0\) such that for every sufficiently large \(L\) the limsup of the occupied-star long crossing probability over these meshes is at most \(1-\varepsilon\). Otherwise, for any such \(L\) with larger limsup, a sequence of finer meshes restores a strict-margin chain of whole Brownian grains for each of the six block rectangles with probability at least \(1-\varepsilon-Ce^{-cL^2}\), by that section's finite trace argument. This bound is the same at all the needed translations and rotations. Pick \(\varepsilon\) so that, for large \(L\), the union bound for six rectangles exceeds the fixed high-density block threshold of the companion's §4. That would give percolation at \(\lambda_c\), contradicting the companion theorem. The Gaussian error and the dependence-range threshold are both independent of \(L\).

Thus at every sufficiently large scale \(R=L/4\) choose a mesh with occupied long crossing failure at least \(\varepsilon/2\). The companion's §2, by square-grid matching and Köhler-Schindler–Tassion for the vacant bond field, makes four vacant long crossings in the annulus with inner half-side \(3R\) and outer half-side \(5R\) with probability at least a constant \(\eta>0\). These give an actual polygonal winding walk in the complement. Localize by using only starts in \(B_{10R}(0)\setminus B_{1.5R}(0)\) and displacement at most \(R/10\). The localized event is at least as likely, and with probability at least \(1-Ce^{-cR^2}\) all relevant original cells coincide with the localized ones. Take disjoint source annuli at scales \(R,32R,32^2R,\ldots\), starting with \(R=\sqrt{A\log n}\) for large \(A\), and keep only scales up to \(n/16\). There are at least \((\log n)/(2\log 32)\) such scales for large \(n\). The probability none of their independent confined events occurs is at most \((1-\eta)^{(\log n)/(2\log32)}\); the total probability of any omitted relevant grain is \(O(n^{-3})\). Any one restored winding walk blocks \(B_1(0)\) from \(\partial B_n(0)\). This proves the claimed power bound at \(\lambda_c\) and hence, by monotonicity, uniformly below it.

## 3. Sharp subcritical decay via a truncated decision tree

Choose \(0<\zeta<\min(1/8,a/16)\), and for each fixed large \(n\) retain only grains of maximal sup-norm displacement \(M_x\le L_n=n^\zeta\). Let \(f\) indicate the one-arm event in this truncated process and let \(u_n(\lambda)=\mathbb E_\lambda f\). It is enough to use starts in \(B_{n+L_n}(0)\): an actual connecting path can be cut at its first hit of \(\partial B_n(0)\), and any grain contributing to the resulting path touches \(B_n(0)\). Conversely a path using this source box is a path in the full truncated process. Equivalently, test whether a component of the whole-grain contact graph in this **finite** source box touches both target sets; the possible use of whole traces outside \(B_n\) does not matter because of first-exit trimming. Partition the source box into its intersections with unit mesh squares. These marked Poisson configurations are independent product coordinates; the mark measure is the original Brownian law restricted to \(M_x\le L_n\), without renormalizing it.

Here is a randomized algorithm deciding \(f\). Pick \(s\) uniformly in \([2,n-1]\), independently of the soup. Reveal all source squares of distance at most \(L_n\) from \(\partial B_s(0)\), and record all revealed grains meeting that surface. Repeatedly inspect any unrevealed source square at distance at most \(L_n\) from a revealed grain in one of these discovered components, and update the known components. A revealed grain can enter a component later; use its full trace then. Stop when no such square remains. Any true contact with a discovered grain would require its source to be in some inspected square. Thus all components touching the intermediate boundary have been completely determined. Any path from \(B_1\) to \(\partial B_n\) must meet the intermediate boundary, so testing the discovered components decides the event under every completion of the unqueried inputs. No endpoint boxes are queried deterministically: their contact is tested only within the discovered components.

For a fixed coordinate square centered at \(y\), the probability, over \(s\), that \(\bigl|s-|y|_\infty\bigr|\le\sqrt n\) is \(O(n^{-1/2})\). Outside this band, for sufficiently large \(n\), the square cannot be revealed at initialization. If it is subsequently revealed, some discovered path from its enlargement \(B_{L_n+2}(y)\) reaches \(\partial B_s(0)\). Cover the enlargement by \(O((1+L_n)^2)\) unit boxes. Each box center is at least \(\sqrt n/2\) from \(\partial B_s(0)\). The full, untruncated power bound in §2 and translation invariance bound the probability in each one by \(C n^{-a/2}\), uniformly in \(s\) outside the band and \(\lambda\le\lambda_c\). Thus the maximum revealment over all coordinates is at most
\[
 \Delta_n\le C\bigl(n^{-1/2}+(1+L_n)^2 n^{-a/2}\bigr)\le C n^{-b_0}
 \tag{1}
\]
for some \(b_0>0\).

For completeness, write \(\mu_n(dz)\) for the intensity-one measure on finite source-mark space after truncation. Because \(f\) is increasing under insertion and bounded, its exact Poisson derivative is
\[
 u_n'(\lambda)=\int\mathbb E_\lambda[D_z f]\,\mu_n(dz), \qquad
 D_z f=f(\eta+\delta_z)-f(\eta)\in\{0,1\}.
 \tag{2}
\]
This follows by differentiating the finite-measure Poisson series, or by adding an independent process of intensity \(d\lambda\,\mu_n\) and bounding the probability of two insertions by \(O((d\lambda)^2)\). The resampling influence of one input square \(i\) is \(I_i=2\mathbb E_\lambda\operatorname{Var}(f\mid\eta\text{ off }i)\). Conditional [Poisson Poincaré (Last–Penrose, Theorem 18.7)](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=205) bounds it by \(2\lambda\int_{i}\mathbb E_\lambda[(D_zf)^2]\mu_n(dz)\); summing and using (2) gives \(\sum I_i\le2\lambda u_n'(\lambda)\). The [product-space OSSS inequality](https://arxiv.org/abs/cs/0508071) (or the explicit general product formulation in the cited Duminil-Copin–Raoufi–Tassion paper, Theorem 7) now yields
\[
 u_n(1-u_n)\le C\Delta_n\lambda u_n' .
\]
For \(0<\lambda<\lambda'<\lambda_c\) fixed, §2 gives \(u_n\le1/2\) throughout \([\lambda,\lambda']\) for large \(n\). If \(u_n(\lambda)>0\), divide by \(u_n\) and integrate to get \(u_n(\lambda)\le e^{-c(\lambda'-\lambda)n^{b_0}}\); the zero case is immediate. The truncation is fixed throughout this integration for each \(n\). Finally, by Campbell and the Gaussian displacement tail, the probability of a removed grain hitting \(B_n(0)\) is at most \(C\mathbb E[(n+M)^2{\bf1}_{M>L_n}]\le C e^{-c n^{2\zeta}}\). This removes the truncation and proves the second claim of §1.

## 4. A uniform lattice finite-size bound

Uniformly in \(0<h\le1\), the maximum displacement \(M^{(h)}\) of an interpolated walk has a Gaussian tail \(C_T e^{-c_T u^2}\). In fact each coordinate increment has mean zero and absolute value at most \(h\), so its exponential supermartingale and \(\lfloor2T/h^2\rfloor\) steps give this maximal estimate directly. Interpolation does not increase coordinate suprema. For an arbitrary box \(B_{cR}(y)\), the expected number of grains with \(M^{(h)}> \eta R\) hitting it is then bounded by
\[
  \lambda\,\mathbb E\bigl[h^2\#(h\mathbb Z^2\cap B_{cR+M^{(h)}}(y))
                       {\bf1}_{M^{(h)}>\eta R}\bigr]
       \le C e^{-c'R^2}\quad(R\ge1)
 \tag{3}
\]
at fixed \(\eta,c>0\), with constants uniform in \(h,y\) and bounded intensity.

Let \(p_h(R)=\sup_y\Pr_\lambda(B_R(y)\leftrightarrow\partial B_{2R}(y))\), where the connecting path is in the interpolated occupied set. There are constants \(A,B,c\) independent of \(h\) such that
\[
                   p_h(10R)\le A p_h(R)^2+B e^{-cR^2},\qquad R\ge1.          \tag{4}
\]
To see this, exclude any grain with displacement greater than \(R/4\) hitting \(B_{20R}(y)\), at the cost in (3). On the large crossing choose a continuous path up to its first hit of \(\partial B_{20R}(y)\). It meets the shells at radii \(11R\) and \(19R\). Cover each shell by a constant number of boxes of radius \(R/4\) with centers on the shell. For the chosen box on the first shell, follow the path forward to the second shell; for the chosen box on the second, follow it backward to the first. In each case it reaches the boundary of the radius-\(2R\) box about its chosen center. Hence both centers witness a crossing from radius \(R\) to \(2R\) with the witnessing subpath in that radius-\(2R\) box and \(B_{20R}(y)\). Every contributing grain starts within radius \(3R\) of the corresponding center, by the displacement cutoff, and each subevent can thus be tested using only those source starts and marks of size at most \(R/4\). The two source boxes are disjoint: the centers' distance is at least \(8R\). Their events are independent, each of probability at most \(p_h(R)\). A finite union over center pairs proves (4).

Fix now \(\lambda<\lambda_c\). The Brownian probability of \(B_{1.1R}(0)\leftrightarrow\partial B_{1.9R}(0)\) tends to zero faster than any power: cover the starting box by \(O(R^2)\) unit boxes and apply §3 at distance, say, \(R/2\) from each center. A lattice crossing at any \(y\) gives one from \(B_{R+h}(z)\) to \(\partial B_{2R-h}(z)\) for a nearest lattice site \(z\), with a subpath in \(B_{2R}(z)\) by first-exit trimming. Translation on the lattice reduces to \(z=0\). Exclude grains with displacement greater than \(R/4\) hitting this box at the uniform cost from (3). All contributing grains then start, for example, in \(B_{3R}(0)\). For this *fixed* \(R\), apply the companion's finite start-window coupling in \(B_{4R}(0)\): with probability \(1-o_{h\downarrow0}(1)\) the corresponding Brownian paths have vanishing uniform position error and the same contact graph. In particular any retained lattice path yields a connected chain of Brownian grains having one point inside \(B_{1.1R}(0)\) and another on or beyond \(\partial B_{1.9R}(0)\) for all sufficiently small \(h\). The Brownian chain contains an actual path, so this is a Brownian annular crossing. Here the fixed radial buffers avoid any need for continuity of a cropped crossing event as the traces vary. Thus
\[
 \limsup_{h\downarrow0}p_h(R)
    \le \Pr_\lambda(B_{1.1R}(0)\leftrightarrow\partial B_{1.9R}(0))+C e^{-cR^2}.
 \tag{5}
\]
Choose one large deterministic \(R_0\) and then all sufficiently small \(h\) so that \(p_h(R_0)\le1/(2Ae)\) and \(B e^{-c R_0^2 100^k}\le(4A)^{-1}e^{-2^{k+1}}\) for all \(k\ge0\). By (4) and induction,
\[
                 p_h(10^kR_0)\le (2A)^{-1}e^{-2^k}\qquad(k\ge0).
\]
For \(n\) large choose the last \(k\) with \(2\cdot 10^kR_0\le n\). A path from a unit box to \(\partial B_n\) implies the annular event at that scale. This proves the announced uniform lattice bound, and excludes any unbounded component by a countable cover of the plane by unit boxes. Since this works at every fixed \(\lambda<\lambda_c\), it gives \(\liminf_{h\downarrow0}\lambda_c^{(h)}(T)\ge\lambda_c(T)\). The companion gives the opposite inequality.

**Priority scope.** The Brownian input is untruncated and uses actual zero-radius trace intersections. Results for ball Boolean sharpness, [bounded-diameter arbitrary grains](https://arxiv.org/abs/1607.06211), and [sharpness of marked random connection models under uniform mark-degree conditions](https://arxiv.org/abs/2512.00213) are appropriate antecedents, rather than a proof that these unbounded Brownian trace grains satisfy the needed subcritical condition. [Ráth–Rokob’s walk worms](https://arxiv.org/abs/2107.03259) supply the adjacent finite-walk Poisson framework with different tail questions, not this fixed-duration diffusive threshold comparison.