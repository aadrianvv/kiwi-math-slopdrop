# Exact leading constants for every face count of a block-beta polytope

*Research draft. Independently checked; no external peer review.*

This strengthens the [face-count order result to Besau–Gusakova–Thäle Conjecture 5.2](besau-gusakova-thale-block-beta-all-face-orders-exact-vertices.md) from orders to exact leading constants in the original \(\beta_i\ge0\) range. The order follows from [Pafis, *Random polytopes under wet-part doubling* (1 December 2026), Theorem 1.3](https://arxiv.org/html/2612.01179v1#Thmtheorem1.3) in this log-concave scope. It uses both the local anchored Poisson model there and the [exact facet integral](besau-gusakova-thale-block-beta-facet-exact-constant.md). The latter supplies integrated uniform integrability of the face-star scores, rather than assuming it from local convergence. The two endpoint constants were already obtained in those notes. No variance or negative-beta all-face equivalent is claimed.

Use their notation \(I,J,\ell,\delta,\gamma=1-\delta\), \(A_i,w_i\), and \(\Pi_{z,s_J}\) with deterministic anchor \(o=(r_i=1,y_i=0)_i\). Assume \(d\ge2\) (in dimension one the only count is two). For each \(0\le j\le d-1\), let \(N_j(z,s_J)\) be the number of distinct \(j\)-simplexes incident to \(o\) obtained as follows: attach \(o\) to \(d-1\) Poisson points spanning a hyperplane, require an open halfspace bounded by that plane to be empty of Poisson points, and take each \(j\)-dimensional vertex subset of that simplex containing \(o\). Count each such subset only once, even if it is in several facets. The halfspace is the **outward cap**; its sign convention for a unit normal \(N\) in the normalized coordinates is \(N\cdot(X-o)<0\). Almost surely all such caps have strictly positive axial normal components \(N_i^r\) on \(i\in I\). Indeed the bad-normal witnesses of the vertex paper apply to every potential empty halfspace at the anchor. By their compactness argument, on a realization these components are bounded below over all empty caps by a random positive margin, and therefore all such caps lie in a bounded window. The score is finite almost surely (and measurable through its localized increasing truncations below).

Then
\[
\boxed{\displaystyle
 \mathbb E f_j(P_n)\sim C_j n^\delta(\log n)^{\ell-1},
 \qquad
 C_j=\frac{\prod_{i\in I}A_i}{(j+1)(\ell-1)!}
       \int_{(0,1)^J}\int_0^\infty z^{\gamma-1}\mathbb E N_j(z,s_J)\,dz
                    \prod_{i\in J}s_i^{-\gamma}w_i(s_i)\,ds_J ,
 \quad 0<C_j<\infty .
}\tag{1}
\]
As before, an empty \(J\) means there is no outside integral. The same equivalent holds when the sample number is independent Poisson of mean \(n\).

## 1. Truncated face-stars and their local limits

For a deterministic anchor \(x\) in the body and the \(n-1\) further samples, retain only the facets incident to \(x\) which are good at level \(M>2\), as follows. In the anchor-normalized coordinates use \(z_a=(n-1)\prod_i\Delta_i(x)^{q_i}\), \(s_i=\Delta_i(x)^{q_i}\), \(\Delta_i(x)=1-|x_i|\). Require \(z_a\in[1/M,M]\), \(s_i\in[1/M,1-1/M]\) for \(i\in J\), and \(N_i^r\ge1/M\) for every \(i\in I\), for the unit outward cap normal in these normalized coordinates. The retained face-star contains each \(j\)-face through \(x\) that belongs to at least one such facet; count once. By the deterministic geometric estimate in the vertex paper, all the halfspaces with these normal margins, intersected with normalized supports in this depth range, are inside a fixed bounded window depending only on \(M\) and the parameters. Indeed their leading contributions are at least \(r_i/M-C\sqrt{r_i}-C\), and the other blocks have bounded support. Therefore a facet in this normal range is detected exactly from the window: a \(d\)-tuple including the anchor passes precisely when it spans a hyperplane of such normal and the corresponding open cap contains no point in the window. General position rules out unwanted boundary points. In the limit process use the same test and restrictions on \(z,s_J\); write its score \(N_{j,M}\).

For fixed \(M\), the local window law converges along the independent anchor-depth scalings of the vertex paper. The test on the finite configuration converges almost surely: there are no points on the window boundary, no degenerate \(d\)-tuple containing the anchor, no extra coplanar point, and no tuple normal with \(N_i^r=1/M\). The last assertion follows, for example, by expressing the normal as the normalized cofactor vector of the \(d-1\) differences from \(o\): the stated nontrivial squared coordinate equality is a polynomial zero set in absolutely continuous coordinates. The score is bounded by a fixed polynomial in the window count, whose moments of every fixed order are uniformly bounded on the truncated range since the normalized density is uniformly bounded there and \(z_a\le M\). This gives convergence of the score expectations, not only their laws. With the log-simplex change of variables of the vertex proof, dominated convergence on the truncated depth and \(z_a\) ranges yields exactly (1) with \(N_j\) replaced by \(N_{j,M}\) for the normalized expected retained count. The factor \(1/(j+1)\) counts the \(j+1\) possible anchors of each face; with the anchor-specific truncation this means the retained incidence count divided by \(j+1\).

## 2. Facet-Palm tightness removes all truncations

Under the expected facet incidence measure, regard an outer oriented facet as marked by one of its \(d\) vertices. Its expected total mass is \(d\mathbb E f_{d-1}(P_n)\). We show that its bad-at-\(M\) mass divided by \(n^\delta(\log n)^{\ell-1}\) tends to zero as first \(n\to\infty\) in limsup and then \(M\to\infty\).

In the exact facet integral on the dominant region, keep the \(d\) individual section points as additional integration variables. Write \(t_i=h/v_i,\ b_i=\min(t_i,1)\) for the facet scales, with \(u_i\) its original \(i\)-th axial unit vector. Each facet point \(x_k\) has block coordinates
\[
      x_{ki}=(1-b_i R_{ki})u_i+\sqrt{b_i}\,Y_{ki},
\]
where \((R_{ki},Y_{ki})_i\) are the bounded normalized section coordinates of the facet paper. Its domination proof still applies to these marked variables: solve the section for any fixed leading axial coordinate (whose coefficient is one), use the fixed bounded boxes, bounded beta densities and bounded simplex volume, and then the original product Laplace majorant. The normalized measure outside the dominant region already tends to zero without any mark restriction.

After the log-simplex substitution of that proof, in each leading block \(b_i=t_i\to0\) almost everywhere. For the anchor \(x=x_1\) we have exactly
\[
 \frac{\Delta_i(x)}{b_i}
   =\frac{2R_{1i}-b_iR_{1i}^{\,2}-|Y_{1i}|^2}{1+|x_i|}
   \longrightarrow R_{1i}-|Y_{1i}|^2/2>0 \qquad (i\in I),
\]
where strict positivity holds off the limiting block boundary, which is null in the section chart. For each \(i\in J\), the limit \(t_i\) is finite positive, and the original block of the anchor converges to a point with \(0<|x_i|<1\) almost everywhere. In the chart its axial and tangent coordinates are free nonleading coordinates, so the sphere boundary and origin exceptions are null. In particular these \(\Delta_i(x)/b_i\) tend to finite positive values too. If \(z_f=n\prod_i b_i^{q_i}\) is the facet paper's radial Laplace variable, then \(z_a=((n-1)/n) z_f\prod_i(\Delta_i(x)/b_i)^{q_i}\). It has a limit in \((0,\infty)\) almost everywhere, and all nonleading anchor \(s_i\) have limits in \((0,1)\).

It remains to transfer the orientation. Let \(u_i'=x_i/|x_i|\) be the anchor axis. Before unit normalization the outward cap normal in anchor coordinates has axial component \(v_i\Delta_i(x)(u_i\cdot u_i')\) and tangent component \(-v_i\sqrt{\Delta_i(x)}\,P_{(u_i')^\perp}u_i\). Divide by the common \(h\) before normalizing. On a leading block the axial component then tends to \(R_{1i}-|Y_{1i}|^2/2>0\), because \(v_i/h=1/t_i\) and \(u_i\cdot u_i'\to1\). Its tangent norm after division by \(h\) is bounded, using \(|P_{(u_i')^\perp}u_i|=\sqrt{b_i}|Y_{1i}|/|x_i|\). All nonleading components divided by \(h\) are bounded since their \(t_i\) have positive limits. Thus after normalizing to length one the leading axial components have strictly positive liminf almost everywhere.

On this marked limiting domain, every anchor's mark is therefore strictly inside the good conditions for all sufficiently large \(M\), possibly depending on the configuration. The same integrable majorant as in the exact facet proof applies with the bad indicator inserted; on fixed \(M\) use limsup of the indicator and then let \(M\to\infty\). Dominated convergence proves the asserted vanishing bad incidence mass. This is the step that rules out rare anchors with many incident faces escaping a bounded-window calculation.

Finally any \(j\)-face through an anchor omitted by the truncation belongs to some bad facet through that anchor. Each such facet contributes at most \(\binom{d-1}{j}\) anchored \(j\)-faces. The normalized expectation difference between the full and retained incidence counts thus tends to zero in the same two-stage limit. In the Poisson formula \(N_{j,M}\uparrow N_j\): the truncation tests relaxation of the true cap conditions, and every valid facet of its finite star meets them at large \(M\). Monotone convergence now yields (1); finiteness follows also from expected facet domination and positivity from the vertex-and-face companion's equation (2). For Poissonization use the polynomial deterministic face bound and count concentration as before.
