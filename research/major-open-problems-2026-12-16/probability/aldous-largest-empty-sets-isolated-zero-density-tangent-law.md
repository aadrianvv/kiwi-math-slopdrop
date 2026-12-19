# Largest empty sets at isolated zero-density wells: tangent limits and the large-hole shape

Aldous's [H5 (axis-parallel boxes)](https://www.stat.berkeley.edu/~aldous/Book2/book.pdf#page=166), [H9 (nonuniform Euclidean coverage)](https://www.stat.berkeley.edu/~aldous/Book2/book.pdf#page=170) and [H15.1 (all convex holes)](https://www.stat.berkeley.edu/~aldous/Book2/book.pdf#page=175) motivate different scan families. Here is a joint law in the separate regime of power-law **zeros**, possibly on the boundary. The positive-minimum Gumbel results do not give this scale. [Hüsler (1988)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/maximal-nonuniform-spacings-and-the-coverage-problem/749BD136C92061B5F5F5B90DBCEEF624) treats the one-dimensional zero-density spacing problem. [Hall (1985)](https://doi.org/10.1214/aop/1176992920) and especially [Hüsler–Glauser (1988)](https://doi.org/10.1111/j.1365-2818.1988.tb04686.x) give coverage criteria; the latter's published summary explicitly includes a unique interior zero and the criterion that complete multiple coverage tends to one. The new conclusions here are the joint critical-window law, multiple boundary or interior wells, unrestricted convex shapes, and the sharp limit-law logarithmic tail and shape. This is a companion, not another solution of the original uniform H15.1 (see [Peres–Yang, Theorem 1.3](https://arxiv.org/html/2610.09790v2#Thmtheorem1.3)).

## 1. Statement

Let \(D\subset\mathbb R^d\), \(d\ge2\), be a full-dimensional compact convex polytope. Let \(f\) be a continuous probability density on \(D\), positive except at a nonempty finite set \(Z=\{p_1,\ldots,p_J\}\). Write \(C_j\) for the closed tangent cone translated to apex \(0\) at \(p_j\). Suppose, for some \(\beta_j>0\), that
\[
 t^{-\beta_j}f(p_j+t z)\longrightarrow F_j(z)\quad(t\downarrow0)
\]
locally uniformly on \(C_j\), where \(F_j\) is continuous and strictly positive off \(0\) in \(C_j\), homogeneous of degree \(\beta_j\). For any fixed bounded window, the points \(p_j+tz\) in this display lie in \(D\) for all sufficiently small \(t\), by the inactive facet inequalities. Put
\[
 \beta=\max_j\beta_j,\qquad J_*=\{j:\beta_j=\beta\},\qquad \rho_n=n^{-1/(d+\beta)}.
\]

Fix any integer \(\ell\ge1\); \(\ell=1\) means empty. We scan (i) axis-parallel boxes, (ii) Euclidean balls contained in the domain, (iii) all compact convex bodies contained in it, or (iv) Euclidean balls with center in the domain, allowed to extend outside. The effective region \(K\) of an object is the body itself in (i)–(iii), and \(B(c,r)\cap D\) in (iv), using closed balls. Admissibility is that the interior of the effective region contain fewer than \(\ell\) sample points. Its score \(s\) is its full volume, namely \(|K|\) in (i)–(iii) and \(\kappa_d r^d\) in (iv), where \(\kappa_d\) is unit-ball volume. Case (iv) is the \(\ell\)-fold covering radius to the \(d\)th power times \(\kappa_d\); sample points are away from the boundary of the domain almost surely. When the finite sample has size below \(\ell\), cap the radius at \(\operatorname{diam}D\); this affects only a vanishing event for Poisson samples and no large fixed-count sample.

Let \(V_{n,\mathcal F,\ell}\) be the largest score in the indicated family, either for \(n\) independent samples of density \(f\) or for a Poisson sample of intensity \(n f\). Independently for \(j\in J_*\), let \(\mathcal P_j\) be the Poisson process on \(C_j\) with intensity \(F_j(z)\,dz\), and define \(V_{\mathcal F,\ell}^*\) as the maximum of the same scores over these cones with their respective configurations. Then
\[
 \big(\rho_n^{-d}V_{n,\mathcal F,\ell}\big)_{\mathcal F,\ell}
 \ \longrightarrow\ 
 \big(V_{\mathcal F,\ell}^*\big)_{\mathcal F,\ell}
 \qquad\text{in total variation}
 \tag{1}
\]
jointly for the four families and any finite list of \(\ell\)'s. The limit coordinates are strictly positive, finite, attained, and nonconstant, and every positive mixed moment converges.

For each family define the deterministic constant
\[
 I_{\mathcal F}=\min_{j\in J_*}\ \min_{\substack{\text{object of }\mathcal F\text{ in }C_j\\ s=1}}\int_K F_j(z)\,dz.
 \tag{2}
\]
These minima exist and are strictly positive. For every fixed \(\ell\),
\[
 \lim_{v\to\infty}v^{-(1+\beta/d)}
       \log\mathbb P(V_{\mathcal F,\ell}^*>v)=-I_{\mathcal F}.
 \tag{3}
\]
Given this exceedance, every admissible object of score at least \(v\), translated into its own cone coordinates and divided by \(v^{1/d}\), lies near the set of minimizing unit-score objects from (2) with probability tending to one. In fact the conditional failure probability decays exponentially in \(v^{1+\beta/d}\) for each fixed neighborhood. Shapes are compared in the Hausdorff metric for (i)–(iii), and by \((c,r)\) in (iv), retaining the discrete cone label.

## 2. A single detector for all aspect ratios and all four scans

The local assumption on the compact unit spheres of \(C_j\) and positivity off \(Z\) imply
\[
 f(z)\ge c\,\operatorname{dist}(z,Z)^\beta\quad(z\in D).
 \tag{4}
\]
Indeed near \(p_j\) first use degree \(\beta_j\le\beta\) and distances at most \(1\), and use a positive compact minimum away from the wells. Consequently in the dilated domain \(D_n=\rho_n^{-1}D\), the Poisson intensity, or \(n\) times the one-point density, is at least \(c\,\operatorname{dist}(y,Z_n)^\beta\), \(Z_n=\rho_n^{-1}Z\), because \(n\rho_n^{d+\beta}=1\).

We record a deterministic detection bound for any convex effective region \(K\) of volume at least \(\varepsilon>0\). Put \(m(K)=\max\{\operatorname{diam}K,\operatorname{dist}(K,Z_n)\}\). In the shell \(M\le m(K)<2M\), the region lies in \(B(z,4M)\) for some \(z\in Z_n\). Its John ellipsoid \(E=c_0+A B(0,1)\) has \(A\) symmetric positive definite, volume \(\ge c_d\varepsilon\), diameter \(\ge \operatorname{diam}K/d\), and smallest semiaxis \(\ge c_d'\varepsilon M^{1-d}\), by the product of semiaxes. Round \(c_0\) relative to \(z\), and the independent entries of \(A\), to a mesh of sufficiently small constant times \(\varepsilon M^{1-d}\). The rounded outputs \(c',A'\) produce the detector \(E'=c'+\tfrac12 A'B(0,1)\). It lies strictly inside \(E\): the support-function error from both roundings is at most one quarter of the smallest semiaxis, while shrinking removes at least one half of that semiaxis in every direction. Weyl's eigenvalue bound gives \(|E'|\ge c_d''\varepsilon\), \(\operatorname{diam}E'\ge c_d''\operatorname{diam}K\). For fixed \(\varepsilon\) there are at most \(C_\varepsilon(1+M)^b\) possibilities, independent of \(n\), since the entries being rounded vary in intervals of length \(O(M)\) and there are only \(J\) well centers.

If \(m(K)\) is witnessed by distance (\(\operatorname{dist}(K,Z_n)\ge M\)), the entire detector has distance at least \(M\) from \(Z_n\). Otherwise its largest semiaxis is at least \(c_d M\). In the direction of this semiaxis its normalized volume projects with density at most \(C_d/M\), by the ellipsoid slice formula. Remove the slabs of projection width \(2aM\) centered at the projections of the \(J\) wells. For a fixed small \(a>0\), these remove at most half the volume, leaving distance at least \(aM\) from every well. Thus in either case the detector intensity mass is at least
\[
 c_\varepsilon M^\beta,\qquad c_\varepsilon=c'\varepsilon>0.
 \tag{5}
\]
For a Poisson or binomial count of mean \(\mu\), the probability of fewer than \(\ell\) points is at most \(C_\ell(1+\mu^{\ell-1})e^{-\mu}\); for the binomial use \({n\choose i}p^i\le(np)^i/i!\) and \((1-p)^{n-i}\le e^{-np+i}\). It is therefore at most \(C_\ell'e^{-\mu/2}\). On keeping only detectors in the domain satisfying (5), a union over dyadic shells \(M=L,2L,4L,\ldots\) proves
\[
 \sup_n\mathbb P\big(\exists K\text{ admissible}: |K|\ge\varepsilon,\ m(K)\ge L\big)
 \ \le\ \sum_{M=L,2L,\ldots} C_{\varepsilon,\ell}(1+M)^b e^{-c_\varepsilon M^\beta/2}
 \ \xrightarrow[L\to\infty]{}\ 0.
 \tag{6}
\]
The same argument applies to a limiting cone, with its single well at the origin.

For the centered-ball scan (iv), \(|B(c,r)\cap D_n|\ge c_D r^d\) for \(r\le\operatorname{diam}D_n\): take the image of an inball of \(D_n\) under the homothety of ratio \(r/\operatorname{diam}D_n\) about \(c\). On a cone, use any fixed smaller ball inside \(C_j\cap B(0,1)\), dilated by \(r\) and then translated by \(c\in C_j\). These same inballs give \(\operatorname{diam}K\ge c_D r\) (using a uniform constant for finitely many cones). Thus (6) controls positive-score objects in (iv) and bounds their radii as well as their effective regions. In all four families the score is comparable to effective volume with fixed constants. On further dilation by \(v^{-1/d}\), the intensity lower bound in (4) gains the factor \(v^{1+\beta/d}\); for an object of score at least \(v\) the new effective volume is bounded below by a fixed constant. Its diameter is therefore bounded below by another fixed positive constant. The same dyadic summation, starting from that constant, gives a uniform tail \(C_\ell e^{-c v^{1+\beta/d}}\), \(v\ge1\), for the normalized finite maxima and the limit maxima. In particular every positive mixed moment is uniformly integrable.

## 3. Localization and exact coupling

By (6), up to a probability tending to zero as \(L\to\infty\), every admissible object of score at least \(\varepsilon\) lies within a fixed \(O(L)\) window of some well in scaled coordinates. In (iv), its center lies in that window and its radius is \(O(L)\), so a fixed enlarged window contains the entire ball. For a shallower well, the scaled intensity on its fixed window is bounded below by \(c\,n\rho_n^{d+\beta_j}|z|^{\beta_j}\) in its own coordinates. Here \(n\rho_n^{d+\beta_j}\to\infty\). Use the same inner ellipsoid net on this bounded window for effective volume at least \(c\varepsilon\): it is now finite, and every retained ellipsoid of positive volume has strictly positive \(\int |z|^{\beta_j}\,dz\). Thus with probability tending to one such a window contains no admissible object of score at least \(\varepsilon\).

For deepest wells the (translated, rescaled) intensity converges uniformly on each fixed enlarged window to \(F_j\), and the truncated domains are **exactly** the same cone windows once \(n\) is large. For the Poisson sample, restrictions to these finitely many disjoint windows are independent and can be coupled to \(\mathcal P_j\) to agree exactly, with failure probability at most the sum of the \(L^1\) differences of intensity densities. Indeed retain a common Poisson process of intensity their pointwise minimum. For the fixed-count sample, the probability \(p_n\) to lie in the union of the original-scale deepest windows is \(O(1/n)\). Its point process on that union differs in total variation by at most \(np_n^2\) from the Poisson sample there: couple the binomial and Poisson totals by the Bernoulli–Poisson bound, then use the identical conditional iid locations given the total. These window couplings may be extended to full configurations by conditional sampling.

Almost surely every cone maximum is positive (local finiteness leaves a small open box in a fixed bounded subset of the cone interior); the common detector shows finiteness. To see attainment and measurability, truncate locations and parameters to deterministic bounded windows first. Compactness of convex bodies in the Hausdorff metric and continuity of their volume apply to any maximizing sequence with scores bounded below; box and contained-ball classes are closed there. Every compact subset of the interior of a full-dimensional Hausdorff limit belongs to the interiors of the approximants eventually, by their uniform support-function convergence. Thus fewer than \(\ell\) interior sample points is a closed constraint. The centered-ball scan has bounded center and radius and the same closed constraint, since the sample points do not lie on cone faces. These compact parameter spaces make the restricted suprema measurable, for instance by closed projection for a fixed number of sample points. The detector confines all sufficiently high candidates to a random bounded window almost surely, by the summable shells. Hence the cone maxima are attained. The same compactness gives attainment in \(D\). Nonconstancy follows from the uniform upper tail and from the strictly positive probability of an arbitrarily large fixed hole in a cone.

Choose \(\varepsilon\) small so all limit coordinates exceed \(\varepsilon\) with probability close to one, and then take \(L\) large so (6) holds with high probability simultaneously for the finite-sample and cone maxima. For all indicated families use the candidates contained in the corresponding fixed well windows; in (iv) restrict both centers and radii to the stated fixed bounds and use the enlarged configuration windows. On the good event the truncated candidate collections are exactly the same in cone versus finite problem, with exactly the same configurations, after excluding the negligible shallower wells. Hence the entire normalized maximum vector agrees, not just approximately. Let \(n\to\infty\), then make the probability losses arbitrarily small. This proves (1); the uniform tail proves the mixed moments.

## 4. Logarithmic tail and conditional shape

For the limit law, scale all cones by \(v^{-1/d}\). Their processes on the same cones now have intensities \(T F_j\), \(T=v^{1+\beta/d}\); the threshold score is \(1\). On score-one objects the deterministic mass \(\int_K F_j\) tends to infinity as diameter or distance from \(0\) tends to infinity: use (5) with \(F_j\ge c|z|^\beta\) and effective volume bounded below. For (iv) apply the clipping comparison from §2. Compactness in a fixed window and continuity of the integral follow from Hausdorff convergence of convex bodies or directly for convergent \((c,r)\), since boundaries have Lebesgue measure zero. Existence and positivity in (2) follow. Dilation about \(0\) shows that the mass at score \(u\ge1\) is at least \(u^{1+\beta/d}I_{\mathcal F}\), so all minimizers over scores \(\ge1\) have score exactly one.

For the lower bound on (3), take a minimizing object dilated to score \(1+\delta\). Its emptiness probability under the new intensity is exactly \(\exp[-T I_{\mathcal F}(1+\delta)^{1+\beta/d}]\). For the upper bound, the detectors outside a sufficiently large *fixed* window have exponent \(>I_{\mathcal F}+1\), by (5) and the dyadic sum with factor \(T\). Inside the fixed window there is, for each fixed \(\delta>0\), a finite list of inner objects with score at least \(1-\delta\), one contained in the effective region of every candidate of score \(\ge1\). For boxes round each endpoint inwards on a fine mesh. For contained balls approximate the center and round the radius down, ensuring containment; for the centered-ball scan select a finite center net in the cone and do the same, then clip. For arbitrary convex bodies the volume lower bound and fixed window imply a uniform positive inradius by John. Shrink toward the center of an inball by a fixed small ratio, so that every mesh cell meeting the shrunken body has all vertices in the original body. The convex hull of all grid points in the body is an inner object containing the shrunken one. These constructions can also make the lost effective volume uniformly small, by a further mesh refinement. There are finitely many lists because all inner shapes use only bounded mesh coordinates.

The retained sample constraint passes to these inner objects, and each has mass at least \(I_{\mathcal F}(1-\delta)^{1+\beta/d}\) by homogeneity. Their Poisson count tails have that exponent with only a polynomial factor in \(T\) on the fixed window. Take the upper and lower bounds then let \(\delta\downarrow0\) to get (3). For any fixed neighborhood of the minimizing set, the mass on its complement with score \(\ge1\) has a positive gap above \(I_{\mathcal F}\), by the same coercivity and compactness. Refine the inner lists so their uniform loss of mass is less than half that gap (the densities are bounded on the fixed window), and increase the shell cutoff if needed. The probability of any outside-neighborhood object then has a strictly larger rate, proving the conditional statement.

## 5. Explicit radial examples on the cube, including corners

Suppose \(D=[0,1]^d\), and at a deepest well \(F(z)=A|z|^\beta\), with cone \(C=\mathbb R_+^k\times\mathbb R^{d-k}\) after coordinate reflections. Write \(r=\kappa_d^{-1/d}\), \(U\) uniform on \([0,1]^d\), and \(U_B\) uniform on \(B(0,1)\). The four local constants in (2) and the unique optimal unit-score shapes are:

| Scan | Local constant | Unit-score minimizer |
|---|---|---|
| Axis-parallel boxes | \(A\,2^{-\beta(d-k)/d}\mathbb E|U|^\beta\) | Intervals rooted at \(0\) in constrained coordinates and centered at \(0\) in free coordinates, with all effective half-widths equal (full widths on constrained axes). |
| Contained balls | \(A r^\beta\mathbb E|U_B+e_1+\cdots+e_k|^\beta\) | \(B(r(e_1+\cdots+e_k),r)\). |
| All convex bodies | \(A\,\dfrac{d}{d+\beta}(2^k/\kappa_d)^{\beta/d}\) | \(C\cap B(0,2^{k/d}r)\). |
| Centered balls, clipped | \(A\,\dfrac{d}{d+\beta}\,2^{-k}\kappa_d^{-\beta/d}\) | Center \(0\), radius \(r\). |

For boxes, at fixed side lengths each free interval is optimally centered and each constrained interval optimally starts at zero: integrate the strictly increasing radial weight in one coordinate at a time. Calling \(a_i\) the full or half widths as in the table gives \(\prod a_i=2^{-(d-k)}\) and mass \(A\,\mathbb E(\sum_i a_i^2 U_i^2)^{\beta/2}\). In the logarithms of \(a_i\) the objective is symmetric and strictly convex on their fixed-sum plane: log-sum-exp is strictly convex modulo constant shifts for \(U_i>0\), and the exponential with slope \(\beta/2>0\) preserves the inequality. This gives equal \(a_i\). For contained balls, coordinate slicing into symmetric intervals gives the smallest possible absolute center in each coordinate, namely \(r\) in constrained directions, zero otherwise. For centered clipped balls the same argument applies in free coordinates; in a constrained coordinate the sliced interval has endpoints \(\max(0,c_i-a),c_i+a\), so its radial mass strictly increases when \(c_i\) is moved away from zero, at every nontrivial slice. Both ball shapes are therefore unique. For all convex bodies the least-mass subset of volume one is the radial sublevel set inside \(C\), which is convex; strict radial increase and the null boundary sphere give uniqueness. Direct radial integration gives the displayed last two constants. With several wells use the smallest applicable constant, retaining all minimizing cone labels when tied.