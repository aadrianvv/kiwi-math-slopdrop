# Quenched convex-subpolytope census and shape in every fixed dimension

**Research draft, 19 December 2026.** The expected census in [Bárány (1999), Theorems 3–4](https://doi.org/10.1214/aop/1022874826) is planar and annealed. The [campaign's higher-dimensional convex-position proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/barany-convex-position/PROOF.md) gives the corresponding annealed expectation in all dimensions, using quadratic graph patches. The [separate triangular argument in the planar quenched companion](./barany-convex-subpolygons-quenched-census-and-shape.md) counts the polygons in one random sample. Here a Poisson replication pressure and log-count concentration give the quenched theorem in **all fixed dimensions**, including arbitrary convex bodies and continuous positive nonuniform sampling densities. Neither the fixed-size convex-position probability nor the annealed exponent is being claimed anew; the local pressure constant below is not asserted to equal the annealed one.

## 1. Statement

Let \(K\subset\mathbb R^d\), \(d\ge2\), be compact convex with interior. Let \(\rho:K\to(0,\infty)\) be continuous, normalized by \(\int_K\rho=1\). Put \(m=d-1,\ p=m/(m+2)\). For \(L\subset K\) compact convex define
\[
  \Omega_\rho(L)=\int_{\partial L}\rho(x)^p\kappa_L(x)^{1/(d+1)}\,d\mathcal H^{d-1}(x),
  \qquad A_\rho(K)=\sup_{L\subset K}\Omega_\rho(L).
\]
Here \(\kappa_L\) is generalized Gauss curvature and \(\Omega_\rho=0\) for lower-dimensional \(L\). The supremum is positive and attained. Let \(Q_n(D)\) count the convex-position subsets of size at least \(d+1\) in the first \(n\) iid points of density \(\rho\) whose hull is in \(D\subset \mathcal K(K)\), the space of nonempty compact convex subsets in the Hausdorff metric. There is a universal \(b_d\in(0,\infty)\) such that, almost surely and simultaneously for every closed \(F\) and open \(G\),
\[
\begin{split}
 \limsup_n n^{-p}\log Q_n(F)&\le b_d\sup_{L\in F}\Omega_\rho(L),\\
 \liminf_n n^{-p}\log Q_n(G)&\ge b_d\sup_{L\in G}\Omega_\rho(L).
\end{split}\tag{1}
\]
We use \(\log0=-\infty\), \(\sup\varnothing=-\infty\). Consequently the total log count divided by \(n^p\) converges to \(b_d A_\rho(K)\), and a uniformly chosen subpolytope **conditional on the sample** satisfies the Hausdorff LDP with that speed and rate \(b_d[A_\rho(K)-\Omega_\rho(L)]\). The corresponding Poisson theorem uses intensity \(\lambda\rho(x)\,dx\) and speed \(\lambda^p\). In the uniform case \(\Omega_\rho=|K|^{-p}\Omega\). For \(d=2\), \(b_2\) must equal the constant defined by the exact triangular superadditivity in the [planar companion](./barany-convex-subpolygons-quenched-census-and-shape.md), by applying both formulas to any given uniform body with \(A_\rho(K)>0\).

## 2. A hereditary count lemma

Use full-dimensional Lebesgue measure for ordered tuples. Suppose a bounded-domain hereditary class \(\mathscr C\) of finite subsets, including empty, has \(k\)-point ordered volume \(v_k\le D^k k^{-2k/m}\) for \(k\ge1\). Let \(Z_\lambda\) count its subsets from a homogeneous Poisson process of intensity \(\lambda\) in that domain. Mecke and \(k!\le k^k\) give
\[
 \mathbb E Z_\lambda\le \sum_{k\ge0}
       \Big(\frac{(\lambda D)^{pk}}{k!}\Big)^{1/p}
 \le \exp\bigl(p^{-1}(\lambda D)^p\bigr).
 \tag{2}
\]
Choosing \(R=\lceil C(\lambda+1)^p\rceil\) with sufficiently large fixed \(C\), the probability any admissible subset has size at least \(R\) is at most \(\lambda^Rv_R/R!\le e^{-cR}\). Heredity permits looking only at size \(R\). Truncate the count to size at most \(R\). For its log normalized by \(\log2\), each deletion difference is \(d_i=-\log(1-P_i)/\log2\), where \(P_i\) is the proportion of truncated subsets that contain \(i\). Deletion injects these into the others, so \(d_i\le1\) and \(\sum_i d_i^2\le2R\), since \(\sum_iP_i\le R\). For independent slots, entropy tensorization with deletion comparisons gives
\[
 \operatorname{Ent}(e^{\theta V})\le
 \mathbb E\big[e^{\theta V}\sum_i(e^{-\theta d_i}+\theta d_i-1)\big]
 \le eR\theta^2\mathbb E e^{\theta V},\qquad |\theta|\le1.
\]
Integrating the logarithmic-moment differential inequality gives two-sided tails \(2\exp[-c\min(u^2/R,u)]\) around \(\mathbb EV\). Use independent slots of rare occupation and then the Poisson limit: the count of occupied slots has uniformly bounded fixed exponential moments and dominates \(V\). Removing truncation costs \(e^{-cR}\) in probability and \(O((1+\lambda)e^{-cR/2})\) in log mean, by \(Z_\lambda\le2^N\) and Cauchy–Schwarz. Thus for every \(\eta>0\),
\[
 \Pr\bigl(\bigl|\log Z_\lambda-\mathbb E\log Z_\lambda\bigr|>
                                        \eta\lambda^p\bigr)\le C_\eta e^{-c_\eta\lambda^p}.
 \tag{3}
\]
For a fixed deterministic restriction one may use intensity domination by a full reference model, even if the physical Poisson sample is inhomogeneous. Bounds with (3) remain summable over integer \(\lambda\).

Two geometric hereditary classes needed below satisfy the volume hypothesis. First, in bounded coordinates \((x,z)\) let each point have a lower supporting plane of slope bounded by \(M\), and restrict \(x\) to \(E\). All points lie on the graph of the bounded, uniformly Lipschitz convex function given by the max of the selected planes. In a fixed base box these functions admit a sup-norm \(\delta\)-net of size \(\exp(C\delta^{-m/2})\), by [Bronshtein's Hausdorff entropy bound](https://doi.org/10.1007/BF00967858) applied to their epigraphs truncated at a fixed top height: comparing the two bottom graphs through nearby epigraph points converts Hausdorff to sup distance using the Lipschitz constant. A graph tube over \(E\) has volume at most \(C\delta|E|_m\). Set \(\delta=k^{-2/m}\). This gives \(D=C|E|_m\), including arbitrary Borel \(E\). Second, for convex position in a bounded cube, assign each point one strictly exposing normal and classify by its largest coordinate in absolute value and its sign. The resulting at most \(2d\) inherited lower-support classes have slopes bounded by \(\sqrt m\) after rotating coordinates. For any assignment with sizes \(k_i\), Jensen gives \(\sum k_i\log k_i\ge k\log(k/(2d))\), and there are at most \((2d)^k\) assignments. Applying the first bound to each subtuple gives \(D=C_d\) in a unit cube and \(D=C_d|B|\) in any affine box \(B\) by scaling. These are the small-projection and box bounds of the annealed proof, here used to control random log counts via (2)–(3).

## 3. The local pressure

Put \(Q=(-1/2,1/2)^m\), \(q(x)=|x|^2/2\). The class of tolerance \(t\) consists of all finite configurations with \(x_i\in Q,\ |z_i-q(x_i)|<t\), and at each point a strictly lower supporting plane with slope \(s_i\) satisfying \(|s_i-x_i|<t\). Count these subsets in a homogeneous rate-\(\lambda\) Poisson process in the stated slab; let \(g_t(\lambda)\) be the expectation of the log count. It is finite and for every fixed \(t\) is continuous in \(\lambda\): additional points increase the log by at most \(\log2\) each. The bounds above apply with uniformly bounded slopes at \(t\le1\). Define the exact coefficient
\[
    b_d=\inf_{t>0}\ \overline b(t),\qquad
    \overline b(t)=\limsup_{\lambda\to\infty}\lambda^{-p}g_t(\lambda).
 \tag{4}
\]
The infimum is the limit as \(t\downarrow0\) by monotonicity.

For any target tolerance \(T>0\) and any \(0<t<1/64,\ r>0\), split \(Q\) into \(M^m\) congruent cubes and shrink each about its center to side \(\ell=(1-4\sqrt t)/M\). Map an independent smaller-scale configuration at each center \(y\) by
\[
      (x,z)\mapsto (y+\ell x,\ q(y)+\ell y\cdot x+\ell^2z).
\]
Its Jacobian is \(\ell^{m+2}\); height and slope tolerances become \(t\ell^2,t\ell\). For images in distinct cubes the horizontal distance \(D\ge4\sqrt t/M\ge4\sqrt t\,\ell\) and the height above the other point's plane is at least \(D^2/2-2t\ell^2-t\ell D>0\). Hence arbitrary such selections concatenate, with each point remaining strictly exposed; for sufficiently large \(M\) they belong to the target tolerance. The map on choices is injective by disjoint horizontal domains. Choose \(M=\lceil(1-4\sqrt t)(\lambda/r)^{1/(m+2)}\rceil\). The internal intensity tends to \(r\); the number of copies divided by \(\lambda^p\) tends to \((1-4\sqrt t)^m r^{-p}\). By adding their log counts and continuity of \(g_t\),
\[
 \liminf_{\lambda\to\infty}\lambda^{-p}g_T(\lambda)
       \ge (1-4\sqrt t)^m r^{-p}g_t(r).
 \tag{5}
\]
With any one fixed \(t,r>0\) in this range the right side is strictly positive (a singleton may be included), uniformly in \(T\). Sending \(r\to\infty\) along a limsup sequence for each \(t\), then \(t\downarrow0\), proves that the liminf for every \(T>0\) is at least \(b_d\). Thus \(0<b_d<\infty\). We do **not** assume the existence of the individual fixed-tolerance limit. All upper and lower inequalities for these means pass almost surely to the logs by (3). At a transformed fixed intensity \(a\lambda\) for \(a>0\), the constants are multiplied by \(a^p\).

## 4. Upper patch comparison, including the singular and residual pieces

We give details of the geometric transfer, following the affine patches in §§2–3 of the cited annealed proof. Fix \(L\subset K\) full dimensional. Cover its boundary by finitely many relatively compact lower graphs of convex Lipschitz functions \(z=f(x)\), with base in the interior of the projection of \(L\) in that chart. At base points of Alexandrov twice differentiability let \(H=D^2 f(x_0)\), \(b=\nabla f(x_0)\). For a positive definite \(B\) use the transformation
\[
 x=x_0+r B^{-1/2}u,\qquad z=f(x_0)+b\cdot(x-x_0)+r^2v .
\]
The base is \(E=x_0+rB^{-1/2}Q\); the Jacobian \(J=r^{m+2}(\det B)^{-1/2}\) satisfies \(J^p=|E|_m(\det B)^{1/(m+2)}\). The affine surface element in this chart is \((\det H)^{1/(m+2)}dx\): the graph-area factor cancels the density from generalized Gaussian curvature. This density is integrable (for example it is bounded by \((\operatorname{tr}H/m)^p\), and the absolutely continuous Hessian trace of a locally bounded convex function is locally integrable). For \(H>0\), take \(B=H\). The transformed graph \(F\) approaches \(q\) uniformly on \(2\bar Q\), and **all** subgradients at \(u\in\bar Q\) approach \(u\) uniformly by the two-sided difference-quotient bounds. For \(H\) singular take \(B=H+\tau I\), \(\tau>0\); now the limit quadratic has matrix between \(0\) and \(I\) and the transformed graph remains in a fixed bounded box.

Given small tolerances, choose finitely many such patches with disjoint open graph pieces, projected bases disjoint within each chart group, and different chart groups in disjoint ambient neighborhoods. They leave boundary area at most \(\varepsilon\), satisfy
\[
 \sum_{\mathrm{positive}}\rho(x_0,f(x_0))^p J^p
                      =\Omega_\rho(L)+O(\varepsilon),\qquad
 \sum_{\mathrm{singular}}J^p=O(\varepsilon),
 \tag{6}
\]
and can have arbitrarily small diameters and arbitrarily accurate paraboloid/slope errors in the positive patches. Indeed partition measurably among the finitely many charts and retain compact cores separated in space with arbitrarily small discarded area and affine measure. Discard non-Lebesgue and non-Alexandrov points, restrict \(\|H\|\) above and the smallest eigenvalue of positive \(H\) below by large/small finite thresholds, with vanishing losses. Choose \(\tau\) small so that the singular determinants are uniformly small on these cores. For each chart the permitted base boxes then form a fine bounded-eccentricity Vitali family, and differentiation makes both weighted and unweighted density averages compare to their values at \(x_0\). A finite disjoint subfamily up to small loss gives (6), since the total base volumes are bounded per chart. Shrinking the ambient tubes also makes the density supremum over each tube intersected with \(K\) as close to its center value as desired, by uniform continuity.

Each vertex of a sufficiently Hausdorff-close hull \(P\) lying in a positive patch tube over its selected base belongs, after transformation, to the tolerance-\(t\) class for any previously fixed \(t\) exceeding the patch errors. This statement concerns supports inherited from \(P\). To check the uniform transfer, a sequence of hulls tending to \(L\), vertices tending to a point on the fixed compact graph piece and outward unit normals tending to a normal there must satisfy the limiting support inequality on \(L\). On this graph all outward normals have strictly negative vertical coordinate: the vertical fiber enters the interior above and the base is inside the projection. Thus the limits of lower support slopes after the fixed affine transformation are subgradients of the approximating quadratic graph, with the strict \(t\)-margin above. A sufficiently narrow fixed tube around the graph over the chosen base, a small enough Hausdorff neighborhood, and compactness give the required uniform height and slope bounds for all such vertices. In singular tubes the points lie in a bounded normalized box; all inherited subtuples are in convex position, so (2) applies with its dimensional box coefficient. The uncovered compact residual boundary portion has area at most \(\varepsilon\). Its orthogonal projections on each coordinate hyperplane have measure at most \(\varepsilon\), so it has a fixed open neighborhood whose projections have measure at most \(2\varepsilon\). The tubes and this residual neighborhood cover all vertices of sufficiently close hulls. Split the residual vertices into \(2d\) lower-support classes by normal coordinate and sign, retaining the inherited supporting planes.

Once this finite geometry is fixed, the number of all subsets of the Poisson sample whose hull is in its sufficiently small neighborhood \(U(L)\) is bounded by the product of those deterministic class counts: assign vertices to covering classes, then each original subset occurs among the possible unions. No independence is needed for this upper bound. In the normalized positive boxes we can dominate by the full rate \(\lambda J\rho_{\max}\) reference, and use (3)–(4) for its pressure. In singular boxes (2) bounds the pressure by \(O(J^p)\) using \(\sup_K\rho\); in each residual class it is \(O(\varepsilon^p)\) by the small-projection bound. All this holds almost surely along integer \(\lambda\), since the family is finite and the deviations are summable. We obtain, after taking densities sufficiently close to their center values,
\[
 \limsup_{\lambda\to\infty}\lambda^{-p}\log Q_\lambda(U(L))
 \le \overline b(t)\,[\Omega_\rho(L)+O(\varepsilon)]
                            +O(\varepsilon+\varepsilon^p).
 \tag{7}
\]
For lower-dimensional \(L\), every nearby hull lies in a fixed bounding box with at least one width \(O(d_H(P,L))\). The affine-box bound with homogeneous density domination gives an arbitrarily small upper coefficient. This handles all possible shapes, not only strictly curved ones. Sending \(\varepsilon\downarrow0\) and \(t\downarrow0\) in (7) gives a neighborhood with upper coefficient at most \(b_d\Omega_\rho(L)\) plus any prescribed positive error.

## 5. Lower transfer, simultaneous events and fixed count

For a fixed full-dimensional \(L\subset K\) choose a finite set of distinct exposed points whose convex hull approximates \(L\) within the desired Hausdorff tolerance, using a fine net of directions with unique support points. Include \(d+1\) affinely independent vertices by refining the approximation if necessary. At each anchor choose a sufficiently small ball inside \(L\), so points of the ball beat the portion of \(L\) outside a small anchor neighborhood in the fixed exposing direction. The anchor neighborhoods are disjoint, cost arbitrarily little weighted affine measure, and are avoided by the independent positive-only patch selection of §4 (one needs just the lower approximate sum in (6)). A sample point in each ball is available eventually almost surely, and selecting one point per ball guarantees every intended hull stays close to \(L\).

Fix \(0<\alpha<1\), \(s=1-\alpha\), with a small \(\eta>0\) such that \(\alpha^2/8>(4+\sqrt m)\eta\). Require \(|F-q|<\eta\) on each normalized positive patch. Put each configuration of tolerance \(\eta\) into that patch via \((u,v)\mapsto(su,s^2v+2\eta)\). Its points satisfy \(u_i\in sQ,\ \eta<v_i-q(u_i)<3\eta,\ |s_i-u_i|<\eta\) for their supporting slopes \(s_i\). Hence they lie inside \(L\) using sufficiently small patches and the available inward vertical room. Their planes work within their own subtuple and at any \(w\in\partial Q\) lie strictly below \(F(w)\), by
\[
 F(w)-[v_i+s_i\cdot(w-u_i)]\ge
             |w-u_i|^2/2-4\eta-\eta|w-u_i|>0.
 \tag{8}
\]
By convexity of \(L\), a point on or below the plane with projection outside \(Q\) would give one at the boundary of \(Q\) by connecting it to the supporting point; impossible by (8). Within the column, the possible on-or-below part of \(L\) has bounded normalized height. It therefore shrinks in physical coordinates uniformly with the patch radius and can be confined to that patch's chart-group neighborhood. Disjoint bases within each group, disjoint ambient neighborhoods across groups and avoidance of all anchor neighborhoods now show that **every** chosen point is strictly exposed against all other patches and anchors, for all choices simultaneously. The anchor points themselves are strictly exposed by their choosing directions. This is the cap-protection geometry of the annealed lower proof, and does not lose vertices in the change to random configurations.

Each physical patch is of Jacobian \(Js^{m+2}\) relative to its local slab. The process there dominates a homogeneous Poisson process of normalized rate \(\lambda Js^{m+2}\rho_{\min}\); (3) and (5) give log lower coefficient at least \(b_d s^mJ^p\rho_{\min}^p\). Each choice of local subsets and the fixed anchors gives a distinct convex-position subset, since all the sample domains in this construction are disjoint. Thus log counts add. Taking the density comparison error and loss in (6) to zero and \(\alpha\to0\) proves the lower limit at least \(b_d\Omega_\rho(L)\) in any neighborhood of \(L\). For zero weighted affine perimeter, a lower coefficient of zero suffices, and can be obtained by the anchors in any nearby full-dimensional shape (every lower-dimensional \(L\) can be so approximated inside \(K\)). This argument only needs absolute continuity of the sample to eliminate point collisions and degeneracies.

To justify the simultaneous formulation, first note that (7) and the local lower bound imply upper semicontinuity of \(\Omega_\rho\) on \(\mathcal K(K)\). For any deterministic \(L_j\to L\), take a fixed upper-bound neighborhood of \(L\) with coefficient at most \(b_d\Omega_\rho(L)+\varepsilon\); the countably many local lower bounds after \(L_j\) enters it hold on one probability-one event, giving \(b_d\Omega_\rho(L_j)\le b_d\Omega_\rho(L)+\varepsilon\). This is a deterministic implication after comparing the limit inequalities. Positivity on an inscribed ball and compactness prove the assertion about the supremum. For each closed \(F\) first take a finite subcover of its upper neighborhoods, giving its upper bound. The upper bounds may be enforced on a single event by taking all finite unions of closed metric balls of rational radii from a countable dense set of centers; these approximate every closed set from outside within vanishing distances, and upper semicontinuity gives convergence of the corresponding suprema. For the lower bound choose a countable open basis and, for each basic open, a sequence of shapes approaching its supremum. This yields the common event for all open sets. Both choices are deterministic.

Finally build one increasing Poisson sample with intensity \(\rho(x)\,dx\,d\lambda\). Arrival locations in order are iid of density \(\rho\), and the \(n\)-th arrival time divided by \(n\) tends almost surely to \(1\). Counts with a hull condition are monotone under adding points. Sandwich at the neighboring integer intensity times to transfer every bound, including closed/open tests, to the fixed-size sample. The compact-space large deviation principle follows by dividing the measures by the total count.

**Priority and scope.** The affine patches and cap separation are borrowed explicitly from the campaign's public higher-dimensional **annealed** draft, which addresses Bárány's original fixed-size probability formula (3.1). Our new input is the thermodynamic Poisson log pressure with tolerance loss, and its self-bounding concentration, leading to (1). [Marckert–Morin (2026)](https://doi.org/10.1214/26-EJP1563) study fixed-size annealed probabilities with a prescribed flat floor, a different conditioning/observable. Neither an exact numerical pressure nor a quenched/annealed equality is proved here.
