# Finite anchored Gram laws determine analytic radial bodies

## 1. Result and limits

Let $d\ge2$. A body star-shaped about a specified origin has positive radial function $f:S^{d-1}\to(0,\infty)$, so $K_f=\{t\omega:0\le t\le f(\omega)\}$. Suppose $f$ and $g$ are real-analytic. Independently sample $r$ points from each body, prescribing for each label either uniform volume or uniform boundary area.

**Theorem.** For any one fixed common prescription, if the full labelled **anchored Gram laws** of those $r$ points agree and $r>\binom d2$, then $K_f$ and $K_g$ are related by an orthogonal map fixing the origins. Thus two labelled samples suffice in the plane: the data are their two distances to the specified center together with their mutual distance. This includes convex bodies with real-analytic regular boundary and specified interior origin: radial projection is transverse to the boundary by convexity and the interior ball, so their radial functions are real-analytic.

The anchored qualification is essential to the statement. This does not claim reconstruction from unanchored pairwise distances of volume samples. A different, unanchored surface-only assertion is recorded in §4. The smooth counterexamples based on localized modifications, related to [García–Pelayo 2016, §§5–6](https://www.m-hikari.com/ams/ams-2016/ams-25-28-2016/p/garciaAMS25-28-2016.pdf#page=12), use a different regularity class. [Mémoli–Needham](https://doi.org/10.1111/sapm.12526) study inverse problems for ordinary pair-distance laws, including failure of a general curve-histogram conjecture; this is not that law. Targeted searches and direct default-branch code searches did not identify this finite anchored analytic result.

## 2. From any prescribed Gram law to an orbit of boundary radii

Let $G=O(d)$ and average the product measure of the prescribed samples over a common Haar-uniform orthogonal map. The Gram law determines this averaged probability measure. Indeed two tuples with the same Gram matrix lie in one orthogonal orbit: the matching correspondence gives a linear isometry between their spans, which extends orthogonally. For a continuous test on a common compact ball product, its Haar average is continuous and constant on the Gram fibers, hence factors continuously through the Gram image (a continuous surjection from compact space to Hausdorff space is a quotient). The averaged probability measures therefore agree.

Let $d\omega$ be sphere surface measure. In polar coordinates $(\omega,t)$, a raw volume measure is $d\omega\,t^{d-1}\mathbf 1_{\{0<t<f(\omega)\}}\,dt$, and raw boundary area is $d\omega\,J_f(\omega)\delta_{f(\omega)}(dt)$, where $J_f$ is the positive continuous sphere-to-boundary area Jacobian. For example the radial immersion $f(\omega)\omega$ has tangent metric $f^2 I+\nabla f\otimes\nabla f$, giving the Jacobian and its positivity. These formulas also account for the usual body volume and boundary area normalizations.

To extract the boundary radii from the averaged product, fix a smooth compactly supported function $\psi_i$ on $(0,\infty)$ for each label. At a volume label test the radial coordinate by $t^{1-d}\psi_i'(t)$; at a surface label test by $\psi_i(t)$. These are continuous compactly supported radial tests away from 0, so they may be freely multiplied by any continuous test of the $r$ directions. Integration in the radius at a volume label gives precisely $\psi_i(f(\omega_i))$ since $\psi_i$ vanishes near 0. At a surface label it gives $J_f(\omega_i)\psi_i(f(\omega_i))$. Consequently equality of averaged raw tests, with the appropriate original probability normalizations, gives equality of the functions
$
 (\omega_1,\ldots,\omega_r)\longmapsto
 \int_G w_f(U,\omega)\prod_{i=1}^r\psi_i(f(U\omega_i))\,dU
$
for $f$ and $g$. Here $w_f$ is the product of the positive area Jacobians at surface labels divided by the product of the original total masses, and is strictly positive and continuous. The direction tests first give equality almost everywhere with respect to the product sphere measure, and continuity of the displayed angular functions gives equality everywhere. The change from $U^{-1}$ to $U$ is Haar invariance under inverse.

For every fixed angular tuple, the displayed identity for all radial product tests implies equality of the two finite weighted pushforward measures of Haar measure under $U\mapsto (f(U\omega_i))_i$ and $U\mapsto(g(U\omega_i))_i$. Product tests determine these measures on a common compact subset of $(0,\infty)^r$. Strict positivity of the weights and full support of Haar measure make the supports exactly the respective compact images of $G$. In particular, for **every** $(\omega_i)_i$ there exists one **common** $U\in G$ for which
$
 f(\omega_i)=g(U\omega_i)\qquad(1\le i\le r). \tag{1}
$
No equality of volume and area normalization constants needs to be assumed. This argument works for any fixed mixture, not merely by choosing a surface prescription instead of a volume one.

## 3. A finite observation principle for analytic families

We give an elementary measure-zero argument instead of requiring a stratification theorem. Suppose, towards contradiction, that $f-g\circ U$ is not identically zero for every $U\in G$. For any such $U$ the difference is analytic on the connected sphere, so at any zero it has some first nonzero finite-order partial derivative in a local analytic coordinate chart. Choose a multi-index $\alpha$ of order one less, so $\partial^\alpha(f-g\circ U)$ vanishes at the zero but one of its first derivatives in the sphere coordinates is nonzero. This includes $\alpha=0$ for an ordinary zero. If all derivatives vanished, the analytic identity theorem on the connected sphere would give the excluded identity.

In countably many analytic charts, and for each choice of such a derivative multi-index at each of the $r$ sphere entries, consider the $r$ equations
$
 \partial_{\omega_i}^{\alpha_i}(f(\omega_i)-g(U\omega_i))=0
 \qquad(1\le i\le r)
$
on the open set where the indicated first derivatives in the separate sphere coordinates are nonzero. Their joint differential is surjective, since varying the coordinates of $\omega_i$ affects only its own equation. Thus their common set there is a smooth submanifold of dimension $\binom d2+r(d-1)-r$. These submanifolds cover all solutions of (1) with the common rotation included as a variable, if no global congruence exists. Each projection of one of them to $(S^{d-1})^r$ has measure zero when $r>\binom d2$, by smooth parametrization in countably many charts of smaller dimension. The countable union cannot cover the sphere product, contrary to (1). This proves anchored analytic rigidity. In fact finitely many boundary radii at almost every fixed $r$-tuple of directions cannot be fitted by any common rotation of any *given* noncongruent analytic candidate.

## 4. Optional distinction: unanchored data on analytic surfaces

For connected compact regular real-analytic embedded hypersurfaces without boundary $X,Y\subset\mathbb R^d$, the support of the law of the **unanchored** distance matrix of $r>\binom{d+1}{2}$ independent full-support surface samples determines the hypersurface up to Euclidean isometry. This includes uniform boundary samples from convex bodies with such boundaries. It is a surface-only statement, not an inference for uniform volume samples.

Indeed, equality of the two compact support images under the continuous labelled distance-matrix map means that every $r$-tuple from $X$ can be carried into $Y$ by one Euclidean isometry (subtract the first position and use equal Gram matrices). If no isometry sends $X$ onto $Y$, the intersection of any rigid image of $X$ with $Y$ contains no relatively open patch of that image. To see the latter, a local analytic defining function for $Y$ vanishes identically on the intersecting connected chart of $X$ if it vanishes on an open subset. Thus the locus of local coincidence, if nonempty, is both open and closed in $X$: at a limit point use a connected $X$-chart and a local analytic defining function for the closed hypersurface $Y$. Connectedness gives $X\subset Y$, which is also open in the connected equal-dimensional $Y$, hence equality. For each matched tuple entry use a local analytic defining function for $Y$ at its image and restrict it to $X$ after the isometry. This analytic function is not identically zero on any local chart. The same finite nonzero derivative argument as in §3 now gives a countable covering by subsets of smooth dimension at most $\dim E(d)+r(d-2)=\binom{d+1}{2}+r(d-2)$, too small to project onto $X^r$. This proves the assertion; in the plane four boundary samples suffice by this argument.
