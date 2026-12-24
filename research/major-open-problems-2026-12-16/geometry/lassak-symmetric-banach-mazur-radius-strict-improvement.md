# The Euclidean ball is not an optimal center of the real symmetric Banach–Mazur compactum

Research proof, December 2026. [Lassak, *Approximation of convex bodies by parallelotopes*, Bull. Polish Acad. Sci. Math. 39 (1991), p. 222](https://www.researchgate.net/profile/Marek-Lassak/publication/265370726_Approximation_of_convex_bodies_by_parallelotopes/links/5fa0259392851c14bcfca0b6/Approximation-of-convex-bodies-by-parallelotopes.pdf#page=4) conjectured that a particular clipped ball is a better center of the real symmetric Banach–Mazur compactum than the Euclidean ball. The exact existential question is [Lassak–Szarek, Problem 7(i), arXiv:2611.21947, p. 17](https://arxiv.org/pdf/2611.21947#page=17), which also records Lassak's more specific conjecture on p. 42. We answer the existential question affirmatively in every dimension \(n\ge2\), even using centers arbitrarily smoothly close to the ball. We do not establish this for Lassak's particular clipped ball, or give the universal factor below one asked for in Problem 7(ii). In dimension two the exact optimal radius \(\sqrt{3/2}\) is known by Asplund–Stromquist (see Theorem 4 of that survey).

**Theorem.** For every fixed \(n\ge2\), there is a nonconstant even real-analytic \(g:\mathbb S^{n-1}\to[0,1]\) such that the origin-symmetric bodies \(C_t\) of radial function \(1+tg\), for all sufficiently small \(t>0\), are positively curved and satisfy
\[
 \sup_{K=-K} d_{\rm BM}(C_t,K)\ \le\ \sqrt n(1-t/4)\ <\ \sqrt n .
\]
The supremum is over full-dimensional convex bodies in \(\mathbb R^n\), and \(d_{\rm BM}\) is the multiplicative distance. In particular the ball is not even a local minimizer of the radius functional.

## 1. Both contact sets of every Euclidean extremizer are finite

Let \(B\) denote the Euclidean unit ball. All bodies can be put in the compact Hausdorff family \(\mathcal N=\{K=-K:B\subset K\subset\sqrt n B\}\), by John's theorem. For \(K\in\mathcal N\) with \(d_{\rm BM}(K,B)=\sqrt n\), define
\[
 U=\{u\in\mathbb S^{n-1}:h_K(u)=1\},\qquad
 V=\{v\in\mathbb S^{n-1}:\rho_K(v)=\sqrt n\}.
\]
Both are nonempty, since otherwise the ratio is improved with concentric balls alone. All cross pairs satisfy
\[
                        |u\cdot v|\le1/\sqrt n.                         \tag{1}
\]
Indeed \(h_K(u)=1\) and symmetry give the strip \(|u\cdot x|\le1\) for all \(x\in K\), including \(x=\sqrt n v\).

Both \(\{u u^{\mathsf T}:u\in U\}\) and \(\{v v^{\mathsf T}:v\in V\}\) have \(I/n\) in their convex hulls. This is the equality case of the Ader decomposition as developed in [Grundbacher–Kobos, Corollary 2.2 and its equality discussion, arXiv:2407.08829, pp. 9–10](https://arxiv.org/pdf/2407.08829#page=10). Here is also a direct short argument for the fact needed. Minimize \(\operatorname{tr}(M^2)\) on the compact convex hull of \(v v^{\mathsf T}\). For each \(v\in V\), the one-sided derivative toward \(v v^{\mathsf T}\) gives \(v^{\mathsf T}Mv\ge\operatorname{tr}(M^2)\). The trace of \(M\) is one. Write \(A=M-I/n\). By (1), \(u^{\mathsf T}Au\le0\) on \(U\); if \(M\ne I/n\), on all \(V\) one has \(v^{\mathsf T}Av\ge\Delta=\operatorname{tr}(M^2)-1/n>0\).

In that case set \(E_s=(I+s(A-\Delta I/4))B\) for small \(s>0\). The support and radial functions of \(E_s\) have the same uniform first variation \(x^{\mathsf T}Ax-\Delta/4\), by expanding \(|(I+s(A-\Delta I/4))x|\) and \(|(I+s(A-\Delta I/4))^{-1}x|^{-1}\). It is strictly negative on \(U\), and the radial variation of \((1-s\Delta/4)E_s\) is strictly positive on \(V\). The inequalities persist in angular neighborhoods of these closed sets, while there is fixed positive support or radial slack from \(K\) on their compact complements. Therefore \(E_s\subset K\subset\sqrt n(1-s\Delta/4)E_s\) for sufficiently small \(s\), a contradiction. Thus \(I/n\) is in the outer convex hull. Apply the same argument to \(\sqrt n K^\circ\), which lies in \(\mathcal N\) and has the same distance to \(B\) by polarity. Its outer set is \(U\), proving the other assertion.

Choose a finite positive-weight subset of \(V\) representing \(I/n\); it spans \(\mathbb R^n\). For every \(u\in U\), all the squares \((u\cdot v_i)^2\) in the representation are at most \(1/n\), while their weighted mean is \(u^{\mathsf T} Iu/n=1/n\). Thus each is exactly \(1/n\). In particular the signs of \(u\cdot v_i\) against any \(n\) independent chosen \(v_i\) determine \(u\) completely. This gives \(|U|\le2^n\). The same argument with the positive-weight subset of \(U\) gives \(|V|\le2^n\). It is important that this bounds the *full* contact sets, not merely the sizes of the two decompositions.

## 2. A universal separator up to rotation

For every \(n\ge2\), integer \(M\), and fixed \(a>0\), there is a smooth function \(f:\mathbb R P^{n-1}\to[0,1]\) such that for every two nonempty sets \(U,V\) of at most \(M\) points with \(d(U,V)\ge a\), one can rotate them simultaneously so that \(f=0\) on the rotated \(U\) and \(f=1\) on the rotated \(V\). We use the usual projective angular distance. Haar probability of a ball of small radius \(b\) is bounded above and below by constants depending on \(n\) times \(b^{n-1}\).

For the proof, choose a maximal \(\delta\)-separated net \(D\) in projective space with \(0<\delta<a/20\). It covers by \(\delta\)-balls, has \(O_n(\delta^{-(n-1)})\) points, and at most \(O_n(1)\) net points are within \(4\delta\) of any fixed point, by disjoint balls of radius \(\delta/3\). Color each net point independently black or white with equal probabilities. A smooth partition of unity of bumps supported in the \(2\delta\)-balls gives \(f\) by taking the weighted average of the colors \(0,1\). It suffices to choose a coloring with the following property: for every pair of lists of \(D\)-points of lengths at most \(M\) separated from each other by at least \(a/2\), some rotation places only black centers within \(4\delta\) of the first list and only white centers within \(4\delta\) of the second.

Fix one such pair of lists. We choose \(N=\lfloor c_{n,M}\delta^{-(n-1)}\rfloor\) test rotations *before* looking at the colors, such that points in distinct rotated copies of the combined list have mutual distance \(>8\delta\). In fact, for each earlier point \(y\) and any current unrotated point \(x\), the set of rotations with \(d(Rx,y)\le8\delta\) has Haar probability \(O_n(\delta^{n-1})\), since \(Rx\) is Haar uniform. At the next choice the union of all the excluded sets has measure at most \(C_n(2M)^2N\delta^{n-1}<1\), for sufficiently small fixed \(c_{n,M}\). This greedy packing does not assume independence of random rotations.

Within any one trial the two opposite-color sets of centers are disjoint, by the separation \(a/2>8\delta\), and the total number of queried centers is bounded by a constant depending only on \(n,M\). Its success probability is therefore at least \(p_{n,M}>0\). Across trials these center sets are disjoint, so the coloring events are independent. For the fixed pair, failure has probability at most \(\exp(-p_{n,M}N)\). The number of possible pairs of lists is at most \(O_M(|D|^{2M})\), a polynomial in \(1/\delta\), and hence the union bound is less than one for small enough \(\delta\). Fix a successful coloring. Approximate any actual \(U,V\) by net points at distances at most \(\delta\); their two lists still have separation \(a/2\). The rotation obtained for the net lists has the required color at every partition-of-unity bump active on the actual points, because \(2\delta+\delta<4\delta\). This proves the separator.

Lift \(f\) to an even function on the sphere. By uniform polynomial approximation and averaging over the antipodal map, take an even polynomial on the sphere within \(1/32\) of \(f\), then affinely rescale its values into \([0,1]\). The resulting real-analytic \(g\) has, under an appropriate rotation, \(g|_U<1/8\) and \(g|_V>7/8\), uniformly for all configurations in question. We use this for the projective images of (1), with \(M=2^n\) and \(a=\arccos(1/\sqrt n)>0\). It makes \(g\) nonconstant, since extremizers exist (for example the cube).

## 3. A single perturbation improves the radius uniformly

For the fixed analytic \(g\) of §2, \(C_t\) with radius \(1+tg\) is a positive-curvature convex body for small \(t\) by \(C^2\) convergence to the ball. Its support function is
\[
                         h_{C_t}(x)=1+tg(x)+O_g(t^2)                    \tag{2}
\]
uniformly in unit \(x\). Indeed in the maximum over unit \(y\) use \(x\cdot y=1-|x-y|^2/2\), \(g\ge0\) and a Lipschitz bound for \(g\); evaluation at \(y=x\) gives the lower bound, and \(t\operatorname{Lip}(g)|x-y|-|x-y|^2/2\le O_g(t^2)\) gives the upper.

Fix one extremizer \(K_0\in\mathcal N\). Choose the rotation from §2 and denote by \(Q_t=(1-t/4)R^{-1}C_t\) its scaled template in the coordinates of \(K_0\). In fixed open angular neighborhoods of its \(U,V\), the rotated \(g\) is still respectively \(<1/8\) and \(>7/8\). On the first neighborhood, (2) gives \(h_{Q_t}\le1\) for small positive \(t\). On the second,
\[
  \rho_{\sqrt n(1-t/4)Q_t}\ \ge\
          \sqrt n(1-t/4)^2(1+7t/8)\ \ge\ \sqrt n
\]
for all sufficiently small positive \(t\). On the complements of those respective neighborhoods, \(h_{K_0}>1\) and \(\rho_{K_0}<\sqrt n\) have strictly positive uniform gaps. The gaps (with half their original sizes) persist on a fixed Hausdorff neighborhood of \(K_0\) inside \(\mathcal N\). Here supports are uniformly continuous in Hausdorff distance, and radials are too on this sandwiched family, e.g. by polarity and the common inner ball. By (2) and uniform radial convergence of the template, after an additional fixed restriction on small \(t\), this proves
\[
                  Q_t\subset K\subset \sqrt n(1-t/4)Q_t
\]
for every \(K\) in that Hausdorff neighborhood and every such \(t\).

The extremizer subset of \(\mathcal N\) is compact, because \(d_{\rm BM}(K,B)\) is continuous there (Hausdorff perturbations yield mutual \(1+o(1)\) dilations using the common inner ball). Take a finite subcover of those fixed neighborhoods and the minimum of their permitted \(t\) thresholds. The compact complementary family has \(d_{\rm BM}(B,K)\le\sqrt n-\varepsilon_n\) for some \(\varepsilon_n>0\), unless it is empty. Since \(B\subset C_t\subset(1+t)B\), the multiplicative triangle inequality gives \(d_{\rm BM}(C_t,K)\le(1+t)(\sqrt n-\varepsilon_n)\le\sqrt n(1-t/4)\) on this complementary family after one more restriction on \(t\). This completes the uniform assertion. \(\square\)

Prior scope: Grundbacher–Kobos also classify the extremizers in dimensions two and three (Theorem 2.4), and give a two-center covering result in the planar compactum. That is not a single improved center in all dimensions. The present ingredient is the simultaneous rotational separator of every full inner/outer contact pair, whose bounded cardinality follows from their established extremal decomposition. Targeted searches by the exact radius inequality and by the current survey problem found no earlier general single-center result.