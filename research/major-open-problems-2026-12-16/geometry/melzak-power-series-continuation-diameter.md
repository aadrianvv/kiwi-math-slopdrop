# Melzak (1965), Problem (32): exact maximum, asymptotically sharp minimum, and second-step geometry

**Scope.** [Melzak, Problems connected with convexity, Canadian Math. Bull. 8 (1965), 565–573, (32), printed pp. 570–571](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=6) asks how to place \(n\) specified unit-circle singularities to minimize/maximize the diameter after \(m\) successive Taylor disks, and asks about boundary arcs and the least arrival step. We use his explicitly stipulated geometric model: for a nonempty finite \(S\subset\mathbb S^1\), write \(\rho_S(z)=\min_{s\in S}|z-s|\) and let
\[
R_0(S)=\{0\},\qquad R_{j+1}(S)=\bigcup_{z\in R_j(S)}B(z,\rho_S(z)),
\]
where disks are **open**. This models, in particular, functions meromorphic in the finite plane with exactly these poles. It makes no claim that a multivalued germ is single-valued on the union, nor that projected obstructions for individual branches can be inferred from a set of singular values alone.

**Theorem.** For each \(m\ge1\) and \(n\ge1\), the supremum of \(\operatorname{diam}R_m(S)\) over \(n\) distinct points is
\[
D_m^+=2^{m+1}\cos^{m+1}\!\left(\frac{\pi}{2(m+1)}\right).
\]
It is attained for \(n=1\) or \(m=1\), and is not attained for \(m,n\ge2\). For \(m\) fixed, the infimum \(D_m^-(n)\) satisfies
\[
D_m^-(n)=2+\frac{2\pi C_m}{n}+O_m(n^{-2}),\qquad
C_1=0,\quad C_{j+1}=C_j+\sqrt{C_j^2+1}.
\]
The regular placement is asymptotically optimal to this order; nevertheless, **it is not minimizing at step two for any even \(n\ge2\)**. For two singularities at step two we give the exact minimizer, at a strictly nonantipodal separation. We also give exact maximal modulus at every stage, all second-step boundary arcs, and an exact algorithm for the least step when the input coordinates are real algebraic. We do not claim the exact general finite-\(n,m\) minimum or a list of higher-step arc types.

## 1. Closed control and the single-obstacle diameter

Write \(K_j(S)=\overline{R_j(S)}\). Then
\[
K_{j+1}(S)=\{z+u\rho_S(z):z\in K_j(S),\ |u|\le1\}.
\tag{1}
\]
Indeed the right side is compact and contains \(R_{j+1}\). If \(\rho_S(z)>0\), approximate \(z\) by \(z_i\in R_j\) and replace \(u\) by \((1-1/i)u\), which gives a strict chain in the limit. If \(\rho_S(z)=0\), the endpoint sought is \(z\) itself and the nestedness \(R_j\subset R_{j+1}\) applies: \(R_j\) avoids \(S\), since open disks with radius nearest-obstacle distance avoid every obstacle. This also treats \(j=0\) directly. Diameters and supports of \(R_j\) equal those of \(K_j\). For compact nonempty sets, (1) and
\(\left|\rho_S(z)-\rho_{S'}(z')\right|\le |z-z'|+d_H(S,S')\)
give \(d_H(K_j(S),K_j(S'))\le(2^j-1)d_H(S,S')\) by coupling controls. This includes coalescence of distinct obstacles.

For \(S=\{s\}\), translate \(s\) to the origin, so \(K_1\) is the disk centered at \(-s\) of radius one. Let \(H_j\) be the support of the translated \(K_j\). Since the next radius at the translated \(z\) is \(|z|\), the recurrence for unit \(v\) is
\[
H_{j+1}(v)=\max_z(v\cdot z+|z|)
=\max_{|u|=1}H_j(v+u)
=2\max_{|w|=1}(v\cdot w)_+ H_j(w).
\tag{2}
\]
Here \(v+u=2(v\cdot w)w\) with \(v\cdot w>0\) whenever \(v+u\ne0\), and conversely choose \(u=2(v\cdot w)w-v\). The exceptional \(v+u=0\) contributes zero; \(H_j\ge0\) because the origin belongs to the translated compact set.

Let \(\phi\in[-\pi,\pi]\) be the signed angle from \(-s\) to \(v\). Since \(H_1(v)=1+\cos\phi=2\cos^2(\phi/2)\), iterating (2) expresses \(2^{-m}H_m(v)\) as a maximum of products of \(m+1\) cosines: two copies of half the signed initial angle from \(-s\), and the \(m-1\) signed shortest increments between successive support directions. For a positive product the angles are all in \((-\pi/2,\pi/2)\); their sum agrees with \(\phi\) modulo \(2\pi\). By strict concavity of \(\log\cos\), and monotonicity of \(\cos t\) with \(|t|\) on this range, the product is at most \(\cos^{m+1}(\phi/(m+1))\). The chain with initial angle \(2\phi/(m+1)\) and remaining increments \(\phi/(m+1)\) attains the bound. The only zero-base endpoint \(m=1,|\phi|=\pi\) follows directly from the disk. Thus
\[
H_m(v)=2^m\cos^{m+1}\!\left(\frac{\phi}{m+1}\right).
\tag{3}
\]
In particular for \(m\ge2,\phi=\pm\pi/2\), strictness in the preceding inequalities forces the initial support direction to have angle \(2\phi/(m+1)\) from \(-s\).

To maximize the width in (3), set \(p=m+1\), \(a=|\phi|/p,\ b=(\pi-|\phi|)/p\); then \(a+b=\pi/p\). Its derivative as \(a\) increases has the sign of \(g(b)-g(a)\) where \(g(a)=\sin a\cos^{p-1}a\). For \(0<a<b\),
\[
\frac{d}{da}\log\frac{g(b)}{g(a)}
=-\sin(a+b)\left(\frac1{\sin a\sin b}-\frac{p-1}{\cos a\cos b}\right).
\]
Since \(\tan a\tan b=[\cos(a-b)-\cos(a+b)]/[\cos(a-b)+\cos(a+b)]\le\tan^2(\pi/(2p))\), this is negative if \(p\ge3\): convexity of tangent on \([0,\pi/4]\) gives \(\tan^2(\pi/(2p))\le4/p^2<1/(p-1)\). The log ratio vanishes at the midpoint. Hence for \(m\ge2\) the unique maximizing unoriented direction is transverse to \(s\), and its width is \(D_m^+\). The maximum width of a compact set is its diameter, by maximizing \(v\cdot(z-z')\) first in \(v\). The case \(m=1\) is the unit disk.

For general \(S\), \(K_m(S)\subset K_m(\{s\})\) for every \(s\in S\), so its diameter is at most \(D_m^+\). If \(m\ge2\) and equality held, fix \(s\in S\), take the resulting transverse direction, and note that both opposite supports of the singleton model would be attained by chains valid for \(S\). Each such maximizing chain for the singleton must use a maximal singleton radius in every step from step two onward. To see this explicitly, in translated coordinates a chain attaining a positive support at direction \(v\) must have its last displacement \(v|z|\), where \(z\) is its penultimate position. In particular \(z\ne0\); with \(u=z/|z|\) the position \(z\) must attain the support in direction \(v+u\ne0\) in (2). Recurse on the nonzero successive support directions; each support reached must be positive, since homogeneity and (2) preserve positivity on a maximizing positive chain. The chain of directions is precisely one of those that maximizes the cosine product. The first point of each opposite transverse chain, in the original coordinates, is therefore forced to be one of
\[
z_\pm=-\cos(\pi/p)s\pm\sin(\pi/p)Js,
\]
where \(J\) is a quarter-turn (the two signs may be interchanged depending on orientation). If \(s'\ne s\) is another obstacle, then
\[
(z_++z_-)\cdot(s'-s)=2\cos(\pi/p)(1-s\cdot s')>0.
\]
Thus at least one of the two first points is strictly closer to \(s'\) than to \(s\); its required step-two singleton radius is not admissible. This contradiction proves nonattainment. Conversely let \(n\) distinct obstacles coalesce to \(s\). The Hausdorff estimate after (1) gives convergence of diameters to the singleton value, without turning an original strict arrival into a closed arrival.

## 2. All-stage maximal modulus, and the leading minimum

Take the increasing cyclic arguments of the singularities and write \(g_i\) for their cyclic gaps, with \(g_1=2\pi\) by convention for one obstacle. Let \(\theta_i\) be the midpoint angle of gap \(i\). Define for \(0\le\delta\le\pi\)
\[
r_1(\delta)=1,\qquad
r_{j+1}(\delta)=r_j(\delta)+\sqrt{r_j(\delta)^2+1-2r_j(\delta)\cos\delta}.
\tag{4}
\]
At each midpoint direction \(e^{i\theta_i}\), the nearest-angular distance to \(S\) equals \(g_i/2\). A radial chain in (1), taking the outward radius in that direction at every step, reaches \(r_j(g_i/2)e^{i\theta_i}\) in \(K_j(S)\). Conversely for any unit \(v\), \(\rho_S(rv)^2=r^2+1-2r h_{\operatorname{conv}S}(v)\). The minimum of that support function on the circle is \(\cos(\max_i g_i/2)\), attained at a largest gap midpoint. For \(c\in[-1,1]\), \(r\mapsto r+\sqrt{r^2+1-2cr}\) is nondecreasing because the square root is the distance to a fixed unit point along a ray and is \(1\)-Lipschitz. Induction proves that the largest modulus in \(K_j\) is exactly \(r_j(\max_i g_i/2)\).

For fixed \(j\), as \(\delta\downarrow0\),
\[
r_j(\delta)=1+C_j\delta+O_j(\delta^2).
\tag{5}
\]
Indeed the square root in (4) is \(\sqrt{(r_j-1)^2+2r_j(1-\cos\delta)}
=\delta\sqrt{C_j^2+1}+O_j(\delta^2)\), starting with \(C_1=0\). The regular placement gives diameter at most \(2r_m(\pi/n)\), the needed upper estimate. For the lower estimate take \(m\ge2\); we can restrict to configurations whose diameter is at most this upper bound, since all others already obey the desired lower estimate. As the closed unit disk belongs to \(K_m\), their diameter is at least \(1+r_m(\max g_i/2)\), by comparing the farthest tip to its opposite unit point. In particular it is at least \(1+r_2(\max g_i/2)=2+2\sin(\max g_i/4)\). Thus \(\max g_i=O_m(1/n)\) uniformly for the restricted configurations.

Let \(g(\theta)\) be the length of the gap containing \(\theta\) (values at endpoints immaterial). Then
\[
\max_{\theta\ {\rm away\ from\ endpoints}}\{g(\theta)+g(\theta+\pi)\}
\ \ge\ \frac1\pi\sum_i g_i^2
\ \ge\ \frac{4\pi}{n}.
\tag{6}
\]
The first inequality integrates on the circle and uses the fact that each gap contributes its length times its own length; the second is Cauchy–Schwarz. For the corresponding two gaps take the tips from (4). Their angle differs from \(\pi\) by at most \((g_i+g_k)/2=O_m(n^{-1})\). For bounded positive radii \(a,b\) near one, the distance of such tips is \(a+b-O_m(n^{-2})\), by the cosine law. Equations (5)–(6) give
\[
\operatorname{diam}R_m(S)\ge 2+\frac{C_m}{2\pi}\sum_i g_i^2-O_m(n^{-2})
\ge 2+\frac{2\pi C_m}{n}-O_m(n^{-2})
\]
in the restricted configurations, proving the sharp leading infimum. The same reasoning gives \(\sum_i(g_i-2\pi/n)^2=o(n^{-1})\) if \(m\ge2\) and the diameter is \(D_m^-(n)+o(n^{-1})\): the farthest-tip bound still gives the needed \(O(1/n)\) largest gap in that slightly enlarged class. For \(m=1\) every placement gives the same disk.

## 3. Step-two minima: regular even placements fail; exact two-point answer

By (1), the step-two diameter is the maximum over \(z,z'\) in the closed unit disk of
\[
|z-z'|+\rho_S(z)+\rho_S(z').
\tag{7}
\]
This is exactly the largest distance between the two closed disks with the specified centers and radii. Keeping the angular directions fixed, each radial parameter \(r\in[0,1]\) separately appears in a convex function: the chord length is a norm of an affine expression, and \(\rho_S(rv)=|rv-s_v|\), where the nearest choice \(s_v\) maximizes \(v\cdot s\) independently of \(r>0\), and the equality also holds at \(r=0\). Hence it suffices to take both centers in \(\{0\}\cup\mathbb S^1\).

Let \(n=2k\) and \(g=2\pi/n\). In the regular placement, \(\rho_S\) on the circle is bounded by \(q(g)=2\sin(g/4)\) with equality precisely at the gap midpoints. Both centers on the circle yield a maximum \(2+2q(g)\), and equality occurs precisely at opposing gap midpoints. If one center is zero the value is at most \(2+q(g)\), strictly smaller; if both are zero the value is 2. Perturb the first \(k\) gaps to \(g+\varepsilon\), the following \(k\) to \(g-\varepsilon\). Choose small disjoint angular neighborhoods of the original midpoints, each strictly inside its gap also upon this perturbation. Outside the products of opposing neighborhoods, compactness and the equality characterization give a fixed gap below \(2+2q(g)\) at the regular placement, which remains a strict gap at small perturbation by uniform continuity of (7). Within those products, (7) is at most \(2+q(g+\varepsilon)+q(g-\varepsilon)<2+2q(g)\), since the largest angular distance to \(S\) in a gap of length \(G\) is \(G/2\) and \(q\) is strictly concave on \((0,2\pi)\). Thus the regular configuration fails to minimize for every even \(n\).

For an exact illustration, take \(S=\{e^{2ia},e^{-2ia}\}\), with \(0<a\le\pi/4\) and smaller separation \(4a\). Write the absolute arguments of circle centers as \(2u,2v\) for \(u,v\in[0,\pi/2]\). For fixed \(u,v\), opposite signs maximize their chord (from \(\cos(2u-2v)-\cos(2u+2v)=2\sin 2u\sin 2v\ge0\)); the radii are \(2|\sin(u-a)|,2|\sin(v-a)|\). Half of (7) is then
\[
\sin(u+v)+|\sin(u-a)|+|\sin(v-a)|.
\]
If \(u,v\ge a\), for fixed sum the last two terms are maximized at \(u=v=w\) by sine concavity. Maximizing \(\sin(2w)+2\sin(w-a)\) on \([a,\pi/2]\) gives \(w=(\pi+a)/3\) (its derivative is \(4\cos((3w-a)/2)\cos((w+a)/2)\)); the value is \(3\sin((\pi-2a)/3)\). When \(u,v\le a\), the same argument gives \(w=a/3\) and \(3\sin(2a/3)\), no greater than the preceding value. In the mixed case \(u\le a\le v\), the derivative in \(v\) is \(2\cos(v+(u-a)/2)\cos((u+a)/2)\ge0\). At \(v=\pi/2\) the expression is \(\cos u+\sin(a-u)+\cos a\), decreasing in \(u\), with maximum \(1+\sin a+\cos a\). Zero centers in (7) cannot improve this mixed value. Consequently
\[
\operatorname{diam}R_2(S)
=\max\left\{6\sin\!\left(\frac{\pi-2a}{3}\right),\,2+2(\sin a+\cos a)\right\}.
\tag{8}
\]
The first branch strictly decreases and the second strictly increases on \((0,\pi/4)\), with reversed ordering at the two endpoints. The unique intersection is the exact minimizer up to isometries.

## 4. Boundary at stage two and exact least-step feasibility

Put \(C=\operatorname{conv}S\). For \(|w|\ge1\), expansion of the strict inequalities for a step from \(|z|<1\) gives
\[
w\in R_2(S)\quad\Longleftrightarrow\quad
|w|^2-1< 2\max_{|z|\le1}\min_{s\in S} z\cdot(w-s)=2\,d(w,C).
\tag{9}
\]
The strict test is unchanged when the supremum over \(|z|<1\) is computed over its closure. To identify the maximum, its upper bound follows by evaluating the minimum linear functional on \(C\) at the projection of \(w\). If \(w\notin C\), the unit vector directed from the projection to \(w\) gives equality by the projection inequality; otherwise \(z=0\) does. Every \(|w|<1\) belongs to \(R_2\), every point of \(S\) is excluded but in its boundary, and every other point of the unit circle satisfies (9) strictly by strict convexity of the unit disk. Outside that disk, equality in (9) is exactly the boundary: distance to \(C\) is differentiable there, and the radial derivative of \(2d(w,C)-|w|^2+1\) is at most \(2-2|w|<0\). On the projection chamber of a vertex \(s\), writing \(w=s+ru\) with \(|u|=1\) gives the cardioid arc \(r=2(1-s\cdot u)\). On the chamber projecting to a relative-interior side point with outward unit normal \(\nu\), it gives the circular arc \(|w-\nu|^2=2-2h_C(\nu)\). These formulae are restricted to their chambers and \(|w|>1\), with transition endpoints obtained by taking closures. For a segment \(C\) there are both normal directions on its interior; for a singleton there is just the vertex rule.

For all fixed \(j\) the relation \(w\in R_j(S)\) is the existential real polynomial condition on a chain \(z_0=0,\ z_j=w\) with \(|z_{\ell+1}-z_\ell|^2<|z_\ell-s|^2\) for every \(\ell,s\). Therefore the joint region and its boundary are semialgebraic, and a real-algebraic input admits an exact successive feasibility algorithm for the least step. If \(w\notin S\), the search terminates: take a compact polygonal path from \(0\) to \(w\) avoiding \(S\), at positive minimum distance from \(S\), and subdivide its segments to lengths strictly below that distance. If \(w\in S\) it is never reached, while \(w=0\) is reached at step zero. Neither equality in a polynomial chain nor a boundary point in (9) by itself counts as an open arrival.

**Priority check.** Original pp. 570–571 were checked directly. Targeted searches for exact Problem (32), nearest-singularity disk iteration, diameter and cardioid produced standard analytic-continuation disk-chain discussions (e.g. Stewart–Tall, *Complex Analysis*, chapter 14 for the antipodal-pole motivating example), not the singularity-placement diameter results above. The ordinary chain-of-disks interpretation and real quantifier-elimination tool are not novelty claims. The exact arbitrary-\(n,m\) minimum remains open in this note.