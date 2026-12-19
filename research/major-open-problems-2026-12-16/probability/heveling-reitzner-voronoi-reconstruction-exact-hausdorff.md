# Exact leading Hausdorff error of Poisson–Voronoi reconstruction

**Historical scope.** [Heveling–Reitzner, 2009, §1](https://arxiv.org/pdf/0906.4238#page=4) ask how well the union of Poisson–Voronoi cells with nuclei in a convex body approximates it in Hausdorff distance. [Calka–Chenavier, Corollary 2](https://arxiv.org/pdf/1304.0170#page=15) proved an upper estimate at the \((\log \lambda/\lambda)^{1/d}\) scale. [Lachièze-Rey–Vega, Theorem 4 and Remarks 8–9](https://arxiv.org/pdf/1501.04724#page=25) proved the order for a broad class, including irregular sets, with almost-sure Poisson bounds and a binomial upper bound. These prior order results are not claimed here. The [earlier manuscript on this branch](../stochastic-geometry/poisson-voronoi-reconstruction-sharp-hausdorff.md) already gives the exact combined set and boundary Hausdorff constants for compact \(C^1\) bodies and fixed polytopes, including the same polyhedral cone capacity, flower-void method, and Poisson-to-binomial transfer. This is a companion to that result, not a second closure. Its additions are the exact outward error for **every** convex body and the sharper separated inward constant for \(C^1\) convex and all planar convex bodies, even nonsmooth ones; it also states the directed polytope split explicitly. The higher-dimensional nonsmooth inward case is not asserted in general.

## 1. Statement

Let \(K\subset\mathbb R^d\), \(d\ge2\), be compact convex with interior. Couple homogeneous Poisson processes \(\eta_\lambda\) of intensity \(\lambda\) by time marks from a unit intensity Poisson process on \(\mathbb R^d\times[0,\infty)\). Let \(K_\lambda\) be the union of the (closed) Voronoi cells of nuclei in \(\eta_\lambda\cap K\). Set
\[
D^+_\lambda=\sup_{z\in K_\lambda}\operatorname{dist}(z,K),\qquad
D^-_\lambda=\sup_{y\in K}\operatorname{dist}(y,K_\lambda).
\]
The usual extended-distance convention can be used until \(K_\lambda\) is nonempty and bounded; the proof gives this eventually almost surely. With \(\kappa_d=|B(0,1)|\),
\[
\frac{\lambda(D^+_\lambda)^d}{\log\lambda}\ \longrightarrow\ 
b_d^+:=\frac{d-1}{d\kappa_d}\qquad\text{almost surely}.
\tag{1}
\]
For a closed full-dimensional proper convex cone \(C\), put \(D_C(x)=\operatorname{dist}(x,C^c)\) and define
\[
\mathcal W(C)=\bigcup_{x\in C,\ |x|\le1}\overline B(x,D_C(x)),
\qquad w(C)=|\mathcal W(C)|.
\tag{2}
\]
For a polytope \(K\), let \(C_F\) be the translated-to-zero tangent cone at a relative interior point of a proper face \(F\). Then
\[
\frac{\lambda(D^-_\lambda)^d}{\log\lambda}\ \longrightarrow\
\max_{F\text{ proper},\,\dim F\ge1}\frac{\dim F}{d\,w(C_F)}
\qquad\text{almost surely}.
\tag{3}
\]
For every \(C^1\) convex body in any \(d\), and every convex body in \(d=2\) without smoothness,
\[
\frac{\lambda(D^-_\lambda)^d}{\log\lambda}\ \longrightarrow\
b_d^-:=\frac{d-1}{d\,w(H)}
\qquad\text{almost surely},
\tag{4}
\]
where \(H\) is any halfspace through zero. The right side in (4) is a lower bound for the almost-sure liminf for every convex body.

The normalized Hausdorff error \(\lambda d_H(K_\lambda,K)^d/\log\lambda\) therefore converges to the larger of the two constants whenever both limits are stated. One has \(w(H)>\kappa_d\): the ball with unit inward-normal center and radius 1 is in (2), and a center on the unit sphere with positive normal and nonzero tangential components contributes an open part outside that ball. Thus outward errors dominate in (4). In every dimension \(d\ge3\) there are polytopes where the **inward** error dominates. For a small angle \(\alpha>0\), take a triangular prism \(T_\alpha\times[0,1]^{d-2}\), using a triangle with a vertex angle \(\alpha\). Its corresponding \((d-2)\)-face has wedge-times-flat tangent cone of solid angle fraction \(\alpha/(2\pi)\); (2) lies in \(C_F\cap 2B\), so \(w(C_F)\le 2^d\kappa_d\alpha/(2\pi)\). Taking \(\alpha\) small makes (3) strictly larger than \(b_d^+\).

The halfspace constant can also be evaluated directly. Choose \(H=\{x_d\ge0\}\). For a unit normal \(u\) the support of the flower is \(|u+e_d|\), from maximizing \(x\cdot u+x_d\) over \(H\cap B(0,1)\). Writing \(u_d=2s-1\), this support describes a meridian of height \(2s^{3/2}\) and horizontal radius \(\sqrt{1-s}(1+2s)\). Hence \(w(H)=3\kappa_{d-1}\int_0^1\sqrt{s}(1-s)^{(d-1)/2}(1+2s)^{d-1}\,ds\), in particular \(3\pi/2\) in dimension two and \(44\pi/15\) in dimension three.

## 2. Deterministic voids and local sufficient events

Write \(D_K(x)=\operatorname{dist}(x,K^c)\), zero outside \(K\). For any \(y\in K\) and \(t>0\) the event \(\operatorname{dist}(y,K_\lambda)>t\) forces the absence of all inside nuclei from
\[
W_K(y,t)=\bigcup_{x\in\overline B(y,t)} B^\circ(x,D_K(x)).
\tag{5}
\]
Indeed an inside nucleus at distance strictly below \(D_K(x)\) from \(x\) beats every outside nucleus, so \(x\) would belong to \(K_\lambda\). This implication is valid with closed Voronoi cells and regardless of ties. Conversely define the compact swollen search region
\[
W^\gamma_K(y,t)=K\cap\bigcup_{x\in\overline B(y,t)}
        \overline B(x,D_K(x)+\gamma t).
\tag{6}
\]
If no inside nucleus belongs to (6), and every \(x\in\overline B(y,t)\) has an outside nucleus at distance strictly below \(D_K(x)+\gamma t\), then the whole closed ball misses \(K_\lambda\), so the directed error at \(y\) is strictly greater than \(t\).

For \(y\in\partial K\) and fixed \(0<\gamma<1\), the required outside condition can be forced by prescribing occupancy in at most \(N(d,\gamma)<\infty\) balls of radius \(\gamma t/20\), all in \(K^c\cap B(y,4t)\). Cover \(\overline B(y,t)\) by a \(\gamma t/10\)-net \(x_i\). Take a closest point \(z_i\in\overline{K^c}\) to \(x_i\), and displace it by \(\gamma t/10\) toward the exterior of a supporting halfspace (if \(z_i\notin K\), use the direction away from its metric projection onto \(K\)). The stated ball around the displaced point lies wholly outside. Its occupants are within \(D_K(x_i)+3\gamma t/20\) of \(x_i\). Since \(D_K\) is 1-Lipschitz, any covered \(x\) satisfies the required strictly stronger proximity. Each occupancy has failure probability \(e^{-\lambda\kappa_d(\gamma t/20)^d}\), tending to zero when \(\lambda t^d\to\infty\); no independence between these finitely many balls is needed. The exterior condition is independent of the inside void. Disjoint \(B(y,4t)\)'s give independent combined witnesses.

For clarity, \(\mathcal W(C)\) has the same volume as its open-ball version. The depth is the infimum of inward distances to all supporting hyperplanes of \(C\), hence concave on \(C\). Concavity makes (2) convex: interpolate two ball centers in \(C\cap\overline B\) and interpolate their radii from below. It is compact, contained in \(C\cap2B\), and has interior. Moreover if \(z\) has any closed-ball witness \(x\), then moving \(z\) and \(x\) toward a common strict point \(x_0\in\operatorname{int}C\cap B^\circ\) puts the interpolated \(z\) strictly within the new radius by the additional positive \(D_C(x_0)\) term. More precisely, for each fixed interpolation weight \(\varepsilon>0\), \((1-\varepsilon)\mathcal W(C)+\varepsilon x_0\) is a subset of the open-ball version, which proves equal volume. The swollen unit templates using (6) with \(K=C,y=0,t=1\) have measures \(w_\gamma(C)\downarrow w(C)\) as \(\gamma\downarrow0\): they are bounded decreasing compact sets and every limiting witness is in the zero-swelling closed template, by compactness of the centers. Centers outside \(C\) at zero radius add nothing to the intersection with \(C\). For \(y\in\partial K\), containment in any supporting halfspace at \(y\) implies \(|W^\gamma_K(y,t)|\le t^d w_\gamma(H)\).

## 3. Outward error, and inward lower bounds

We use two elementary covering facts. At small \(t\), a maximal \(\varepsilon t\)-separated set in \(\partial(K+tB)\), or in a strip of width \(A t\) around \(\partial K\), has size \(O_{K,A,\varepsilon}(t^{-(d-1)})\). Disjoint radius-\(\varepsilon t/2\) balls lie in a shell of volume \(O_{K,A,\varepsilon}(t)\). To see the shell estimate, center an inball of radius \(r>0\) at zero; for a body \(L\) containing it, \(L+uB\subset (1+u/r)L\) and \((1-u/r)L+uB\subset L\), by convexity. Apply this to \(K\) and \(K+tB\). Also there are at least \(c_K t^{-(d-1)}\) points of \(\partial K\) separated by \(Mt\) for any fixed \(M\): the \(Mt\)-balls of a maximal such set cover \(\partial K\), whose orthogonal projection contains the full projection of \(K\).

If \(D^+_\lambda>t\), the segment from an inside nucleus to its farther point in the same convex cell crosses \(\partial(K+tB)\) at a point \(z\) in that cell. At \(z\) the nearest nucleus has distance at least \(t\), so \(B^\circ(z,t)\) is empty. A deterministic \(\varepsilon t\)-net of \(\partial(K+tB)\) forces emptiness of a ball of radius \((1-\varepsilon)t\) at some net center. Hence the upper failure probability is at most
\[
O(t^{-(d-1)})\,e^{-\lambda\kappa_d(1-\varepsilon)^d t^d}.
\tag{7}
\]
For the lower bound choose \(c_Kt^{-(d-1)}\) boundary points \(p\) well separated relative to \(t\), and move each out by \(t\) along any supporting unit normal to a target \(z\) of exact distance \(t\) from \(K\). At each target require no exterior nucleus within \((1+\gamma)t\), and an inside nucleus strictly nearer. A ball of radius \(c_{K,\gamma} t\) is uniformly available for the latter, by homothetically shrinking a fixed inball toward \(p\) with ratio \(\gamma t/(4R)\), where \(R\) bounds the distance from any point of that inball to all points of \(K\). This small ball lies within \(\gamma t/4\) of \(p\). The latter occupancy has probability tending to one, and the former void probability is at least \(e^{-\lambda\kappa_d(1+\gamma)^d t^d}\). Both conditions localize in disjoint balls by taking the separation multiple large. A success gives \(D^+_\lambda\ge t\). Put \(t^d=c\log\lambda/\lambda\). The number exponent is \((d-1)/d\); the void exponent tends to \(c\kappa_d\) as \(\varepsilon,\gamma\downarrow0\). This proves the claimed upper and lower thresholds, with almost-sure details below.

For the universal inward lower bound use the separated boundary points themselves, with the sufficient event of §2. Inside emptiness costs at most \(e^{-\lambda t^d w_\gamma(H)}\) in the sense that this is a lower bound on witness probability before the independent outside condition of probability \(1-o(1)\). The number exponent is again \((d-1)/d\). For a specific proper polytope face of dimension \(k\ge1\), take instead \(c_Ft^{-k}\) separated sites in a fixed relative interior patch of the face. The local geometry for centers and balls in (6) exactly agrees with \(C_F\) for small \(t\), since all nonincident facets have uniform slack on that patch. The void part has probability \(e^{-\lambda t^d w_\gamma(C_F)}\). These independent trials give the lower bound \(k/(d\,w(C_F))\). There is no positive contribution with \(k=0\).

## 4. Inward upper bounds

All upper bounds use the 1-Lipschitz property of distance to the reconstruction. Fix \(A=3\). Points of depth \(D_K(y)>At\) cause a negligible error at any threshold \(c\) above the relevant proposed inward constant, by the following stronger separate estimate for deep points. If \(\operatorname{dist}(y,K_\lambda)>t\), the fact \(y\notin K_\lambda\) forces *all* nuclei absent from \(B^\circ(y,D_K(y))\). More generally choose \(A\) large enough for the positive \(c\) in question that \(\kappa_d(A-\varepsilon)^d c>1\) (use this larger \(A\) whenever needed). A deterministic \(\varepsilon t\)-net of the whole \(K\) with \(O(t^{-d})\) points, and the resulting empty radius-\((A-\varepsilon)t\) ball at a net center, give polynomially decaying probability. Hence it remains to use (5) at points in \(D_K\le At\), with radius \(t'=(1-\varepsilon)t\) when the net granularity is \(\varepsilon t\).

**Polytopes.** Use every facet inequality \(n_i\cdot x\le h_i\), with unit \(n_i\), and let \(I(y)=\{i:h_i-n_i\cdot y\le (A+2)t\}\). For a shallow point this is nonempty. For sufficiently small \(t\), the common face \(F_I=K\cap\bigcap_{i\in I}\{n_i\cdot x=h_i\}\) is nonempty. Moreover every point of the stratum \(I(y)=I\) lies within \(C_Kt\) of \(F_I\). To see both assertions, decompose \(y\) as a convex combination of vertices. Every vertex outside \(F_I\) contributes a fixed positive amount to the sum of the \(I\)-deficits, whose value at \(y\) is at most \(|I|(A+2)t\). Thus the total outside weight is \(O_K(t)\); after normalizing the inside weights one gets the claimed distance. If there are no inside vertices, the small total deficit is impossible. There are finitely many subsets \(I\), so constants are uniform. An \(\varepsilon t\)-separated covering net in the stratum, chosen with centers still in it, has size \(O(t^{-k})\), \(k=\dim F_I\), by packing into the \(O(t)\)-neighborhood of the fixed \(k\)-face.

For \(|x-y|\le t'\), inactive facets have deficit \(>(A+1)t\), and at least one active deficit is \(\le(A+1)t\); hence only the active deficits determine \(D_K(x)\) (take the positive part of their minimum). For \(x=y+v\), \(v\in C_{F_I}\), each active deficit is at least \(-n_i\cdot v\), and this is at least \(D_{C_{F_I}}(v)\). This remains true if some facets containing \(F_I\) are not in \(I\). It follows that \(W_K(y,t')\) contains the translated scaled open template of \(C_{F_I}\), of volume \(t'^d w(C_{F_I})\). Union bounds for stratum nets are therefore
\[
\sum_I O(t^{-\dim F_I})\exp\{-\lambda(1-\varepsilon)^d t^d w(C_{F_I})\}.
\]
At \(t^d=c\log\lambda/\lambda\) these decay polynomially whenever \(c\) is strictly above (3) and \(\varepsilon\) is small. This includes the zero-dimensional strata.

**\(C^1\) bodies, and all planar bodies.** At a shallow net center \(y\) call normals \(n\) active when \(h_K(n)-n\cdot y\le2t\). If none is active then \(D_K(y+v)\ge t\) throughout \(|v|\le t'\), enough for the halfspace template. Otherwise call the center good when the angular diameter of the active set is at most \(\alpha>0\). Comparing with any fixed active \(n_0\), all active deficits at \(y+v\) are \(\ge -n_0\cdot v-2\sin(\alpha/2)t\). Inactive ones are \(>t\). Hence for \(v\) in the unit-normal halfspace \(H_{0}=\{v:n_0\cdot v\le0\}\) with \(|v|\le t'\), \(D_K(y+v)\ge (D_{H_0}(v)-2\sin(\alpha/2)t)_+\). The union of the open balls from the halfspace template with radii decreased by \(2\sin(\alpha/2)t\) has volume \(t'^d(w(H)-o_\alpha(1))\), since their growing union as the decrease vanishes is the open template. Thus the usual \(O(t^{-(d-1)})\) shallow net bound gives a polynomially small error at \(c>b_d^-\), taking \(\varepsilon,\alpha\) sufficiently small.

For a \(C^1\) boundary, all centers are good for sufficiently small \(t\) at fixed \(\alpha\): otherwise compactness gives two distinct normals supporting \(K\) at the same limiting boundary point, contrary to uniqueness. In dimension two, the number of bad net centers is \(O_{K,\varepsilon,\alpha}(1)\) even without differentiability. Indeed choose for each such \(y\) two active normals \(n_1,n_2\) separated by angle \(\beta>\alpha\). The inball \(B(o,r)\) gives \(\langle y-o,n_i\rangle\ge r-2t\), so \(\beta\le\pi-c_K\). For each \(u\) in the middle third of the angular interval between \(n_1,n_2\), one has \(u=a_1n_1+a_2n_2\) with positive coefficients bounded above and away from zero uniformly in \(y\). Any support point \(q\) in direction \(u\) satisfies \(u\cdot(q-y)\ge0\) and \(n_i\cdot(q-y)\le2t\), so also \(n_i\cdot(q-y)\ge-C_{K,\alpha}t\). Uniform invertibility of the two-normal matrix yields \(|q-y|\le C_{K,\alpha}t\). For every fixed \(u\), all bad centers whose middle-third interval contains \(u\) therefore lie within \(C_{K,\alpha}t\) of any one support point of that \(u\); their \(\varepsilon t\)-separation bounds their multiplicity by a constant. Integrate over the circle, each interval having length at least \(\alpha/3\), to bound the number of bad centers. At every \(y\in K\), the flower still contains a ball of radius \(c_Kt\): take its center on the segment toward the fixed inball center at fraction \(t'/(2R)\), using the corresponding homothetic inball by convexity. Thus the \(O(1)\) bad centers have polynomially small failure probability at any fixed positive \(c\). This completes the upper bound in (4).

## 5. The almost-sure statement and the binomial analogue

All upper bounds apply uniformly on \([\lambda_j,\lambda_{j+1}]\), \(\lambda_j=\rho^j\), using \(t_j=(c\log\lambda_j/\lambda_j)^{1/d}\): every necessary void at any such time implies the same void at time \(\lambda_j\). With strict exponent gaps the displayed polynomial upper bounds are summable along this sequence. The first Borel–Cantelli lemma gives the normalized limsup at most \(\rho c\). For each lower bound at \(c\) strictly below the displayed constant, impose its occupancy conditions already at \(\lambda_j\), and its void condition until \(\lambda_{j+1}\). Occupancy tends to one as before. Thickenings and \(\rho>1\) can be chosen close enough to their limiting values (zero thickening, \(\rho=1\)) to keep the void exponent, multiplied by \(\rho\), strictly below the number exponent. The expected number of independent test successes is then bounded below by a positive power of \(\lambda_j\), so the probability of none is summable. The lower threshold holds at every time in each eventually successful interval. Since \(\lambda/\log\lambda\) is ultimately increasing, the normalized liminf is at least \(c\). Apply these arguments for countable thresholds approaching the constants, and \(\rho\downarrow1\) in the upper bound. This interpolation does not require the Voronoi reconstruction itself to be monotone.

The same assertions in a bounded window \(W\) containing a fixed neighborhood of \(K\) hold when only the nuclei in \(W\) generate the diagram: all witnesses and necessary-void balls above lie in that neighborhood for small \(t\). At the arrival times of the window Poisson process the ordered nuclei are i.i.d. uniform in \(W\), and the \(n\)-th arrival time is asymptotic to \(n/|W|\) almost surely. Thus the binomial normalization \(n(D_n^\pm)^d/\log n\) has the same constants multiplied by \(|W|\). This is an exact leading-term statement, not a second-order or Gumbel limit.
