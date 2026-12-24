# A sharp geodesic hitting bound and an almost-everywhere return criterion on Alexandrov surfaces

Research draft, not externally refereed. This is a companion to the nonsmooth Götz–Rybarski rigidity argument, not a second solution of the 1951 question.

**Theorem.** Let \(Y\) be a closed connected two-dimensional Alexandrov space with curvature bounded below and no boundary, and write \(A=\mathcal H^2(Y)\). Start a unit-speed geodesic \(\gamma_v\) with \(v\) distributed by normalized Liouville measure. If \(C\) is the image of a compact rectifiable path of length \(L\), then for each \(T>0\)
\[
 \mathbb E\,\#\{t\in(0,T):\gamma_v(t)\in C\}\ \le\ \frac{2TL}{\pi A}.
 \tag{1}
\]
The count is of distinct times, without a transversality restriction, and the constant is sharp. For a round projective plane and a projective line, equality holds at every \(T\).

**Return criterion.** Suppose \(Y\) is homeomorphic to \(\mathbb RP^2\), and let \(D=\operatorname{sys}(Y)\) be its shortest noncontractible loop length. If a set of Liouville probability at least \(\alpha>0\) of the initial directions traces a noncontractible loop starting at time zero and ending by time \(T\), then
\[
 \frac{2D^2}{\pi}\ \le\ A\ \le\ \frac{2TD}{\pi\alpha}.
 \tag{2}
\]
In particular, almost-everywhere noncontractible return in time \(D\) forces \(Y\) to be the round projective plane of systole \(D\). No condition on exceptional directions or smoothness is needed. With the metric in its singular conformal representation \(f^2g_0\), where \(g_0\) is the curvature-one round projective metric, one moreover has
\[
 \int_{\mathbb RP^2}(f-D/\pi)^2\,dA_0
 \ \le\ A-\frac{2D^2}{\pi}
 \ \le\ \frac{2D^2}{\pi}\left(\frac{T}{\alpha D}-1\right).
 \tag{3}
\]
Here (3) concerns the conformal length factor \(f\), not Gromov–Hausdorff distance or extrinsic shape.

## 1. Variation of the distance to a target

[Kapovitch–Lytchak–Petrunin, Theorems 1.6 and 1.8 and §3.6](https://arxiv.org/pdf/1705.04767#page=4) give the almost-everywhere geodesic flow on the unit tangent bundle, preserving \(d\Lambda=d\mathcal H^2(x)\,d\vartheta_x\), where \(\vartheta_x\) is angular measure of mass \(2\pi\) at regular \(x\). Thus the stationary probability is \(d\Lambda/(2\pi A)\). Every point interior to a locally minimizing geodesic in \(Y\) is regular: the space of directions at the point is a metric circle of length at most \(2\pi\), and contains the two directions of a short minimizing segment making angle \(\pi\).

For any nonempty compact \(C\), put \(r(x)=d(x,C)\). At \(x\notin C\) choose a nearest point \(a(x)\in C\) and one minimizing segment to it, of initial direction \(w(x)\) at regular \(x\). The choice can be made Borel: on constant-speed paths on \([0,1]\) with Lipschitz bound \(\operatorname{diam}Y\), the conditions of starting at \(x\), ending in \(C\), and being minimizing of length \(r(x)\) give a closed graph with nonempty compact fibers. A compact-valued Borel selector gives the paths. Pairing their initial directions with a flow direction is measurable, for example by taking the limit of comparison cosines along the chosen segment and a short piece of the flow trajectory.

At a differentiability time \(t\) of the Lipschitz real function \(r(\gamma_v(\cdot))\) with \(x=\gamma_v(t)\notin C\), the fixed-point distance to \(a(x)\) touches this function from above. The first variation inequality along the forward direction \(v_t\) gives its derivative at most \(-\cos\angle(v_t,w(x))\). Applying the same inequality to the backward direction \(-v_t\) gives the reverse bound; this uses the Euclidean tangent plane, established above. Hence the derivative equals \(-\cos\angle(v_t,w(x))\). This argument only uses the inequality for the **one** chosen minimizing segment (it also follows from the full first variation formula: [Alexander–Kapovitch–Petrunin, (8.42) and §6C](https://arxiv.org/pdf/1903.08539#page=103)). It does not assert spatial differentiability of \(r\) or require uniqueness of nearest points.

Write \(C_\varepsilon=\{x:r(x)<\varepsilon\}\). Clip the trajectory function at \(\varepsilon\), using that a Lipschitz real function has derivative zero almost everywhere on a fixed level. The absolute derivative on \(0<r<\varepsilon\) is \(|\cos\angle(v_t,w(x))|\), and it is zero almost everywhere off this set. Integrate in time and use flow invariance and \(\int_0^{2\pi}|\cos\vartheta|\,d\vartheta=4\). For any compact path image \(C\), of area zero, this proves
\[
 \mathbb E\,\operatorname{Var}_{[0,T]}\min(r(\gamma_v),\varepsilon)
   =\frac{4T}{2\pi A}\,\mathcal H^2(C_\varepsilon).
 \tag{4}
\]

## 2. Counting hits with a tube

A rectifiable path image has area zero. By stationarity and Fubini, almost every trajectory spends zero Lebesgue time in it and hence has no interval of hits. Fix a finite ordered list of \(m\) distinct interior hits on such a trajectory. Choose a strictly positive value of \(r(\gamma_v)\) between consecutive selected hits and before the first and after the last. For every sufficiently small \(\varepsilon\), the variation in (4) is at least \(2m\varepsilon\). This holds for arbitrary finite sublists, including on a trajectory with infinitely many hits. The counting functional is measurable: the event of having \(m\) hits in a fixed closed interior time subinterval with separations at least a fixed positive number is closed in the uniform path topology by compactness of the time tuples; a countable union removes the margins. Fatou's lemma then yields
\[
 \mathbb E N_C\ \le\ \frac{2T}{\pi A}
     \limsup_{\varepsilon\downarrow0}
       \frac{\mathcal H^2(C_\varepsilon)}{2\varepsilon}.
 \tag{5}
\]

If \(C\) is contained in an open \(a\)-bi-Lipschitz coordinate chart for some \(a>1\), its small tubes remain in the chart. Their coordinate images lie in the Euclidean \(a\varepsilon\)-tube about a path of length at most \(aL\). A planar rectifiable path of length \(l\) has \(r\)-tube area at most \(2rl+\pi r^2\): for an inscribed polygonal approximation, each segment's capsule overlaps the preceding endpoint disk, and uniform approximation gives the bound for the path. Distorting area back by at most \(a^2\) gives the right side of (5) at most \(2Ta^4L/(\pi A)\).

Near each regular point there are arbitrarily nearly isometric open strainer charts [Burago–Gromov–Perelman, §9.4](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf). For fixed \(a>1\), let \(O_a\) be their open union for distortion at most \(a\). Parametrize the target path by arc length on \([0,L]\). Its preimage of \(O_a\) is relatively open and can be covered by countably many closed subintervals with disjoint interiors, each mapping into one such chart. For example use maximal closed dyadic subintervals with images contained in a chart; every preimage point belongs to some sufficiently small one. Parametric endpoints are included, and the interval lengths sum to at most \(L\). Every interior-time hit is at a regular point and so is covered by the resulting subpaths. Sum their separate expectations from (5), then take \(a\downarrow1\). A path of length zero is dealt with by the one-point tube estimate at a regular point, or by the fact that an interior geodesic never hits a singular point. This proves (1) for paths that may even pass through singular points. On a curvature-one round projective plane, almost every unit-speed projective geodesic meets a given projective line precisely once in each period of length \(\pi\), with uniform phase by stationarity. Since \(L=\pi\) and \(A=2\pi\), this gives equality.

## 3. Return and conformal stability

For a compact metric projective plane as above, its oriented double cover has a lifted length metric. The minimum over points of the lifted distance to their deck partners is positive and attained. A corresponding minimizing segment projects to a loop \(C\) of length \(D\) realizing the systole. It is simple, since a self-intersection would give two shorter loops, one noncontractible, and it is locally minimizing also across the join: any sufficiently local shorter replacement in a topological disk would still be noncontractible. Any noncontractible loop meets \(C\) by the mod-two intersection form of the projective plane. A Liouville geodesic returning as a noncontractible loop by \(T\) therefore hits \(C\) at an interior time, except on the null set of bases on \(C\). From (1), \(\alpha\le 2TD/(\pi A)\), which is the upper bound of (2). This applies to returns of the position; return of the tangent direction need not be assumed.

For the remaining claims, the lower curvature bound makes \(Y\) a surface of bounded integral curvature and each cone angle is positive (no cusp). Use the [Reshetnyak–Huber representation, e.g. Troyanov, Theorems 7.3 and 7.6](https://arxiv.org/pdf/2201.03354#page=12) on the oriented double cover. Its deck isometry is anticonformal; by uniformization of the sphere the fixed-point-free anticonformal involution is conjugate to the antipodal involution. The smooth background therefore descends to \(g_0\) of curvature one, and the singular length factor \(f=e^u\) descends as well. The potential representative defines the singular distance by infima of \(\int_\gamma f\,ds_0\). The area identity \(d\mathcal H^2=f^2dA_0\) is the local subharmonic-metric area theorem [Fillastre, Theorem 6.21](https://arxiv.org/pdf/2012.10168#page=64). In particular \(f\in L^2(dA_0)\). The curvature formula gives a zero-mass Radon measure as the Laplacian of \(u\). Thus the lower bound and equality rigidity also follow from the singular Pu inequality [Katz–Sabourau, Corollary 2.2](https://arxiv.org/pdf/2103.02865#page=4).

For (3), sample a round projective line \(\ell\) with rotation-invariant probability. It is noncontractible. The singular distance definition, applied to every partition of the round line into arcs, gives \(D\le\operatorname{length}_Y(\ell)\le\int_\ell f\,ds_0\) whenever the last integral is finite. By rotational invariance and Tonelli this is finite almost surely and its mean is \(\pi(2\pi)^{-1}\int f\,dA_0\). Use the potential representative for defining the metric; modifying \(f\) on a round area-null set would not change the integral on almost every sampled line. Thus \(\int f\,dA_0\ge 2D\). With \(\mathcal H^2(Y)=\int f^2\,dA_0\) and \(A_0(\mathbb RP^2)=2\pi\), expansion of the square yields the first inequality of (3), and (2) gives the other. This is the classical Pu averaging mechanism, as in the smooth conformal variance bound of [Katz–Nowik (2020)](https://arxiv.org/abs/2007.14664) and the singular argument of Katz–Sabourau; the new coupling here is to the return bound (1). In the no-exactly-two Götz–Rybarski reduction the quotient has \(\alpha=1,\ T=D\), so the return criterion recovers its roundness step.