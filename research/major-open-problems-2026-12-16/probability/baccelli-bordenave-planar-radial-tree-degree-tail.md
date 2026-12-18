# Sharp degree tails in the planar radial Poisson spanning tree

Research companion, 18 December 2026. Let the planar radial spanning tree be formed on a unit-rate Poisson process and the inserted root \(0\), each other point taking its nearest neighbor of strictly smaller modulus as parent. For a second inserted point \(p\ne0\), let \(D(p)\) be its in-degree in this two-point Palm model. Then for every fixed \(\rho>0\),
\[
 \lim_{k\to\infty}\ \sup_{|p|\ge\rho}
 \left| -\frac1{k^2}\log P^{0,p}(D(p)\ge k)-\frac34\log2\right|=0 .
 \tag{1}
\]
In the ordinary radial tree with only \(0\) inserted, the maximum in-degree over all vertices in the disk of radius \(L\) consequently satisfies
\[
 M_{\rm rad}(L)\big/\sqrt{\log(L^2)}
       \longrightarrow \frac{2}{\sqrt{3\log2}}\qquad\text{almost surely}. \tag{2}
\]
The root's own distribution is excluded from (1). The published [Baccelli–Bordenave 2007, §2.3 Lemma 1](https://doi.org/10.1214/105051606000000826) gives unbounded supremum over all radial vertices but bounded root degree; their far-field convergence to the directed forest does not supply the uniform degree-tail or extreme statement. This extends the [sharp directed-forest note](baccelli-bordenave-planar-directed-forest-degree-tail.md) with an exact radial argument, not an assumption that an approximation remains valid at the rare-event scale.

## 1. The radial priority and the exceptional sectors

Write \(R=|p|\). Use local coordinates \((u,v)\) relative to \(p\), with \(v\) positive outward along \(p/R\), and put \(s=\sqrt{u^2+v^2}\). The radial order is exactly the order of
\[
 f=v+\frac{s^2}{2R};
\]
a child has \(f>0\). For two children with \(f_j<f_i\), \(j\) is an eligible parent of \(i\), so if their local direction angle is \(\theta\), then
\[
        s_j\ge 2\cos\theta\,s_i .\tag{3}
\]
This is the squared-distance comparison with parent \(p\), after dividing by \(s_j>0\).

The expected number of children of \(p\) whose distance from \(p\) exceeds \(L\) is bounded uniformly in \(p\) by \(C e^{-cL^2}\). Indeed for a candidate \(x\) with \(s=|x-p|\) and \(|x|>|p|\), the exclusion region is \(B(x,s)\cap B(0,|x|)\). Since \(s<2|x|\), this contains an open disc of radius \(s/4\) centered a distance \(s/2\) from \(x\) toward \(0\). Apply one-point Campbell integration to the resulting void bound \(e^{-c s^2}\); ignoring the additional eligibility constraint from the inserted origin only increases the bound. In the upper tail argument below take \(L=A k\) with \(A\) a fixed sufficiently large constant, so this exception decays on a strictly faster \(k^2\) scale than (1).

Fix small \(\tau>0\). Choose \(\eta>0\) sufficiently small depending on \(\tau\). Among children with \(s\le\eta R\), any negative \(v\) has \(|v|\le \eta s/2\) since \(f>0\), and hence \(|v|\le\tau|u|\). Every nontangential child in this range therefore has \(v>\tau|u|\), and its outward direction cosine \(v/s\) is at least \(\sigma=\tau/\sqrt{1+\tau^2}\). Partition these directions into finitely many sufficiently narrow cones. In one cone, if \(j\) is ahead of \(i\) in the sense \(f_j<f_i\), then (3), together with the closeness of their direction cosines \(c_i=v_i/s_i,c_j=v_j/s_j\), instead gives
\[
 f_j\ge c_js_j\ge 2c_j\cos\theta\,s_i>(c_i+\eta/2)s_i\ge f_i.
\]
The strict middle inequality is uniform over \(c_i,c_j\ge\sigma\) for sufficiently small cone angle and \(\eta\). There can be at most one such child per cone.

The children at local distances \(\eta R<s\le L\) number \(O_\tau(1+\log(1+L/(\eta\rho)))\): partition all directions into fixed cones of angle \(<\pi/3\); the radial lengths in each cone grow geometrically in decreasing \(f\)-order by (3). Thus if there are \(k\) children and none farther than \(L=A k\), all but \(O_{\tau,\rho}(\log(k+1))\) are in the near-region tangent cones \(|v|\le\tau|u|\).

## 2. Uniform upper \(k^2\) bound

Order the tangential children on one horizontal side by decreasing \(f\), and let \(h_i=|u_i|\). For each pair in that order its direction angle is at most \(2\arctan\tau\). By (3),
\[
 h_j\ge q_\tau h_i,\qquad
 q_\tau=\frac{2(1-\tau^2)}{(1+\tau^2)^{3/2}}\longrightarrow2\quad(\tau\downarrow0).
\]
For a group of \(m\) children with \(s\le\min(L,\eta R)\), \(h_i\le Lq_\tau^{-(m-i)}\). Moreover \(0<f_1\le C_\tau h_1\), by the tangent and near-region constraints, so every \(f_i\le C_\tau Lq_\tau^{-(m-1)}\). The change of variables \((u,v)\mapsto(u,f)\) has Jacobian \(1+v/R\) bounded away from zero in this region and is one-to-one there. The volume of the ordered group is consequently bounded by
\[
 (C_\tau' L^2)^m q_\tau^{-3m(m-1)/2}.
\]
Apply Mecke to subsets of \(K=k-O_{\tau,\rho}(\log(k+1))\) tangent children, where the constant is chosen to exceed the deterministic number of exceptions, omitting any further void condition. As in the directed proof, the two sign choices and respective orderings cancel the unordered factorial for each split \(m,K-m\). Using \(m^2+(K-m)^2\ge K^2/2\), \(L=A k\) and the outlier-radius bound gives
\[
 \log P^{0,p}(D(p)\ge k)\le
   -\frac34(\log q_\tau)k^2+O_{\tau,\rho}(k\log(k+1)),
\]
uniformly for \(R\ge\rho\). Send \(\tau\downarrow0\).

## 3. Curved compatible boxes for the uniform Palm lower bound

Fix \(q>2\). Place the same balanced geometric lateral boxes as in the directed lower bound, with largest nominal lateral displacement a fixed small multiple \(c_1\rho\) and ratio \(q\) between successive nominal displacements on either side. Let \(h_*\) be the smallest nominal lateral displacement. Now specify their decreasing depth intervals in the variable **\(f\)**, not in \(v\): place disjoint decreasing subintervals of widths comparable to \(c_2 h_*/m_\pm\) in \((0,c_2 h_*)\) for the two group sizes \(m_\pm\). For each rectangle use the near branch
\[
 v=-R+\sqrt{R^2+2Rf-u^2},\qquad
 |v|\le2f+u^2/R .
\]
The square root is positive for sufficiently small \(c_1,c_2\). The area Jacobian is bounded above and below uniformly for \(R\ge\rho\), and every chosen point has \(|v|\le C(c_1+c_2)|u|\). The strict lateral ratios on one side may be made \(>2+\epsilon_q\) by the choice of narrow horizontal widths. With \(c_1,c_2\) sufficiently small depending on their margin, squared-distance comparison is strict in the radial order \(f\): for same-side \(j\) ahead of \(i\), \(h_j(h_j-2h_i)\) dominates \(v_j(2v_i-v_j)\); for opposite sides the displacement dot products are negative. All \(f\)'s are positive and the inward origin itself is farther away from these points than \(p\) by the choice of \(c_1,c_2\). Requiring one point in each curved box and no other Poisson points in a fixed square around \(p\) containing all their candidate exclusion discs forces all \(k\) children.

The box areas have the same lower product, up to constants to the \(k\)-th power, as in the directed proof. Their log-probability is therefore at least \(-\frac34(\log q) k^2-O_{q,\rho}(k\log(k+1))\) uniformly for \(R\ge\rho\). Send \(q\downarrow2\) to finish (1).

## 4. Separately: the maximum in the ordinary radial tree

For (2), Mecke on the vertices outside a fixed disk, followed by the uniform upper (1), gives the same dyadic upper estimate as in the directed proof. The inside disk contributes only finitely many vertices and an almost surely finite maximum: the expected number of all their incident child edges is finite by the void bound of §1 and Campbell integration (the root separately satisfies the same bound, or use its known deterministic bound). Hence no uncontrolled inner annuli contribute.

For the lower bound use a constant times \(L^2\) disjoint fixed squares with centers \(p_0\) at radial distances between \(L/2\) and \(L-10\). In each square use the geometry above with \(\rho=1\) and priority chart centered at the deterministic \(p_0\). Require exactly one extra point in a root box of horizontal width at most \(c_3h_*\) and vertical coordinates between \(-c_3 h_*\) and \(-c_3 h_*/2\) in that chart, with \(c_3>0\) sufficiently small. This root has negative priority relative to \(p_0\), so is inward of all the children. The radial ordering of the children was specified in the chart of \(p_0\), which gives their exact mutual order about \(0\) independently of where the root falls. Euclidean displacement comparisons relative to the actual root preserve the same strict margins, since the lateral perturbation is at most \(O(c_3 h_*)\) and \(|v|\le C(c_1+c_2+c_3)|u|\) remains true. All relevant void discs stay inside the fixed square, so this event is independent between squares and works in the whole radial tree. The root box adds only \(O(k)\) to the negative log of its probability. The directed-note dyadic lower bound now applies with \(k=\lfloor(1-\epsilon)\sqrt{\log(L^2)/((3/4)\log2)}\rfloor\) and \(q\) close enough to 2. Borel–Cantelli and monotonic interpolation prove (2).
