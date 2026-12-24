# The shared-axis body cannot multitile by any translation multiset

This strengthens the lattice obstruction for \(K\) in [the shared-axis construction](riesz-shared-axis.md). It uses only its explicit face geometry. It is separate from the simple-quasicrystal obstruction, which is not implied by the following argument.

Let \(e_i,f_j,g\) be the x,y,t directions there. Write \(T_v\) for translation of measures by v, so \(T_v\delta_0=\delta_v\). Suppose for a nonzero positive discrete counting measure \(\nu\) that
\[
 \mathbf 1_K*\nu=m
\]
almost everywhere, with \(0<m<\infty\). Such \(\nu\) is translation bounded: integrating over \(a+B+K\) for a fixed ball B gives \(|K|\nu(a+B)\le m|B+K|\). In particular its support is countable and all ensuing convolutions with compact face measures are locally finite. Denote by \(\sigma_H\) the relative volume measure of a polytope H in its affine hull.

For any facet F of K whose opposite is \(F-v\), the distributional gradient of this identity, separated according to unoriented facet directions, gives
\[
 (I-T_v)\sigma_F*\nu=0.                                              \tag{1}
\]
Indeed countably many translates of nonparallel hyperplanes are mutually singular as surface measures; the two terms in each direction have opposite outward normals. An overall translation of a zero identity is immaterial.

We use two kinds of mixed facets, for signs \(\sigma,\delta\in\{\pm1\}\):
\[
 \begin{array}{c|c|c}
 \text{supporting equality}&\text{facet type}&v\\ \hline
 t+\sigma x_1+\tau\delta y_1=1+\tau&O\times C&
 v_{\sigma,\delta}=\sigma e_1+\delta f_1+(1+\tau)g\\
 t+\sigma x_1=1+3\tau/4&O\times B&
 v_{\sigma,0}=\sigma e_1+(1+3\tau/2)g .
 \end{array}
\]
Here B is the transverse y-box \([-1/4,1/4]^3\). The product is embedded by the injective affine sum map. The first factor O has coordinates \(u=\sigma x_1-1/2,\ p=x_2,\ q=x_3\), with its own vertical component \(1/2-u\), and is given by
\[
 |u|+|p|\le1/2,\qquad |u|+|q|\le1/2 .
\]
The C factor has analogous coordinates \(u'=\delta y_1-1/2,\ p'=y_2,\ q'=y_3\), with vertical component \(\tau(1/2-u')\). In these primed coordinates it is O further restricted by \(|u'|\le1/4\) and \(|p'|+|q'|\le1/2\). Thus \(\sigma_F\) is, up to a positive constant, convolution of the two factor measures: the linear coordinate change has constant area Jacobian.

**The triangle-side extraction.** In (1) for either facet differentiate tangentially to the O factor, holding the other fixed. Isolate the two parallel triangles \(u+p=\pm1/2\) by orientation. This gives the signed difference of the two triangle measures convolved with the remaining factor and \((I-T_v)\nu\). The triangles are reflected in the center of O. In the first triangle \(0\le u\le1/2,\ p=1/2-u,\ |q|\le1/2-u\). Differentiate within its plane and isolate the side \(u=0\), whose direction is \(e_3\). The opposite triangle has one parallel side, with opposite outward conormal. The earlier minus sign therefore yields a **sum** of these two side measures. These sides both have length 1 and differ by \(w=e_2\). Up to translation and a nonzero scalar, the resulting identity is
\[
 (I-T_v)(I+T_w)\sigma_E*\sigma_{\mathrm{other}}*\nu=0,
 \qquad E=[-1/2,1/2]e_3 .                                           \tag{2}
\]

For the C factor in the first type repeat the two derivatives in its own coordinates. The triangle \(u'+p'=1/2\) has \(0\le u'\le1/4,\ p'=1/2-u',\ |q'|\le u'\). Its side \(u'=1/4\) is parallel to \(f_3\) and has length \(1/2\). Its displacement from the reflected side is
\[
 z_\delta=\tfrac12(\delta f_1+f_2-\tau g).
\]
As before the side measures add. Therefore
\[
 (I-T_{v_{\sigma,\delta}})(I+T_w)(I+T_{z_\delta})
            \sigma_E*\sigma_{E'}*\nu=0,\qquad E'=[-1/4,1/4]f_3.       \tag{3}
\]
Every separation above is made for the original countable set of translates and finitely many additional translates. The embedded tangent spaces of the two factors are in direct sum. Consequently, two different face directions in one factor stay different on adding the fixed tangent space of the other. At each derivative one can use a vector tangent to the factor being differentiated with a nonzero component normal to the desired subface inside that factor. The product coordinates ensure equal Jacobians for reflected terms, without assuming the two factor spaces are orthogonal.

**Common positive measure.** Set
\[
 \rho=(I+T_w)(I+T_{z_+})(I+T_{z_-})\nu,\qquad
 M=\sigma_E*\sigma_{E'}*\sigma_B*\rho.
\]
By (3), adding the missing positive factor and convolving by \(\sigma_B\), every \(v_{\sigma,\delta}\) is a period of M. By (2) for the box facet, adding both z factors and convolving by \(\sigma_{E'}\), every \(v_{\sigma,0}\) is also a period. In particular M has periods
\[
 v_{+,+}+v_{-,-}=2(1+\tau)g,\qquad
 v_{+,0}+v_{-,0}=2(1+3\tau/2)g .
\]
Their ratio is irrational for irrational \(\tau\). Thus, by continuity of translations against continuous compactly supported tests, M is invariant under every vertical translation. This is impossible: M is a nonzero positive locally finite measure with positive mass on a bounded subset of a single horizontal hyperplane, given by any atom of \(\rho\) convolved with the compact positive horizontal kernel in its definition. Countably many distinct bounded vertical shifts give disjoint copies of equal positive mass in a compact region. This contradiction proves the assertion. \(\square\)
