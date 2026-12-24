# Radial cap saddle for the independent-probe correction

Extracted from [the archived source](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/alishahi-sharifitabar-yao-voronoi-volume-functional-clt.md); only §2 was audited for S1040. Other claims in the archived manuscript are not admitted under this review. Not a separate contribution.

### 2. A single cap saddle for the linear projection

For compact \(q\)-subintervals of \((0,1)\), spherical slice integration gives, uniformly,
\[
 G_d(q)=\frac{(1-q^2)^{(d-1)/2}}{q\sqrt{2\pi d}}\,(1+O(d^{-1})).
 \tag{5}
\]
Indeed the density constant is \(\Gamma(d/2)/[\sqrt\pi\Gamma((d-1)/2)]\); integrate \((1-t^2)^{(d-3)/2}\) by parts using \(-[(1-t^2)^{(d-1)/2}]'=(d-1)t(1-t^2)^{(d-3)/2}\). This also gives its leading factor as an upper bound up to the density Stirling factor for all \(0<q<1\). In radial variable \(q=|z|v_d^{1/d}/2\) one has \(dz=d\,2^d q^{d-1}dq\) after integrating out angles. For fixed \(p=2,3\) the exponent in \(\int h_{d,1}^p\) is
\(\Phi_p(q)=\log(2q)+\frac p2\log(1-q^2)\), uniquely maximized at \(q_p=(p+1)^{-1/2}\). Small \(q\le q_0\) cost at most \((2q_0)^d\), using \(G_d\le1\) and choosing \(q_0\) small. On \(q\ge q_0\) the integration-by-parts upper bound has exponential factor \(e^{(d-1)\Phi_p(q)}\) and only the bounded factor \(q^{-p}\) and polynomial \(d\)-factor. Thus outside any fixed neighborhood of \(q_p\) the contribution is exponentially negligible. In particular
\[
 J_d\sim \frac{3\sqrt6}{4\sqrt\pi}\,d^{-1/2}\left(\frac4{3\sqrt3}\right)^d,\qquad
 \frac{\int h_{d,1}^3\,dz}{J_d^{3/2}}\le C e^{-c d}.
 \tag{6}
\]
For the constant, \(\Phi_2''(q_2)=-9\) and the amplitude in (5) after radial integration is \(1/[2\pi q^3(1-q^2)]\). For the second estimate, the \(p=3\) exponential base \((3/4)^{3/2}\) is strictly smaller than \([4/(3\sqrt3)]^{3/2}\).

For every fixed \(s>0\), on compact \(q\)-intervals in \((0,1)\), the ratio \(G_d(qs^{-1/d})/G_d(q)\) tends uniformly to \(s^{q^2/(1-q^2)}\), by (5) and the first-order logarithmic expansion. In the probability weighting \(h_{d,1}^2\,dz/J_d\), \(q\to q_2\), so that ratio tends to \(\sqrt{s}\). In comparing squared norms, both kernels have negligible mass off any fixed neighborhood of \(q_2\), since for \(h_{d,s}\) the change of radial variable is \(qs^{-1/d}\to q\) and the total squared norm rescales exactly by \(s\). Hence
\[
 \frac{\|h_{d,s}-\sqrt{s}\,h_{d,1}\|_{L^2(dz)}}{\sqrt{J_d}}\to0,
 \qquad
 \frac{\|h_{d,s}-\sqrt{s}\,h_{d,1}\|_{L^2(dz)}}{\sqrt{J_d}}\le2\sqrt s. \tag{7}
\]
This comparison explains the rank-one limit despite the different radii and values of \(k\).

