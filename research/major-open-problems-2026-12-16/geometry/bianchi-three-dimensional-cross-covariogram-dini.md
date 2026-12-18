# Cross-covariogram uniqueness in three dimensions with Dini curvature

Companion to the exact planar \(C^2_+\) theorem, 18 December 2026. Proof checked independently internally; not externally refereed. For \(X\subset\mathbb R^3\), assume that \(\partial X\) is \(C^2\) with positive Gauss curvature, and that its tangent graph second derivatives have a Dini modulus. Precisely, in inward graph charts of a fixed small radius about every support point, take a common modulus \(\omega\) of the second derivatives with \(\int_0^1\omega(r)\,dr/r<\infty\). This holds in particular for \(C^{2,\alpha}_+\) for every \(\alpha>0\).

**Theorem.** If \(H,K,H',K'\subset\mathbb R^3\) satisfy these assumptions and \(g_{H,K}=g_{H',K'}\), then \((H,K)\) is obtained from \((H',K')\) by a common translation, possibly followed by the simultaneous swap and point reflection \((H',K')\mapsto(-K',-H')\). No assertion for bare \(C^2_+\) or for arbitrary competitors is made.

This concerns the **cross-covariogram**, not the ordinary single-body problem: [Chen, hexagon:2611.00679v2, Corollary 1.2](https://hexagonmath.org/pdf/2611.00679v2) claims the full ordinary \(C^2_+\) theorem, even against arbitrary convex competitors. [Bianchi 2016, Theorem 6.3](https://arxiv.org/pdf/1312.7816#page=17) treats the sufficiently smooth **planar** cross case; the 2009 three-dimensional polytope theorem is ordinary covariogram uniqueness and a separate theorem for cone pairs, not this smooth bounded-pair theorem. Chen independently proves the width/ordered-curvature-ratio reconstruction used at the end below (its generality exceeds what we need); the new step here is recovering these data for unrelated factors of a common cross-covariogram in dimension three.

## 1. Dini cap asymptotic

Use the notation \(F_X(\zeta)=\int_Xe^{i\zeta\cdot x}\,dx\), \(a_X(u)=-h_X(-u)\), \(b_X(u)=h_X(u)\), \(w_X=b_X-a_X\). At an endpoint of a \(u\)-parallel height coordinate, write \(s\) for distance inward and \(\psi(r,\vartheta)\) for the inward height of the boundary graph in tangent polar coordinates. For sufficiently small uniform \(s>0\) the entire cap slice is in that graph (strict convexity and compactness), and its area is
\[
 A(s)=\tfrac12\int_{S^1}r(s,\vartheta)^2\,d\vartheta,\qquad
 \psi(r(s,\vartheta),\vartheta)=s.
\]
Positive curvature gives \(r\asymp \sqrt s\) and \(\psi_r\asymp r\), uniformly. Inverse differentiation gives
\[
 A'(s)=\int_{S^1}\frac r{\psi_r}\,d\vartheta,\qquad
 A''(s)=\int_{S^1}\frac{\psi_r-r\psi_{rr}}{\psi_r^3}\,d\vartheta.
\]
Since \(\psi_r(r)=\int_0^r\psi_{rr}(q)\,dq\), the numerator is \(O(r\omega(r))\). Consequently \(|A''(s)|\le C\omega(C\sqrt s)/s\), integrable at zero uniformly in the direction. Also \(A'(0+)=\int_{S^1}[\vartheta^{\mathsf T}\mathrm{II}\vartheta]^{-1}\,d\vartheta=2\pi/\sqrt{\det\mathrm{II}}\), where \(\mathrm{II}\) is the second fundamental form at the support point. The integral identity follows by polar area in \(\{y:y^{\mathsf T}\mathrm{II}y\le1\}\).

Away from endpoints the transverse positive-curvature slices have jointly continuous second height derivatives; one can take tangent-plane polar coordinates about the interior point on the straight chord between the two support points at the given height, and use implicit differentiation of the radial boundary. The distances to the endpoints are then uniformly positive on compact trimmed intervals. Thus after extension by zero outside \([a_X(u),b_X(u)]\), the interior second derivatives of the section area form a compact family in \(L^1(\mathbb R)\): continuous dependence on trimmed intervals, bounded support, and the uniform endpoint Dini integrals give \(L^1\) continuity. Multiplication by \(e^{-y t}\) for \(|y|\le M\) preserves compactness. The Riemann–Lebesgue lemma is uniform on this family. Two integrations by parts, using the endpoint area zero and the one-sided endpoint slopes \(c_-=A_-'(0+)\) and \(-c_+=-A_+'(0+)\), therefore give
\[
 z^2 F_X(zu)
 =-c_+(u)e^{iz b_X(u)}-c_-(u)e^{iz a_X(u)}+o(1),\qquad
 \Re z\to+\infty,\quad|\Im z|\le M, \tag{1}
\]
uniformly in \(u\). Here \(c_\pm=2\pi/\sqrt{\kappa_\pm}\), with \(\kappa_\pm\) the Gauss curvatures at normals \(\pm u\).

## 2. Cross-factor matching and reconstruction

Apply the simple-zero and factor-matching arguments in §§2–3 of the [planar manuscript](bianchi-planar-cross-covariogram-c2.md), now on the connected analytic sphere \(S^2\). Explicitly (1) gives disjoint simple radial zero branches, with all sufficiently rightward zeros in the fixed strip contained in their disks, and centers
\[
 \frac{2\pi m+\pi}{w_X(u)}
 +i\,\frac{\log(c_+(u)/c_-(u))}{w_X(u)} .
\]
The strip exclusion and locally constant index proofs are unchanged. In the real product the extreme frequencies are the sums of the two lower or the two upper supports, and the interior frequencies are the two mixed sums; the two interior coefficients are again of the same positive sign. This identifies the unordered widths pointwise. If the widths differ somewhere, the narrower target factor cannot contain two consecutive high branches of the wider source at that direction; infinitely many of the wider branches must match the wider target there and globally by analyticity of the product identity. If widths are equal everywhere, the analytic product identity and infinite pigeonhole match one source to one target. In either case the target index equals \(m\) at one direction and hence everywhere. It follows that two matched bodies have the same width function and the same ordered antipodal Gauss curvature ratio.

For clarity, the final dimension-three rigidity is Chen's width/ratio argument ([v2, Theorem 1.4 and §7](https://hexagonmath.org/pdf/2611.00679v2#page=24)), which uses [Han–Nadirashvili–Yuan, Theorem 1.1](https://arxiv.org/pdf/math/0201241). Here are the hypotheses directly. Let \(X,Y\) be the matched bodies, \(f=h_Y-h_X\), \(Q_\pm=Q_{h_X}(\pm u)\), where \(Q_h=D^2_Sh+hI\); tangent planes at antipodes are identified via the antipodal map. The inverse Gauss map gives \(h_X,h_Y\in C^2\) and uniformly positive radius matrices. Equal width makes \(f\) odd, so the changes in \(Q_\pm\) are respectively \(T=Q_f(u)\) and \(-T\). Equal determinant ratios (equivalent to the Gauss curvature ratios) give
\[
 \operatorname{tr}\left[\left(\int_0^1
       (Q_++tT)^{-1}+(Q_--tT)^{-1}\,dt\right)T\right]=0 .
\]
Both affine matrix paths interpolate uniformly positive endpoint matrices, so this is uniformly elliptic in the two tangent coordinates. Extend the coefficient by the identity in the radial direction. The degree-one homogeneous extension of \(f\) has radial Hessian zero and tangent Hessian \(T/|x|\); it solves that uniformly elliptic nondivergence equation in \(\mathbb R^3\setminus\{0\}\) and is locally \(W^{2,2}\) also at zero since \(1/|x|\) is locally square integrable in dimension three. Han–Nadirashvili–Yuan imply linearity, that is, a translation between the matched bodies. Substitute this translation into the entire product identity and cancel the matched factor, giving the opposite translation between the other factors. With the original convention \(A=H,\ B=-K\), these are exactly the claimed trivial associates.
