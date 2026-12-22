# Directional projection-volume bounds: a counterexample to Saroglou's max and a sharp replacement

Research draft, 19 December 2026. Ordinary, not polar, projection bodies. For a convex body \(K=-K\subset\mathbb R^d\), \(d\ge3\), write \(P_d(K)=|\Pi K|/|K|^{d-1}\), \(h=h_K(u)\) for \(u\in S^{d-1}\), and \(A_u(t)=|K\cap(tu+u^\perp)|_{d-1}\). Put \(\kappa_j=|B_2^j|\) and
\[
 Q_u(K)=\frac{h_{\Pi^2K}(u)}{h_K(u)|K|^{d-2}},\qquad m(K)=\min_u Q_u(K),\qquad
 \Phi_u(K)=\frac{\kappa_{d-2}^{d-1}\kappa_{d-1}^{3-d}
       \left(\int_{-h}^{h} A_u(t)^{(d-2)/(d-1)}\,dt\right)^{d-1}}
      {h\,|K|^{d-2}}.
\]
[Saroglou, *On the shape of a convex body with respect to its second projection body*, Adv. Appl. Math. **67** (2015), 55–74](https://www.sciencedirect.com/science/article/pii/S0196885815000354), [arXiv v2 pp. 4–5](https://arxiv.org/pdf/1409.4347v2#page=5), Conjecture 1.7 asserts \(m(K)\ge\max_u\Phi_u(K)\), and Theorem 1.5 asserts \(P_3(K)\ge\max_u\Phi_u(K)\) for symmetric bodies. Both fail: in every dimension \(d\ge3\), smooth positively curved centrally symmetric bodies of revolution arbitrarily close to the ball have
\[
 m(K)\ \le\ P_d(K)\ <\ \Phi_{e_d}(K)\ \le\ \max_u\Phi_u(K).
\]
We give the sharp fixed-direction inequality in terms of the lower-dimensional projection-volume minimum, and characterize the equality cases of its uniform direction lower bound. In particular the \(d=3\) bound \(Q_u(K)\ge6\) in Saroglou's Theorem 1.4 is correct, but the stated circular-base equality restriction is not: **any** symmetric planar base works.

## 1. A smooth counterexample to both maxima

Let the sections at height \(t\), \(-1\le t\le1\), be centered \((d-1)\)-balls of radii \(r_\epsilon(t)=\sqrt{1-t^2}(1+\epsilon t^2)\). The resulting \(K_\epsilon\) is even and is the sublevel at 1 of
\[
 F_\epsilon(x',t)=|x'|^2/(1+\epsilon t^2)^2+t^2.
\]
For \(|\epsilon|\) small it lies in a fixed ball of radius 2 there, the Hessian is uniformly positive on that ball, and the gradient does not vanish at level 1 by the implicit function theorem and compactness (at \(\epsilon=0\) it is radial). Thus \(K_\epsilon\) is smooth with positive curvature, and its support function is smooth jointly in \((u,\epsilon)\) by the invertible Gauss map. Its axial height is 1.

Write \(I_j(\epsilon)=\int_{-1}^1r_\epsilon(t)^j\,dt\). For any direction \(v\perp e_d\), projection along \(v\) preserves the height, and its sections have radii \(r_\epsilon(t)\) in dimension \(d-2\). Hence \(h_{\Pi K_\epsilon}(v)=\kappa_{d-2} I_{d-2}(\epsilon)\). Therefore the projection of \(\Pi K_\epsilon\) onto \(e_d^\perp\) is a ball of that radius and
\[
 Q_{e_d}(K_\epsilon)
 = \Phi_{e_d}(K_\epsilon)
 =\kappa_{d-2}^{d-1}\kappa_{d-1}^{3-d}
       I_{d-2}(\epsilon)^{d-1}/I_{d-1}(\epsilon)^{d-2}.
\]
The beta integral gives \(I'_j(0)/I_j(0)=j/(j+3)\). Consequently
\[
 \left.\frac{d}{d\epsilon}\right|_0\log\Phi_{e_d}(K_\epsilon)
   =(d-1)(d-2)\left(\frac1{d+1}-\frac1{d+2}\right)>0. \tag{1}
\]

In contrast, \(P_d\) is stationary at the ball. Here is a derivation to avoid any appeal to a global minimization theorem. If \(h_{K_\epsilon}=1+\epsilon f+O(\epsilon^2)\) in \(C^2\), the spherical area-density variation at 0 is \(s'=\Delta_{\mathbb S^{d-1}}f+(d-1)f\), and \(|K_\epsilon|'=\int f\,d\sigma\). In Cauchy's projection formula \(h_{\Pi K}(v)=\frac12\int |v\cdot w|\,dS_K(w)\), integration over \(v\) of the derivative is \(\kappa_{d-1}\int s'\,d\sigma\) since the integral of the hemispherical normal component is \(\kappa_{d-1}\). The cosine convolution yields a differentiable support perturbation in \(C^2\) here: derivatives may be moved to the smooth area density by locally rotating \(v\). As \(\Pi B_d=\kappa_{d-1}B_d\), the numerator's logarithmic derivative is \((d-1)\int f\,d\sigma/\kappa_d\), canceled by the denominator's. Thus \(P_d(K_\epsilon)=P_d(B_d)+o(\epsilon)\). At \(\epsilon=0\), \(\Phi_{e_d}=P_d(B_d)\), so (1) gives the strict inequality for all sufficiently small positive \(\epsilon\).

Finally Cauchy's formula and Fubini give \(\int h_{\Pi^2K}\,dS_K=\int h_{\Pi K}\,dS_{\Pi K}=d|\Pi K|\). Thus \(P_d(K)\) is the average of \(Q_u(K)\) with probability density \(h_K(u)/(d|K|)\) against \(dS_K(u)\), in particular \(m(K)\le P_d(K)\). The negative result is therefore not repaired by replacing \(m\) with \(P\) while retaining the maximum. It does not bear on Petty's minimum conjecture.

## 2. A sharp directional replacement

For \(j\ge2\) let \(p_j=\inf\{P_j(L):L\subset\mathbb R^j\text{ is a convex body}\}\). The infimum is attained after affine normalization and compactness, and a symmetric minimizer exists: the same Fubini identity and Minkowski's first inequality give \(|\Pi L|\ge|\Pi^2L|^{1/j}|L|^{(j-1)/j}\), which implies \(P_j(\Pi L)\le P_j(L)\).

View the sections \(K_t=(K-tu)\cap u^\perp\) in their common space. For each \(v\in u^\perp\) projection along \(v\) preserves \(t\) and its full projected sections are exactly the projections of \(K_t\). By Fubini on support functions this proves the Minkowski integral identity
\[
 \operatorname{proj}_{u^\perp}\Pi_d K
   = \int_{-h}^h \Pi_{d-1}K_t\, dt.
\]
Volumes of sections and their projection bodies vary continuously on the interior height interval; this follows by interpolating between any section and sections to either side and then using compactness. One-sided endpoint limits similarly follow by interpolating any endpoint section with an interior point. Thus one may apply Brunn–Minkowski to finite sums and take Riemann limits (the endpoints themselves do not affect the integral). The result is
\[
 h_{\Pi_d^2 K}(u)^{1/(d-1)}
 \ \ge\ p_{d-1}^{1/(d-1)} \int_{-h}^h A_u(t)^{(d-2)/(d-1)}\,dt. \tag{2}
\]
The coefficient is sharp for symmetric \(K\) as well, by taking a straight cylinder over a symmetric minimizing \((d-1)\)-body and taking \(u\) along the cylinder. Equivalently, the best fixed-direction constant in the inequality for \(Q_u\) is exactly the lower-dimensional Petty minimum. With the ball value \(p_{d-1}=\kappa_{d-2}^{d-1}\kappa_{d-1}^{3-d}\) this proves \(Q_u\ge\Phi_u\) itself, hence \(m\ge\min_u\Phi_u\). In \(d=3\) this is unconditional and elementary: \(\Pi_2L\) is a quarter-turn of \(L-L\), so \(p_2=4\) by planar Brunn–Minkowski, with equality precisely for centrally symmetric planar bodies up to translation. In higher dimensions the explicit ball value uses the corresponding known/claimed dimensionwise Petty minimum, not a proof of that minimum here.

There is an exact uniform consequence, with equality classification, even in the abstract \(p_{d-1}\) form:
\[
 Q_u(K)\ \ge\ \frac{2d^{d-2}}{(d-1)^{d-1}}p_{d-1}. \tag{3}
\]
Equality holds exactly for symmetric double cones with axis of heights \(u\) (the two tips may be oblique to the central plane) over a symmetric minimizing \((d-1)\)-body in \(u^\perp\). To prove this, let \(g(t)=A_u(t)^{1/(d-1)}\); it is even and concave by Brunn–Minkowski on slices, hence nonincreasing on \([0,h]\). Write \(p=d-2\ge1\). Choose \(g_*(t)=c(1-t/h)\) on that interval with \(\int g_*^p=\int g^p\). Unless \(g=g_*\), the sign of \(g-g_*\) changes from negative to positive at one cut (its nonnegative set is an interval containing \(h\) by concavity and \(g(h)\ge0\), and both signs must occur by equal integrals). The divided ratio
\[
 D(x,y)=\frac{x^{p+1}-y^{p+1}}{x^p-y^p}
\]
with its continuous diagonal values is increasing in each argument: it is \((p+1)/p\) times the mean of \(t\) under \(t^{p-1}\,dt\) between \(x\) and \(y\). Thus \(D(g(t),g_*(t))\) is strictly decreasing before \(h\) (one coordinate decreases strictly). Multiplying \(g^p-g_*^p\) by this ratio, and subtracting the ratio at the sign-change cut using equal integrals, proves \(\int g^{p+1}\le\int g_*^{p+1}\), strictly unless identical. Substituting the tent integrals in (2) gives (3).

If equality holds then \(g(t)=c(1-|t|/h)\). For any top endpoint point \(a\in K\) with \(\langle a,u\rangle=h\), the positive slice at height \(t\) contains \((1-t/h)K_0+(t/h)a\) and their areas are equal. The compact convex sets coincide, and varying \(a\) shows the top face is a singleton. Symmetry gives the negative cone. Conversely, for such a cone all its slice projection bodies are scaled copies of \(\Pi_{d-1}K_0\) and (2) can be calculated exactly: \(Q_u\) is the right side of (3) with \(P_{d-1}(K_0)\) in place of \(p_{d-1}\). This proves the claimed equality characterization. In dimension three the ordinary octahedron over a square exhibits \(Q_u=6\) but no circular-base double-cone description along this \(u\), refuting the published equality restriction even up to affine maps.

## 3. Scope and source distinctions

In Saroglou 2015, Proposition 2.2(i) proves \(P\ge m\), and Corollary 5.5 proves the legitimate fixed-direction estimate in dimension three. The line deriving Theorem 1.5 from those two assertions does not justify a maximum: a directional lower bound on \(Q_u\) does not give the same lower bound for its average at every individual \(u\). The example above shows this is not just a missing proof.

[Chen–Feng–Li–Xi–Xu, *Petty's Conjectured Projection Inequality in Dimension Three*, 2026, pp. 2–5](https://archive.ymsc.tsinghua.edu.cn/pacm_download/741/12780-pettyinequality.pdf#page=2) instead uses \(M(K)=\max_u Q_u(K)\) and the class-level minimization identity \(\min P=\min M\). This is compatible with the counterexample. Their sharp estimate for a direction of minimum support also treats the separate ellipsoid minimization of the maximal section functional (Saroglou's published Conjecture 1.6); no new claim about that minimization is made here. [Mielke–Sulz, arXiv:2609.13517](https://arxiv.org/html/2609.13517v1) proves the distinct Petty minimum for bodies of revolution and cites Saroglou's older nonsharp bound. [The September 2026 all-dimensional Petty manuscript](https://github.com/openai/math/tree/main/preprints/Pettys-projection-volume-conjecture-in-dimensions-at-least-four-September-24-2026) and the Chen et al. dimension-three paper are sources for the asserted ball constant in the optional higher-dimensional form of (2)–(3); the negative results and the exact theorem in terms of \(p_{d-1}\) use neither. No matching published correction to the max inequalities or the equality classification was located in the checked sources.