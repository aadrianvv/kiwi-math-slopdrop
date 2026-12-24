# Conditioned Poisson–Voronoi cells: the perimeter-variance question and all-dimensional limits

Research companion, 19 December 2026. This is an application of the companion proof [Exact covariance and joint Gaussian limits for circumscribed random polytopes](fodor-hug-ziebarth-bako-szabo-circumscribed-joint-variance-clt.md), not a second result about generic cuts.

[Calka–Demichel–Enriquez, Ann. H. Lebesgue 4 (2021), 711–757, §6.2, pp. 751–752](https://ahl.centre-mersenne.org/item/10.5802/ahl.86.pdf#page=40) explicitly leave the smooth planar defect-perimeter variance open and identify extending their variance calculation beyond the plane as a separate obstacle. [Their 2016 preprint, Questions 2–3](https://arxiv.org/pdf/1612.03029#page=2) distinguishes a prescribed Palm nucleus from the unbiased event that some cell contains the given body. Their planar expectations, planar fixed-nucleus area and vertex-number variance limits, and planar nucleus central limit theorem (preprint Proposition 5.1) are prior. Here the exact perimeter variance, volume/mean-width joint CLT and all-dimensional limits hold in both models, including a joint independent limit for the unbiased nucleus. We obtain the first-order facet-count expectation but do not claim new facet-number fluctuations or the polygonal/zero-curvature case.

## 1. Statement

Let \(\Pi_\lambda\) be stationary Poisson of intensity \(\lambda\) in \(\mathbb R^d\), \(d\ge2\). The deterministic compact convex body \(K\) has nonempty interior, a uniform interior rolling ball and a uniform containing tangent ball at every boundary point (in particular \(C^2_+\) is sufficient). Write \(C_{\lambda,z}\) for the cell of a prescribed nucleus \(z\in\operatorname{int}K\) after inserting \(z\) and conditioning the cell to contain \(K\). In the second model condition the original process on \(E_\lambda=\{\text{some cell contains }K\}\) and write \(\widehat C_\lambda,\widehat z_\lambda\) for its cell and nucleus. That cell is unique because \(K\) has interior.

Put \(\gamma=(d+3)/(d+1)\), \(\nu(p)\) the outer normal, \(\kappa(p)\) Gaussian curvature at its almost-everywhere defined points and \(dS(p)\) surface area. The volume and mean-width defects are \(D_1(C)=|C|-|K|\) and \(D_2(C)=W(C)-W(K)\), and let \(w_1=1,\ w_2(p)=2\kappa(p)/|S^{d-1}|\). In dimension two \(U(C)-U(K)=\pi D_2(C)\) for perimeter \(U\). Write
\[
 b_z(p)=2^d[h_K(\nu(p))-z\cdot\nu(p)]^{d-1},\qquad
 \Sigma_{ij}(z)=\Gamma_{ij}\int_{\partial K} w_i w_j\,b_z^{-\gamma}
                                \kappa^{-(d+2)/(d+1)}\,dS .
\]
Here \(\Gamma\) is the same universal covariance matrix of paraboloid ray and support fields as in the companion circumscribed theorem, with positive diagonal. For fixed \(z\), \(\lambda^\gamma\operatorname{Cov}(D_i,D_j)\to\Sigma_{ij}(z)\), and \(\lambda^{\gamma/2}(D-\mathbb E D)\) converges to the Gaussian with this covariance. Thus the exact planar perimeter-variance limit is \(\pi^2\Sigma_{22}(z)>0\). The same statement with \(z\) replaced by \(z_*\) holds for the unbiased cell. Moreover, conditional on \(E_\lambda\),
\[
 \left(\sqrt\lambda(\widehat z_\lambda-z_*),
       \lambda^{\gamma/2}(D(\widehat C_\lambda)-\mathbb E D(\widehat C_\lambda))\right)
 \ \Longrightarrow\ N(0,H_*^{-1})\ \otimes\ N(0,\Sigma(z_*)),             \tag{1}
\]
where the expectation is conditional, and
\[
 \begin{split}
 F(z)&=\frac{2^d}{d}\int_{S^{d-1}}(h_K(u)-z\cdot u)_+^d\,d\sigma(u),\\
 z_*&=\operatorname*{argmin}_{z\in\mathbb R^d} F(z)\in\operatorname{int}K,\\
 H_*&=2^d(d-1)\int_{S^{d-1}}(h_K(u)-z_*\cdot u)^{d-2}uu^T\,d\sigma(u).
 \end{split}
\]
The two stated conditional-nucleus laws have first-order expectations
\[
 \lambda^{2/(d+1)}\mathbb E D_i(C_{\lambda,z})
       \longrightarrow m_i\int_{\partial K}
                w_i(b_z\sqrt\kappa)^{-2/(d+1)}\,dS,\qquad
 \lambda^{-(d-1)/(d+1)}\mathbb E f_{d-1}(C_{\lambda,z})
       \longrightarrow m_2\int_{\partial K}
                b_z^{(d-1)/(d+1)}\kappa^{d/(d+1)}\,dS,                 \tag{2}
\]
and (2) also holds for \(\widehat C_\lambda\) at \(z=z_*\). The constants \(m_1=\mathbb E A(0)\), \(m_2=\mathbb E B(0)\) are from the same unit paraboloid fields (\(A\) ray, \(B\) support); for example \(P(A(0)>t)=\exp[-2^{(d+1)/2}|B^{d-1}|t^{(d+1)/2}/(d+1)]\). The exact Crofton-cell counterpart with stationary hyperplanes and positive continuous direction density is obtained by replacing \(b_z(p)\) by the density of cuts, constant in their offset; there is no nucleus mixing in that model. Spatial Gaussian statements for bounded volume/support anchor tests also transfer, with the same weights \(w_i\).

## 2. Exact cut identity, clipping and the means

For a competing nucleus \(z+\rho u\), \(\rho>0\), the cut of its bisector on the cell of \(z\) is \(x\cdot u\le z\cdot u+\rho/2\). The set of forbidden competing nuclei, when the cell must contain \(K\), is thus the radial set \(0<\rho<2(h_K(u)-z\cdot u)_+\) about \(z\), of volume \(F(z)\). This is twice the Voronoi flower in the source's planar convention. Conditioning the PPP to avoid it leaves the independent PPP in its complement. If \(z\in\operatorname{int}K\), write \(s=\rho/2-(h_K(u)-z\cdot u)\); the cut density is exactly
\[
 2^d\big(h_K(u)-z\cdot u+s\big)^{d-1}\,d\sigma(u)\,ds,\qquad s\ge0 .
\]
Apply the circumscribed theorem after discarding offsets so large that they cannot affect a fixed clipping body \(Q\); its Poisson level \(n\) then equals \(\lambda\) times the total retained base intensity, and normalizing the mark law by that intensity cancels it in the displayed constants. The clipping can be removed in all moments under discussion. For \(z\) in a compact subset of \(\operatorname{int}K\), the finite-net shield implies \(C_{\lambda,z}\subset Q\) with probability \(1-O(e^{-c\lambda})\), for \(Q\) containing a fixed parallel neighborhood of \(K\). To control the rare complement, uniformly at general \(z\in\mathbb R^d\), choose a finite fixed angular cover. For every \(R\ge C(1+|z|)\), each angular piece of \(\rho\in[R,2R]\) is wholly outside the forbidden flower. If it contains a competitor in every piece, the bisectors bound the cell within \(B(z,CR)\). Hence its circumradius about \(z\) satisfies \(P(\sup_{x\in C_{\lambda,z}}|x-z|>CR)\le C e^{-c\lambda R^d}\). All fixed moments are \(O((1+|z|)^j)\) for \(\lambda\ge1\). This estimate applies also under the conditional law when \(z\notin K\). Cauchy–Schwarz removes clipping in the volume and width calculations, including covariance, and the same argument applies to the Crofton cell with \(R\) rather than \(R^d\).

The companion's single-anchor convergence and uniform shield moment bounds imply the first formula in (2), with no continuity assumption on bounded test weights. For the facet mean, Mecke counts an added cut precisely when it meets the interior of the previous cell and removes a cap. Indeed \(K\) lies on the retained side, and if the old support value is strictly higher then the cut's intersection contains a relatively open subset of its hyperplane. Exact equality has zero offset intensity; distinct cuts are almost surely distinct hyperplanes. Thus for \(\Delta(u)=h_{C_{\lambda,z}}(u)-h_K(u)\) and fixed interior \(z\),
\[
 \mathbb E f_{d-1}(C_{\lambda,z})
 =\lambda\,\mathbb E\int_{S^{d-1}}\int_0^{\Delta(u)}
       2^d(h_K(u)-z\cdot u+s)^{d-1}\,ds\,d\sigma(u).
\]
Replacing the inner integral by \(b_z(p_K(u))\Delta(u)\) incurs \(O(\lambda^{1-4/(d+1)})\), by the shield moments and polynomial tails (expand the integer power, including all higher moments if necessary). The Gaussian curvature changes \(d\sigma=\kappa\,dS\), proving the second formula in (2). For any \(z\), the same Mecke argument on the allowed radial range and the circumradius bound show \(\mathbb E f_{d-1}(C_{\lambda,z})\le C\lambda(1+|z|)^d\), sufficient to discard atypical nuclei.

## 3. Unbiased nucleus: exact exponential weight, saddle and decoupling

By Mecke and uniqueness of a containing cell, \(P(E_\lambda)=\lambda\int e^{-\lambda F(z)}dz\), the conditional nucleus density is proportional to \(e^{-\lambda F(z)}\), and conditional on that nucleus the rest of the process is exactly the PPP outside its forbidden flower. This is the all-dimensional version of the conditioning identity in the source's planar Propositions 5.1–5.2.

The function \(F\) is convex, \(C^1\) and coercive, with \(F(z)\ge c|z|^d\) at large \(|z|\) by taking normals substantially opposite \(z\). To see its minimizer is interior, let \(p\in\partial K\) and let \(v\) be a unit supporting outer normal there. For \(u\cdot v=a>0\) reflect \(u\) to \(u'=u-2av\). The inequality \((x-p)\cdot v\le0\) on \(K\) gives \(h_{K-p}(u')\ge h_{K-p}(u)\ge0\). In the reflected pair along \(z=p+tv\), \(t\ge0\), the two summands in \(F\) are
\((h_{K-p}(u)-ta)_+^d+(h_{K-p}(u')+ta)^d\).
Their derivative in \(t\) is nonnegative, and strictly positive on a neighborhood of \(u=v\), since \(h_{K-p}(v)=0<h_{K-p}(-v)\). Therefore every outside point can be improved by moving to its nearest point of \(K\), using the corresponding supporting normal; and each boundary \(p\) can be improved by moving slightly in direction \(-v\), since the directional derivative at \(p\) is strictly negative. In the interior the Hessian is positive definite, by its displayed integral formula. Convexity now gives a unique interior minimizer. Laplace's method gives
\[
 P(E_\lambda)\sim (2\pi)^{d/2}\lambda^{1-d/2}
                      (\det H_*)^{-1/2}e^{-\lambda F(z_*)},
 \qquad
 \sqrt\lambda(\widehat z_\lambda-z_*)\Longrightarrow N(0,H_*^{-1}).
\]
All fixed moments of the rescaled nucleus converge, by the local quadratic bounds and exponential tails outside a fixed neighborhood. For \(d=2\), the gradient equation is precisely the Steiner point equation and \(H_*=4\pi I\), recovering the old nucleus law.

All shield, local-limit, covariance-domination and cumulant arguments of the companion are uniform for \(z\) in a small fixed compact neighborhood of \(z_*\); in particular along every deterministic \(z_\lambda\to z_*\) the same normalized first moments and conditional covariances converge to their limits at \(z_*\), and the conditionally centered fluctuations converge to \(N(0,\Sigma(z_*))\). Indeed the cut densities are uniformly bounded above and below on the local collar, equicontinuous, and converge uniformly there to the density at \(z_*\) when \(z_\lambda\to z_*\). The scaled compact-box intensities and the tails in the companion proof therefore have the identical limits and bounds. This gives convergence uniform on every shrinking neighborhood; combined with the conditional concentration and the polynomial moment control outside a fixed one, the normalized conditional variances and means in (2) pass to the indicated mixtures.

To replace conditional by unconditional centering at the finer fluctuation scale, let \(z\) be in that fixed neighborhood, \(\delta=C|z-z_*|\le1/2\), so the two cut densities have ratio between \(1-\delta\) and \(1+\delta\). Couple the clipped processes between intensities \(\lambda(1-\delta)\) and \(\lambda(1+\delta)\) of the \(z_*\)-density. Realize this using a common base process at the lower intensity and independent extras between lower and upper. For a fixed anchor choose in the base process the first successful shield along dyadic radii starting from \(r_1=\lambda^{-1/(d+1)}\) and ending at a fixed small radius. No nesting of the shield events is needed: the probability that the chosen radius exceeds the \(j\)-th radius is at most that radius's failure probability \(C e^{-c\lambda (2^{j-1}r_1)^{d+1}}\). When a shield succeeds at radius \(r\), both clipped scores are bounded by \(Cr^2\) and neither can change unless an extra cut enters its determining box of intensity at most \(C\delta\lambda r^{d+1}\) conditional on the base process. Consequently the expected score difference is at most \(C\delta\lambda\,\mathbb E r^{d+3}+O(e^{-c\lambda})=C\delta\lambda^{-2/(d+1)}+O(e^{-c\lambda})\); failure at the final radius uses only the bounded clipped score. Removing clipping changes the means exponentially uniformly. Integration shows that either conditional defect mean \(M_{i,\lambda}\) satisfies
\[
 |M_{i,\lambda}(z)-M_{i,\lambda}(z_*)|
             \le C|z-z_*|\lambda^{-2/(d+1)}+O(e^{-c\lambda}).
\]
The same bound for bounded spatial tests follows by absolute values. The conditional mean at the random nucleus therefore varies in \(L^2\) by \(O(\lambda^{-1/2-2/(d+1)})=o(\lambda^{-\gamma/2})\); the outside-neighborhood terms are exponentially small using the circumradius moments and density. This proves covariance transfer by total covariance and the centering change in (1). Finally conditional characteristic functions of the centered two defects converge to the same deterministic limit uniformly on shrinking neighborhoods of \(z_*\); multiply by the nucleus characteristic function and integrate. This proves the claimed independence, not merely two marginal normal limits.