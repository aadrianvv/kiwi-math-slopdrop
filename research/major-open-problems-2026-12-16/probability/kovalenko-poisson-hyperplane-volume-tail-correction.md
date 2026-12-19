# The positive second-order volume-tail scale of Poisson hyperplane cells

Research candidate, 19 Dec 2026. [Kovalenko, On certain random polygons of large areas (1998), Theorems 1–2](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/HOA/JAMSA/Volume11_3/376.pdf#page=2) gives the two-sided positive \(A^{1/6}\) logarithmic correction, with distinct constants, for the stationary isotropic planar Poisson line tessellation. Here the correction scale is determined in every dimension for smooth positively curved Blaschke bodies. It is not a new proof of Kendall's limit-shape conjecture or a claim of an exact second coefficient. The exact mean excess for a prescribed empty body is already in [Hug–Schneider, Poisson Hyperplane Tessellations (2024), Theorem 15.6.3](https://link.springer.com/chapter/10.1007/978-3-031-54104-9_15); the conditional concentration and tilted lower bound below are additional.

**Theorem.** Fix \(d\ge2\). Use the hyperplane intensity \(\gamma\,ds\,\varphi(du)\) in the unique oriented coordinates \(H(u,s)=\{x:x\cdot u=s\}\), \(s>0\). Here \(\varphi\) is the normalized surface area measure of a centrally symmetric \(C^2_+\) convex body \(W\) centered at zero, \(\gamma>0\). Write \(Z_0\) for the zero cell and \(Z\) for the stationary typical cell, let
\[
 b=\frac{d-1}{d+1},\qquad \Phi(K)=\int h_K\,d\varphi,\qquad \tau=\gamma\Phi(W).
\]
There are \(0<c<C<\infty\) such that, for \(L=Z\) and for \(L=Z_0\),
\[
 -\tau r+c r^b\ \le\ \log\mathbb P\{|L|\ge |W|r^d\}\ \le\ -\tau r+C r^b
 \qquad(r\text{ sufficiently large}).
 \tag{1}
\]
An explicit lower coefficient, strictly improvable by the strip tilt in §4, is
\[
 L_W=\Gamma\!\left(1+\frac{2}{d+1}\right)c_d^{-2/(d+1)}
        \left(\frac{\gamma}{S(W)}\right)^b
        \int_{\partial W}\kappa_W(x)^{1/(d+1)}\,d\mathcal H^{d-1}(x),
 \quad c_d=\frac{2^{(d+1)/2}\kappa_{d-1}}{d+1}.
 \tag{2}
\]
Here \(S(W)\) is its surface area, \(\kappa_W\) the Gauss curvature, and \(\kappa_{d-1}\) the unit \((d-1)\)-ball volume. In the isotropic case \(W=B^d\), (1) also holds when the event is \(V_j(L)\ge V_j(B^d)r^j\), simultaneously for \(j=2,\ldots,d\). For \(j=1\) the corresponding order is already [Bonnet–Calka–Reitzner Theorem 1.4](https://arxiv.org/pdf/1608.07979#page=4).

## 1. Upper bound via the hitting content

Our intensity \(\gamma\) is exactly the one in [Bonnet–Calka–Reitzner equation (2.3)](https://arxiv.org/pdf/1608.07979#page=6). For a body \(K\) containing zero the mean number of hyperplanes meeting it is \(\gamma\Phi(K)\). The definition of \(\Phi\) is translation invariant because \(\varphi\) is even. By the mixed-volume formula and Minkowski first inequality,
\[
 \Phi(K)=\frac{d V(W[d-1],K)}{S(W)}
 \ge \Phi(W)(|K|/|W|)^{1/d}, \qquad \Phi(W)=d|W|/S(W).
\]
The right inequality of (1) for the typical cell now follows from BCR Theorem 1.4. One may use their strict-tail bound at \(r-r^{-1}\) if desired. In the isotropic case replace Minkowski's inequality by the normalized Alexandrov–Fenchel inequalities \(\Phi(K)\ge (V_j(K)/V_j(B^d))^{1/j}\).

For a translation-invariant nonnegative function \(g\), the zero and typical cells satisfy
\(\mathbb E g(Z_0)=\lambda_{\rm cell}\mathbb E[|Z|g(Z)]\), where \(\lambda_{\rm cell}\) is the cell intensity. This standard volume bias is, for example, [Schneider–Weil (2008), Theorem 10.4.1](https://link.springer.com/book/10.1007/978-3-540-78859-1) or [Hug–Schneider (2024), Theorem 6.2.6](https://link.springer.com/chapter/10.1007/978-3-031-54104-9_6). Minkowski's inequality gives \(|Z|\le C_W\Phi(Z)^d\), so the biased tail is at most \(\lambda_{\rm cell} C_W\mathbb E[\Phi(Z)^d\mathbf1_{\{\Phi(Z)\ge r\Phi(W)\}}]\). Integrating the typical hitting-content tail gives the same exponent up to \(O(\log r)\): for \(s\ge r\), \(-\tau s+Cs^b\le-\tau r+Cr^b-(\tau/2)(s-r)\) once \(r\) is large. This proves the zero-cell upper bound.

## 2. Conditional radial excess and volume concentration

Let \(\mathcal E_s\) be the event of no plane meeting \(sW\); its probability is \(e^{-\tau s}\). Conditional on \(\mathcal E_s\), the coordinates above each support height \(s h_W(u)\) form the original independent Poisson process restricted to that region. Write \(x(w)=\rho_W(w)w\), \(\nu(w)\) for its outer unit normal, and \(A(u)=\nabla^2_S h_W(u)+h_W(u)I\) on the normal tangent space. Then \(\det A(\nu(w))=\kappa_W(x(w))^{-1}\). Also \(\nu(w)\cdot w\) has a positive uniform lower bound since \(W\) contains and is contained in positive-radius centered balls. Let \(f\) be the density of \(\varphi\) with respect to the unnormalized spherical area.

Put \(Y_s(w)=\rho_{Z_0}(w)-s\rho_W(w)\). Empty Poisson sets give the exact conditional law
\[
 \mathbb P(Y_s(w)>z\mid\mathcal E_s)=
 \exp\left(-\gamma\int[z\,u\cdot w-s(h_W(u)-x(w)\cdot u)]_+\,d\varphi(u)\right).
 \tag{3}
\]
The gap \(h_W(u)-x(w)\cdot u\) has at \(u=\nu(w)\) a unique zero, vanishing gradient and Hessian \(A(\nu(w))\). It is bounded above and below by fixed multiples of \(\operatorname{dist}(u,\nu(w))^2\) on the whole sphere: near the zero by uniform positive-definite \(C^2\) expansion and away from it by compactness, strict positivity and boundedness. Rescale angular coordinates about \(\nu(w)\) by \(s^{-1/(d+1)}\) and take \(z=s^b t\), \(t\ge0\). The integration is confined to a cap of radius \(O(\sqrt{t}\,s^{-1/(d+1)})\). The normalized positive part and the angular Jacobian give
\[
 \mathbb P(Y_s(w)/s^b>t\mid\mathcal E_s)\ \longrightarrow\
 \exp\left\{-\gamma f(\nu(w)) c_d
       \frac{(\nu(w)\cdot w)^{(d+1)/2}}{\sqrt{\det A(\nu(w))}}\,
       t^{(d+1)/2}\right\}.
 \tag{4}
\]
Indeed the tangent integral is
\(\int_{\mathbb R^{d-1}}[a-\tfrac12 v\cdot A v]_+\,dv
  =c_d a^{(d+1)/2}/\sqrt{\det A}\).
Throughout, moments of every fixed positive order of \(Y_s(w)/s^b\) are bounded uniformly in \(w,s\ge1\). For \(z\le\eta s\) integrate in a normal cap of radius \(c\sqrt{z/s}\), where the integrand in (3) is at least \(c' z\); this bounds the integrated intensity below by \(c''z^{(d+1)/2}s^{-(d-1)/2}\). For \(z\ge\eta s\) use the cap of a sufficiently small fixed radius, on which the integrand is at least \(c'z\). Thus the tail for normalized \(t\ge1\) is bounded by \(C e^{-c t}\).

Let \(m(w)\) be the mean of (4). For every fixed \(M\), the variable \(\min(Y_s(w)/s^b,M)\) depends only on residual Poisson points with normals within \(C\sqrt M\,s^{-1/(d+1)}\) of \(\nu(w)\); this follows by taking the union of the excluded sets in (3) over \(0\le z\le M s^b\). Distinct \(w,w'\) have distinct normals, since both the radial and Gauss maps of this body are one-to-one. Their two truncated variables are therefore independent for all sufficiently large \(s\), under the conditional law. The variance of any bounded deterministic weighted spherical integral of the truncated variables tends to zero by the double-integral covariance formula and dominated convergence off the measure-zero diagonal. Uniform moment tails allow \(M\to\infty\) in \(L^2\). Together with the convergence of marginal means, this yields
\[
 \int a(w)\frac{Y_s(w)}{s^b}\,d\mathcal H^{d-1}(w)
   \longrightarrow \int a(w)m(w)\,d\mathcal H^{d-1}(w)
\quad\text{in conditional }L^2
\tag{5}
\]
for every fixed bounded weight \(a\).

Using the polar-coordinate volume formula and expanding the integer power, (5) with \(a=\rho_W^{d-1}\) implies
\[
 \frac{|Z_0|-s^d|W|}{s^{d-1+b}}\longrightarrow
       \int \rho_W(w)^{d-1}m(w)\,d\mathcal H^{d-1}(w)
 \quad\text{in conditional }L^2 .
 \tag{6}
\]
Each term after the first in the expansion tends to zero in \(L^2\) by the uniform higher moments and its factor \((s^{b-1})^{j-1}\) for \(j\ge2\). In particular \(( (|Z_0|/|W|)^{1/d}-s)/s^b\) tends in conditional probability to
\(\bar m=(d|W|)^{-1}\int \rho_W^{d-1}m\). The leading conditional mean excess given \(\mathcal E_s\), but not the concentration used here, also follows by rescaling \(W\) to fixed size and applying the cited Hug–Schneider Theorem 15.6.3 at intensity \(\gamma s/2\) in their convention. The replacement of \(\gamma s/2\) by neighboring integers is justified by monotonicity.

## 3. Lower bound and all isotropic intrinsic-volume thresholds

Fix \(u<\bar m\), \(u>0\), and take \(s=r-u r^b\). Then \(s^b/r^b\to1\), and conditional on \(\mathcal E_s\) the probability of \(|W|r^d\le |Z_0|\le 2|W|r^d\) tends to one by (6). Multiply by \(e^{-\tau s}\). The same event bounds the typical-cell tail from below up to the factor \((2\lambda_{\rm cell}|W|r^d)^{-1}\) by volume bias. Thus the liminf of the logarithmic correction divided by \(r^b\) is at least \(\tau\bar m\), taking \(u\uparrow\bar m\).

The mean in (4) is \(\Gamma(1+2/(d+1))\) times the displayed coefficient in the exponent to power \(-2/(d+1)\). Using \(f(\nu)=\det A(\nu)/S(W)\) and the radial area formula
\(d\mathcal H^{d-1}(x(w))=\rho_W(w)^{d-1}(\nu(w)\cdot w)^{-1}d\mathcal H^{d-1}(w)\)
gives \(\tau\bar m=L_W\) exactly. For \(d=2,W=B^2,\gamma=2\), this lower coefficient in the area variable is the Kovalenko explicit empty-circle constant of approximately \(2.096\).

For \(W=B^d\), every linear \(j\)-plane \(E\) satisfies \(\rho_{P_E Z_0}(w)\ge\rho_{Z_0}(w)\) at \(w\in E\cap S^{d-1}\). By polar integration in \(E\) and Kubota, \(V_j(Z_0)/V_j(B^d)\ge\int_{S^{d-1}}\rho_{Z_0}(w)^j\,d\sigma(w)\), where \(\sigma\) is normalized spherical area. Jensen gives the normalized intrinsic radius at least \(s+\int Y_s\,d\sigma\). Use (5) to shift \(s\) by \(u r^b\), and use (6) to retain \(|Z_0|\le2|B^d|r^d\) at the same time for volume debiasing. This proves the remaining cases of (1).

## 4. A strict improvement of the explicit lower coefficient

Fix any thickness parameter \(M>0\). Under an auxiliary law \(Q_s\) conditional on the empty \(sW\), reduce the remaining intensity by a factor \(a\in(0,1)\) in just the strip
\(0<t-s h_W(u)\le M s^b\), leaving all other planes unchanged. The proofs of (4)–(6) continue to hold: the local void integral now uses density multiplied by \(a\) below scaled offset \(M\) and by one above it, and all tail upper bounds used for moments remain valid with the lower positive intensity factor \(a\). Truncated radial variables still depend on disjoint angular sets. Write \(\bar m_{a,M}\) for the resulting limit radius excess. The exponent in (4) becomes
\[
 \frac{\gamma f(\nu)c_d}{\sqrt{\det A(\nu)}}
 \left[a(t\,\nu\cdot w)^{(d+1)/2}
 +(1-a)(t\,\nu\cdot w-M)_+^{(d+1)/2}\right].
\]
This follows because the portion of the tangent void integral above offset \(M\) is the same positive-part integral with its height reduced by \(M\). For \(a\uparrow1\), \(\bar m_{a,M}-\bar m\ge c_M(1-a)\) with \(c_M>0\): integrate the difference of the two survival tails over any fixed \(t\)-interval in \(0<t<M\), where the first exponent is multiplied by \(a\) and all factors are bounded above and below uniformly in direction.

If \(P_s\) is the true remaining Poisson law and \(N_s\) the auxiliary strip count, then
\[
 \log(dQ_s/dP_s)=\gamma M (1-a)s^b + N_s\log a,
 \qquad
 s^{-b}\log(dQ_s/dP_s)\longrightarrow
       \gamma M(1-a+a\log a)
 \quad\text{in }Q_s\text{-probability}.
\]
The last convergence uses the Poisson law of \(N_s\) with mean \(a\gamma M s^b\). For \(s=r-u r^b\) with \(u<\bar m_{a,M}\), the desired volume event, its upper volume cutoff, and likelihood at most the limiting entropy cost plus \(o(r^b)\) hold jointly with \(Q_s\)-probability tending to one (or first use a fixed arbitrary error in the entropy). Changing back to \(P_s\) yields the valid coefficient
\[
 \liminf_{r\to\infty}
 \frac{\log\mathbb P\{|L|\ge|W|r^d\}+\tau r}{r^b}
 \ \ge\ \tau\bar m_{a,M}-\gamma M(1-a+a\log a)
 \quad(L=Z_0,\ Z).
\]
The entropy cost is \(O((1-a)^2)\) for fixed \(M\), proving a strict gain over \(L_W\). No equality or upper bound for this restricted variational lower estimate is asserted.

**Prior scope.** [Hug–Reitzner–Schneider (2004)](https://doi.org/10.1214/aop/1079021474), especially (5), Lemma 3.2 and Theorems 1–2, treat the leading scale and conditional shape near the appropriate Blaschke body (also without smoothness). [Hug–Schneider (2007)](https://doi.org/10.1007/s00454-007-1340-9) handle the isotropic typical-cell \(V_j\) limit shapes; neither source's estimates give the positive correction in (1). BCR already give the hitting-content estimate furnishing the upper bound. The novelty asserted here is the matching positive correction for large volume beyond the planar isotropic result, its transfer to all smooth anisotropies and the stated intrinsic-size thresholds, and the explicit strict entropy-tilt gain over the empty prescribed-body lower coefficient. No claim concerns arbitrary nonsmooth or atomic direction laws.
