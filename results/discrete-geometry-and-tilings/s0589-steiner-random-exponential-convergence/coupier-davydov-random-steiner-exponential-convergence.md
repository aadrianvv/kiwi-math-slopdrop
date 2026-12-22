# Random Steiner symmetrization converges exponentially

**Theorem.** Let \(K_0\subset\mathbb R^d\), \(d\ge2\), be any convex body and let \(B\) be the centered ball of the same volume. Set \(K_{j+1}=S_{U_{j+1}}K_j\), always symmetrizing about the hyperplane \(U_{j+1}^{\perp}\) through zero. Suppose the conditional law of \(U_{j+1}\) given the past is at most \(\alpha\,\sigma\), where \(\sigma\) is uniform probability on the sphere and \(\alpha<d/(d-1)\) is fixed. Then
\[
  \mathbb E\,d_H(K_j,B)\le C e^{-c j},\qquad
  \Pr\bigl(\exists j\ge m:\ d_H(K_j,B)>C e^{-c'j}\bigr)\le C e^{-c'm}
  \tag{1}
\]
for positive constants depending only on \(d,\alpha,K_0\). In particular the almost-sure Hausdorff rate is exponential.

This answers the first open question in [Coupier–Davydov, *Random symmetrizations of convex bodies*, Adv. Appl. Probab. 46 (2014), §6, p. 619](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/EDBD3042F41BB072DC2EF468D0E4BC99/S000186780000728Xa.pdf/random-symmetrizations-of-convex-bodies.pdf#page=17), who expected an exponential rate in place of the stretched-exponential one of their Theorem 5.1. The same marginal bound \(\alpha<d/(d-1)\) covers their independent, possibly nonidentically distributed directions and their Markov extension when it holds for transition laws. We impose it here on conditional laws directly. The strict contraction is for the **expected moment-of-inertia deficit**, not for each Steiner move or for the Hausdorff distance itself.

## 1. Inertia and angular reflection energy

Scale to \(|K_0|=|B^d|\) and write \(B=B^d\). Set
\[
 I(K)=\int_K |x|^2\,dx,\qquad J(K)=I(K)-I(B).
\]
Since volumes agree, \(J=\int_{K\setminus B}(|x|^2-1)+\int_{B\setminus K}(1-|x|^2)\ge0\), with equality only at \(B\). For a direction \(u\) write \(L_u(y)\) and \(m_u(y)\) for the length and signed midpoint of the chord \(K\cap(y+\mathbb R u)\), \(y\in u^\perp\). Direct integration over a line interval gives the exact decrease
\[
               I(K)-I(S_uK)=\int_{u^\perp}L_u(y)m_u(y)^2\,dy .
               \tag{2}
\]
Indeed the \(u\)-coordinate square has integral \(L^3/12+Lm^2\), and the transverse coordinates do not change.

Let \(R_u\) be reflection in \(u^\perp\). For mean-zero \(g\in L^2(S^{d-1},\sigma)\), and a probability law \(\nu\le\alpha\sigma\), put \(b=1-\alpha(d-1)/d>0\). Then
\[
   \int\|g-g\circ R_u\|_2^2\,\nu(du)\ge4b\|g\|_2^2 .          \tag{3}
\]
Here is the classical spherical-harmonic estimate (the same Minkowski contraction appears in Coupier–Davydov). The average over \(\sigma(u)\) of the reflection-even projections \(A_u g=(g+g\circ R_u)/2\) is scalar on each degree-\(\ell\) harmonic space. Its scalar is the dimension fraction of invariants under a single reflection:
\[
 \frac{\binom{\ell+d-2}{d-2}}
      {\binom{\ell+d-2}{d-2}+\binom{\ell+d-3}{d-2}}
       =\frac{\ell+d-2}{2\ell+d-2}\le\frac{d-1}{d},\quad\ell\ge1 .
\]
For the dimension formula, invariant homogeneous polynomials are those in the \(d-1\) non-reflected coordinates and the square of the remaining one; removing the \(|x|^2\) multiples gives invariant harmonic dimension as in the numerator. The trace of the projection is this dimension, and rotational equivariance makes its average scalar. For \(d=2,\ell\ge1\) the fraction is \(1/2\). Thus \(\int\|A_u g\|_2^2\,\nu(du)\le\alpha(d-1)\|g\|_2^2/d\), which is (3) by orthogonal projection.

## 2. A strict linear contraction near the ball, without smoothness

Suppose \(d_H(K,B)=\delta\) is small. The equivalent inclusions \((1-\delta)B\subset K\subset(1+\delta)B\) give its radial function \(1+f(\omega)\), with \(\|f\|_\infty=\delta\). It has a spherical Lipschitz bound \(C\sqrt\delta\). To see this, the support function of \(K^\circ\) has inner and outer radii \((1+\delta)^{-1}\), \((1-\delta)^{-1}\). At a support point with normal \(v\), the component perpendicular to \(v\) has length at most the square root of the difference of these radii squared, \(O(\sqrt\delta)\). Comparing its support value in direction \(v\) to another normal \(w\) bounds the difference by \(O(\sqrt\delta\,\theta+\theta^2)\) for angle \(\theta\); use this for \(\theta\le\sqrt\delta\) and the oscillation \(O(\delta)\) otherwise. Exchange \(v,w\), then take the reciprocal to obtain the radial bound.

Write \(g=f-\int f\,d\sigma\). Equality of volume gives \(d\int f\,d\sigma=O_d(\|f\|_2^2)\), so \(\|g\|_2^2\ge(1-O_d(\delta^2))\|f\|_2^2\). Also
\[
 J(K)=|S^{d-1}|\int\left[\int_1^{1+f(\omega)}t^{d-1}(t^2-1)\,dt\right]\,d\sigma(\omega)
                         \asymp_d\|f\|_2^2 .                   \tag{4}
\]
This is the polar formula with the equal-volume term subtracted, valid for signed \(f\).

Fix a small grazing cutoff \(\tau>0\) temporarily. For \(\omega\cdot u=a\ge\tau\), write \(y=\omega-au\). The chord over \(y\) has positive endpoint height \(t_+\) and negative endpoint height \(-t_-\), both \(t_\pm>0\), because the line meets \((1-\delta)B\) for small enough \(\delta\). At the positive endpoint let its unit radial direction be \(\omega_+\); then
\[
             (t_+-a)(t_++a)=2f(\omega_+)+f(\omega_+)^2 .
\]
Uniformly \(t_+\ge a/2\), and \(|\omega_+-\omega|\le C|t_+-a|\). The Lipschitz estimate therefore yields
\[
 |t_+-a|\le C_\tau\bigl[|f(\omega)|+\sqrt\delta\,|t_+-a|\bigr].
\]
Absorb the last term and apply the same bound at the negative endpoint with \(R_u\omega\). Subtracting the two resulting expansions gives
\[
   m_u(y)=\frac{f(\omega)-f(R_u\omega)}{2a}
                   +O_\tau\!\big(\sqrt\delta\,[|f(\omega)|+|f(R_u\omega)|]\big).
   \tag{5}
\]
For example the positive expansion follows by replacing \(f(\omega_+)\) by \(f(\omega)+O_\tau(\sqrt\delta\,|f(\omega)|)\), and \(t_++a\) by \(2a+O_\tau(|f(\omega)|)\); the latter replacement costs only \(O_\tau(\delta |f(\omega)|)\). These estimates are uniform over all chords of the indicated hemisphere and require no boundary derivatives.

Here \(L_u(y)=t_++t_-\ge a\), and \(dy=a\,d\mathcal H^{d-1}(\omega)\). With \((A+B)^2\ge A^2/2-B^2\), (2)–(5) imply
\[
 I(K)-I(S_uK)\ \ge\
 c_d\int_{\omega\cdot u\ge\tau}|f(\omega)-f(R_u\omega)|^2\,d\sigma(\omega)
                           -C_{d,\tau}\delta\,\|f\|_2^2 .
 \tag{6}
\]
The main constant can be independent of \(\tau\), as \(L_u a/(2a)^2\ge1/4\). The error uses \(L_u\) uniformly bounded and measure-preservation for \(R_u\). The positive hemisphere integral is half the integral over \(|\omega\cdot u|\ge\tau\) by reflection. The grazing portion averaged over \(\nu\) is bounded by \(C_d\alpha\tau\|g\|_2^2\): \(|g-g\circ R_u|^2\le2(|g|^2+|g\circ R_u|^2)\), the region is reflection invariant, and the strip \(\{u:|\omega\cdot u|<\tau\}\) has \(\sigma\)-mass \(O_d(\tau)\), uniformly in \(\omega\). Choose \(\tau>0\) so small that the lost part is less than \(2b\|g\|_2^2\) in (3), then choose \(\delta\) small so that the last error in (6) is absorbed. Using (4),
\[
             \int [I(K)-I(S_uK)]\,\nu(du)\ge c_{d,\alpha} J(K)
             \quad(d_H(K,B)\le\delta_0(d,\alpha)).              \tag{7}
\]

## 3. Global contraction on bounded bodies and the rate

Let \(K\subset R B\) with \(|K|=|B|\), where \(R\ge1\). This family is Hausdorff compact by Blaschke selection and volume continuity; its positive volume excludes dimension loss. The probability laws \(\nu\le\alpha\sigma\) are weakly compact, since the domination passes to weak limits against nonnegative continuous tests. The decrement in (2) is continuous jointly in \(K,u\). Indeed for convergent \(u\) apply convergent rotations to fix the direction, and for convergent \(K\) of positive volume, its indicators converge a.e. Then on almost all fibres both length and first moment converge by Fubini and dominated convergence. The integrand in (2) is the square of the first moment divided by the length, defined as zero at zero length; it is bounded by \(R^2L_u\) so also continuous under this limiting convention and dominated on the bounded base.

For each fixed admissible pair \(K,\nu\), a zero averaged decrement would imply \(m_u(y)=0\) for almost every chord for \(\nu\)-a.e. \(u\), so \(R_uK=K\) by equality a.e. of convex bodies with interior. Apply (3) to the mean-zero part of the angular indicators \(\mathbf 1_K(r\omega)\) for almost every radius \(r\). They must be constant on the sphere almost everywhere, so \(K\) is rotation invariant by equality of the bodies from their indicators. The only possible such body here is \(B\). Therefore the average decrement has a strictly positive minimum on the compact set \(d_H(K,B)\ge\delta_0\), uniformly in the admissible laws. Since \(J(K)\) is bounded above there, this and (7) prove a uniform relative contraction
\[
               \int J(S_uK)\,\nu(du)\le(1-c_{d,R,\alpha})J(K)
               \quad(K\subset RB,\ |K|=|B|).                   \tag{8}
\]
No prior convergence theorem is needed for this globalization.

Steiner symmetrization preserves volume and, by monotonicity and \(S_u(RB)=RB\), the upper radius bound. Apply (8) conditionally at every step and iterate: \(\mathbb E J(K_j)\le(1-c_{d,R,\alpha})^j J(K_0)\). For completeness \(d_H(K,B)\le C_{d,R} J(K)^{2/(d+3)}\) uniformly on the same compact class. Near \(B\), where \(|f|\) attains \(\delta\), its \(C\sqrt\delta\) Lipschitz bound keeps it at least \(\delta/2\) in absolute value on a spherical cap of radius \(c\sqrt\delta\). By (4) this costs \(J\ge c\delta^{(d+3)/2}\). Away from \(B\), continuity and uniqueness of the inertia minimizer give the same displayed bound with a larger constant. Jensen now yields the exponential mean Hausdorff estimate. Markov's inequality at any suitably slower exponential threshold, summed over all \(j\ge m\), gives the second estimate of (1). Borel–Cantelli gives the almost-sure conclusion. Scaling restores the original volume.

**Scope and priority.** The angular reflection projection estimate is prior in the Minkowski analysis of Coupier–Davydov. Mani–Levitska's and Volčič's almost-sure convergence and use of inertia also precede this work. The new estimate is the uniform **relative** inertia decrease (7), with the actual nonlinear chord-endpoint comparison for nonsmooth bodies, and its consequences (8)–(1). The theorem shows the predicted exponential rate class, not an optimal numerical exponent or a deterministic rate valid for every direction sequence. The later convergence-in-shape works address qualitative convergence or different measures, not this strict exponential estimate under the paper's conditional domination.
