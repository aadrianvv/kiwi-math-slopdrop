# A two-branch cut rules out fractional Brownian fields

Research draft, December 18, 2026.

**Theorem.** Every connected closed smooth Riemannian manifold of dimension \(n\ge3\) with nontrivial fundamental group has fractional index zero: its intrinsic geodesic distance \(d\) has no conditionally negative definite positive power \(d^a\), \(a>0\). More strongly, for every \(a>0\) and every fixed \(\lambda>0\), the kernel \(\exp(-\lambda d^a)\) is not positive semidefinite. The same two conclusions hold for every closed orientable hyperbolic surface. For arbitrary closed nonsimply connected Riemannian surfaces the argument gives both exclusions for \(a>1/2\), not for all \(a>0\).

By the usual covariance identity for increment variances, conditional negative definiteness of \(d^{2H}\) is equivalent to existence of an \(H\)-fractional Brownian field indexed by the metric space; our nonexistence assertions refer to this standard geodesic increment model, not to spectral or heat-kernel constructions of Gaussian fields. The main new statements concern the small powers \(0<a<1\), and for the fixed-bandwidth assertion also include \(a=1\).

[Venet, 2016 preprint and 2019 EJP](https://arxiv.org/abs/1612.05983) proves zero index for cylinders and Riemannian products with a minimal closed geodesic and some highly product-like metrics. [Venet, 2017 §4](https://arxiv.org/pdf/1612.05984#page=15) rules out the Lévy case \(a=1\) for general closed nonsimply connected manifolds of dimension at least two. [Siran Li, BLMS 2024](https://doi.org/10.1112/blms.12928) already excludes every fixed bandwidth for \(a=2\) on all nonsimply connected closed Riemannian manifolds, via a shortest noncontractible geodesic giving an isometric circle and the circle result of [Da Costa–Mostajeran–Ortega](https://arxiv.org/abs/2302.10623). The circle cusp also yields the fixed-bandwidth exclusion for \(a>1\) by the same elementary Fourier comparison; it does not do so for \(0<a\le1\). [Eriksson, Dec. 11, 2026](https://airr.science/papers/ARR-2026-40RFV64DEM9F6BHG/versions/v1/) already treats compact two-point homogeneous/projective examples via Jacobi coefficients, explicitly including the sharp \(a=1/2\) attained on the round real projective plane, and \(a=0\) as supremum on higher-dimensional real projective spaces. We do not count those homogeneous cases as new. Our proof uses a local packet about any two-branch nonconjugate cut pair, without a global symmetry or product hypothesis. Earlier descriptions asserting the Lévy field on every CROSS should not be used for real projective spaces; this is already incompatible with Venet’s \(a=1\) obstruction and the explicit projective spectra. Searches targeted both the general topological and local cut-pair scopes and did not find a matching general theorem.

## 1. Local criterion and diagonal estimate

Call \((x_0,y_0)\), \(x_0\ne y_0\), a two-branch nonconjugate cut pair if exactly two minimizing geodesics connect them and neither has conjugate endpoints. On a neighborhood of this pair the distance is
\[
                    d(x,y)=\min(\ell_1(x,y),\ell_2(x,y)),                  \tag{1}
\]
where the two geodesic length branches are smooth and positive. Indeed local inverse maps for \((x,v)\mapsto(x,\exp_x v)\) provide the two smooth branches, with \(v\) the initial velocity over the unit parameter interval. If a sequence of nearby minimizing geodesics escaped those two inverse neighborhoods, compactness of bounded initial velocities based near \(x_0\) would produce a third limiting minimizer or convergence into an inverse neighborhood, both impossible. Here distance continuity fixes the limiting length. The differential of \(\ell_1-\ell_2\) is nonzero separately in each endpoint variable: by first variation the corresponding gradients are negative initial and positive terminal unit tangents, distinct for the two branches by uniqueness of solutions of the geodesic equation in either time direction. Choose local coordinates \(x=(s,z)\), \(y=(t,w)\), with \(z,w\in\mathbb R^{n-1}\) such that the linearization of \(\ell_1-\ell_2\) is \(s-t\); this is just a rescaling of one direction at each point with transverse basis in the respective differential’s kernel. The equality locus can therefore be written
\[
                 t=s+g(s,z,w),\qquad |g(s,z,w)|\le C(s^2+|z|^2+|w|^2).    \tag{2}
\]
Shrink the individual coordinate charts to precompact strongly convex neighborhoods for their *self* distance.

Let \(F\) be a real continuous radial profile on \([0,\infty)\), smooth on \((0,\infty)\), such that for some \(a>0\) and each \(m\ge0\),
\[
       |\partial_r^m(F(r)-F(0))|\le C_m r^{a-m}\qquad (0<r<r_*).            \tag{3}
\]
Assume \(F'(d(x_0,y_0))\ne0\). Then the kernel \(K=F(d)\) takes **both signs** as a quadratic form on real finite signed measures of total mass zero provided
\[
                                a+(n-3)/2>0.                               \tag{4}
\]
It therefore cannot be either positive semidefinite or conditionally negative definite. Both \(F(r)=r^a\) and \(F(r)=\exp(-\lambda r^a)\) meet (3) for the same \(a\) and have nonzero derivative at every positive distance.

Here is the needed diagonal bound. Choose smooth nonnegative bumps \(\psi\) on \((-1,1)\), \(\chi\) on the transverse unit ball, each of integral one and positive on smaller neighborhoods of zero. In either coordinate chart use the complex finite measure
\[
          d\nu_{k,\delta}(s,z)=e^{iks}\delta^{-n}\psi(s/\delta)\chi(z/\delta)\,ds\,dz
\]
in coordinates, not a conditional Riemannian volume. Its total variation is one. If \(k\delta\ge1\) and the chart is fixed, then
\[
 \left|\iint [K(x,y)-F(0)]\,d\nu_{k,\delta}(x)
                          \,d\overline{\nu_{k,\delta}}(y)\right|
                \le C\,\delta^{-n} k^{-n-a}.                               \tag{5}
\]
Indeed in the strongly convex chart the squared distance is smooth jointly and comparable to the squared coordinate difference. Its first coordinate derivative in the second endpoint is \(O(r)\) at distance \(r\) from the first, and all higher derivatives are bounded on the fixed compact chart. The chain rule gives derivatives of order \(j\) of \(F(d)-F(0)\) in that coordinate bounded by \(C_j r^{a-j}\) off the diagonal. To see this directly, the derivatives of \(d^2\) satisfy \(O(r^{2-j})\) (interpreting the bound for \(j\ge2\) on a bounded distance interval), so derivatives of \(d\) satisfy \(O(r^{1-j})\); apply (3). Near \(r\le 2/k\) use \(|K-F(0)|\le Cr^a\) and the pair-volume bound \(O(\delta^{-n}k^{-n})\), from the coordinate density of the second variable and total mass one of the first. On dyadic shells \(r\asymp R\ge1/k\) with smooth cutoffs in \(d^2/R^2\), the same pair-volume bound is \(O(\delta^{-n}R^n)\). Integrate by parts in the second longitudinal coordinate \(m>n+a\) times. Derivatives of the cutoff and \(K-F(0)\) cost the stated powers of \(R^{-1}\); derivatives of the longitudinal test cost \(\delta^{-1}\le C/R\) because both endpoints lie in support of diameter \(O(\delta)\). The shell estimate is \(O(\delta^{-n}k^{-m}R^{n+a-m})\). Geometrically summing gives (5). This proof is uniform as \(\delta\downarrow0\); for a fixed sufficiently small \(\delta\) it simply gives \(O(k^{-n-a})\).

## 2. Off-diagonal cusp and exactly balanced tests

Use the indicated measures \(\nu^X,\nu^Y\) in the two charts with \(\delta=c k^{-1/2}\) for a sufficiently small fixed \(c>0\). For fixed \(s,z,w\) in their supports, let \(t_0=s+g(s,z,w)\). As a function of \(t\), \(K\) is smooth on each side of \(t_0\) and continuous there. Its first derivative has jump \(J(s,z,w)\) equal to \(F'(\ell_1(x,y_0'))\) times the downward jump of the derivative of \(\min(\ell_1,\ell_2)\), where \(y_0'=(t_0,w)\). This downward jump is strictly negative and uniformly bounded away from zero by the first derivative transversality in (1). The sign of \(J\) is constant and \(|J|\) bounded below in a suitably small product because \(F'\) is continuous and nonzero at the original cut distance.

Uniformly in these parameters,
\[
 \int e^{-ikt}\psi(t/\delta) K(x,(t,w))\,dt
  =-\frac{J(s,z,w)}{k^2}\psi(t_0/\delta)e^{-ikt_0}+o(k^{-2}).              \tag{6}
\]
Here is an explicit uniform remainder. Subtract the smooth whole-line continuation of the left branch after multiplication by the test \(\psi(t/\delta)\); its oscillatory integral is \(O(k^{-4}\delta^{-3})\) by four integrations by parts. What remains is \(\psi(t/\delta)B(t)\mathbf1_{t>t_0}\), where \(B\) is the difference of the right and left \(F\)-branches and \(B(t_0)=0\). Its derivatives of each fixed positive order are uniformly bounded, and \(|B|\le C\delta\) on the test support because \(t_0\) is \(O(\delta)\). Distributional second differentiation gives the delta mass \(J\psi(t_0/\delta)\delta_{t_0}\) and the piecewise ordinary second derivative of \(\psi B\). The latter has Fourier integral \(O(k^{-1}\delta^{-1})\), by one additional integration by parts: the boundary term at \(t_0\) is \(O(\delta^{-1})\) and the integral of the absolute third derivative is \(O(\delta^{-1})\), as follows directly from \(|B|\le C\delta\), bounded remaining derivatives, and support length \(O(\delta)\). Thus the remainder in (6) is \(O(k^{-4}\delta^{-3}+k^{-3}\delta^{-1})=o(k^{-2})\).

By (2) the phase after multiplication by \(e^{iks}\) has \(|k(t_0-s)|\le C'c^2\). Choose \(c\) so the cosine is at least \(1/2\). For a central subinterval \(|s|<c_0\delta\), both factors \(\psi(s/\delta),\psi(t_0/\delta)\) are bounded below, uniformly over the transverse bumps for large \(k\); the latter assertion uses \(t_0-s=O(\delta^2)\). All main terms thus have the same real sign. Integration over \(s,z,w\) in (6), keeping the density factors \(\delta^{-2n}\) from both packets, gives
\[
 \left|\operatorname{Re}\iint K(x,y)\,d\nu^X(x)d\overline{\nu^Y}(y)\right|
                                \ge c_1 k^{-2}\delta^{-1}.                 \tag{7}
\]
The factor \(\delta^{-1}\) comes from the remaining \(2n-1\) integration variables with support of volume \(O(\delta^{2n-1})\), with a positive lower contribution of that same scale. Since the error in (6) is uniform, its integrated error is \(o(k^{-2}\delta^{-1})\).

The total mass of either packet is the Fourier integral of \(\psi\) at \(k\delta\), hence \(O_N((k\delta)^{-N})\) for every \(N\). Subtract this exact complex number times the normalized unmodulated positive packet in the same chart. This gives \(\widetilde\nu^X,\widetilde\nu^Y\) of exactly zero total mass; the change to each quadratic or cross energy of the bounded kernel \(K\) is \(O_N((k\delta)^{-N})\). Equation (5) now bounds each self energy for \(K\) itself, since the constant \(F(0)\) has zero energy for the centered packets (or explicitly compare with \(K-F(0)\)). Their self-to-cross ratio is
\[
                O(k^{-(n+a-2)}\delta^{-(n-1)})
                     =O(k^{-a-(n-3)/2})=o(1)
\]
by (4). The sum and difference of the two centered packets therefore give opposite strict signs. A symmetric real kernel evaluated on a complex measure with its conjugate has quadratic energy equal to the sum of the energies of the real and imaginary parts; each part has real total mass zero. This yields real signed tests of both signs. Finally, the coefficient criterion for kernels is phrased for finite sets; partition the compact supports into sets of arbitrarily small diameter and replace the mass on each by one atom. This preserves total mass exactly, and uniform continuity of \(K\) on the compact pair supports makes the energies converge to those of the measures. The strict signs therefore give finite tests as well.

## 3. Systolic cut pairs on closed manifolds

Let \(M\) be closed connected with \(\pi_1(M)\ne1\), and let \(\gamma\) be a shortest noncontractible loop, length \(L>0\), parametrized by arc length. For completeness, positive injectivity radius bounds the infimum away from zero. A sequence of noncontractible loops of lengths tending to the infimum has equi-Lipschitz parametrizations on a common circle and a uniform limit subsequence by compactness. Uniformly close loops are freely homotopic via short geodesic interpolation, so the limit is noncontractible. Length lower semicontinuity gives the minimum, and local geodesic shortening gives a smooth geodesic across every point, including the joining seam. Let \(x_0,y_0\) be antipodal arc-length points.

The two half-arcs both minimize distance \(L/2\): a shorter connector, concatenated in reverse with one of the two halves, would give a shorter noncontractible loop. At least one of those concatenations is noncontractible since otherwise the two original half-arcs would be homotopic rel endpoints. The same argument for any additional length-\(L/2\) connector shows one concatenation is a systolic noncontractible loop. It must be smooth at the joints, since a corner can be shortened within its homotopy class inside a normal ball. At \(x_0\) its initial tangent along the connector is then forced to be the one of the other half-arc (opposite to the initial tangent of the half used in reverse). Geodesic uniqueness forces the connector to be exactly that other half-arc. This excludes all third minimizing connectors, including ones homotopic to one of the original halves.

Both halves are nonconjugate. Lift the full loop to the universal cover, starting at a lift of \(x_0\) and ending at a distinct deck translate. The lifted segment of length \(L\) minimizes between its endpoints: a shorter path projecting to a loop would represent the same nontrivial deck element and contradict the systole. The same statement holds for the reversed loop. The endpoint of each lifted half lies strictly before the endpoint of a minimizing full lifted segment. A minimizing geodesic cannot extend as a minimizer past a conjugate point (the standard index-form characterization), hence neither half has conjugate endpoints, on the cover or downstairs. Thus the antipodal pair meets the local criterion. For \(n\ge3\), (4) holds for every \(a>0\); for \(n=2\) it holds whenever \(a>1/2\). This proves the topological assertions.

## 4. Constant negative curvature surfaces

On a closed orientable hyperbolic surface use the same systolic pair, with lifts on the geodesic axis of the orientation-preserving hyperbolic deck translation of length \(L\). Rescale the curvature to \(-1\). In signed Fermi coordinates \((s,z)\) about an axis, the hyperboloid model has representative
\((\cosh z\cosh s,\cosh z\sinh s,\sinh z)\). The generator acts by \(s\mapsto s+L\) without changing \(z\) since it preserves orientation. Take the two endpoint charts along that axis with longitudinal origins separated by \(L/2\). The two length branches from (1) then satisfy
\[
     \cosh\ell_{\pm}
           =\cosh z\cosh w\cosh(\pm L/2+t-s)-\sinh z\sinh w .
\]
In particular the local cut is \(t=s\) **exactly**, independent of transverse variables. Its derivative jump is uniformly nonzero on a small product. The preceding packet argument now works with a sufficiently small **fixed** \(\delta>0\): (6)–(7) have the same nonzero leading term with phase \(1\), and (5) gives \(O(k^{-2-a})=o(k^{-2})\) for every \(a>0\). This excludes all powers and every fixed positive bandwidth in this orientable surface class. No corresponding fixed-width claim is made for an arbitrary variable-curvature surface or a one-sided systolic geodesic.
