# Exact double-logarithmic tail coefficients for planar endpoint resistance

In the uniformly elliptic i.i.d. square-lattice setting of the [endpoint tail theorem](benjamini-rossignol-planar-resistance-double-exponential-endpoint-law.md), let \(r_{\min},r_{\max}\) be the essential extrema of the nonconstant resistance law, \(\bar a\) the homogenized scalar conductivity, \(\gamma=1/(2\pi\bar a)\), and \(F=-K_0+\mathbb E K_0\) the centered Dario–Gu endpoint variable. Put
\[
 d_+=r_{\max}/(2\pi)-\gamma,\qquad d_-=\gamma-r_{\min}/(2\pi).
\]
Both are positive by the arithmetic/harmonic effective conductivity bounds and nonconstancy. **Theorem.** For either sign,
\[
 \lim_{t\to\infty}\frac{\log[-\log\Pr(\pm F>t)]}{t}
       =\frac{2}{d_\pm},\qquad
 \lim_{t\to\infty}\frac{\log[-\log\Pr(\pm(F+F')>t)]}{t}
       =\frac{1}{d_\pm},                                         \tag{1}
\]
where \(F'\) is independent. The underlying quantitative result is a volume-order probability bound for an order-one error on each fixed-ratio wired square annulus; it yields localization to the root's radius-\(R\) square with errors \(o(\log R)\) at volume-order probability. This is a same-package strengthening, not a new order-one variance or endpoint-decomposition claim. The variance and endpoint expansion priors are as in the companion note.

## 1. A fixed-ratio annulus bound at volume speed

Write \(Q_r=[-r,r]^2\cap\mathbb Z^2\) and \(S_r=\{z:|z|_\infty=r\}\). For integer \(\beta\ge4\), let \(A(r,\beta r)\) be the effective resistance of the induced annulus with the two vertex boundaries \(S_r,S_{\beta r}\) separately wired. Edges whose endpoints are wired to the same point are immaterial and deleted. There is a constant \(C_0\) independent of \(\beta\), and constants \(c_\beta,C_\beta>0\), such that for every sufficiently large \(r\),
\[
 \Pr\big(|A(r,\beta r)-\gamma\log\beta|>C_0\big)
           \le C_\beta e^{-c_\beta r^2}.                         \tag{2}
\]
The event is measurable with respect to the annulus edges that are not deleted, so is independent of every edge with both endpoints in \(Q_r\).

Here is the variational test estimate used in both directions. For an i.i.d. conductivity field \(c\) with positive bounded ellipticity, choose bounded **finite-coordinate** functions \(\varphi_i\) on the conductance probability space whose stationary gradients approximate the stationary correctors for \(e_i\) in \(L^2\). This is possible by the definition of the potential subspace as the closure of gradients of \(L^2\) functions and the density of bounded finite-coordinate functions, as the shift gradients are bounded operators on \(L^2\). The variational definition of the homogenized tensor then gives, for any prescribed \(\epsilon_0>0\), after choosing such functions accurately,
\[
 \mathbb E\sum_{j=1}^2 c_{0,0+e_j}
       \left(\xi_j+\sum_i \xi_i\nabla_j\varphi_i\right)^2
 \le \bar c|\xi|^2+\epsilon_0|\xi|^2\qquad(\xi\in\mathbb R^2).    \tag{3}
\]
This follows also directly by using the exact orthogonality of the minimizing flux to gradient errors; \(\bar c\) is scalar by isotropy. This is the stationary energy convention underlying the Dario–Gu coefficient.

For a fixed smooth deterministic scalar test \(v\) on the macroscopic annulus \(U_\beta=[-\beta,\beta]^2\setminus(-1,1)^2\), use the discrete test
\[
 v_r(z)=v(z/r)+r^{-1}\sum_i\partial_i v(z/r)\varphi_i(\tau_z\omega)
\]
away from a fixed-width microscopic strip around its boundaries, and simply \(v(z/r)\) in that strip. Choose the strip width larger than the coordinate dependence radius, so corrections depend only on undeleted edges of the annulus. On a nonboundary bond \(z,z+e_j\) the test difference is \(r^{-1}(\partial_j v(z/r)+\sum_i\partial_i v(z/r)\nabla_j\varphi_i(\tau_z\omega))+O(r^{-2})\) uniformly. At the \(O_\beta(r)\) strip edges, the bounded test differences are \(O(r^{-1})\) and their energy costs \(O_\beta(r^{-1})\). Thus (3) and Riemann sums bound the expected energy by \(\bar c\int_{U_\beta}|\nabla v|^2+\delta\) for any specified \(\delta>0\), first choosing the finite-coordinate approximations and then taking large \(r\). Each edge energy is \(O_\beta(r^{-2})\) and depends on a fixed-radius set of i.i.d. coordinates. Resampling one input bond therefore changes the sum by \(O_\beta(r^{-2})\), with \(O_\beta(r^2)\) inputs. The bounded-differences inequality makes its \(+\delta\) deviation at most \(e^{-c_{\beta,\delta}r^2}\). The same proof applies to a smooth one-form with local primitives instead of \(dv\): the displayed gradient correction uses its global coefficients, and its local finite-difference expansions are unchanged.

For the lower bound on resistance, apply the scalar test to the primal conductivity \(a=1/r_e\). Take a smooth potential equal to one on the inner square and zero on the outer square, approximating the clipped radial logarithm that equals one on the disk of radius \(\sqrt2\) and zero off the disk of radius \(\beta\). Its continuum Dirichlet energy can be made arbitrarily close to \(2\pi/\log(\beta/\sqrt2)\); smooth its one-variable profile inside that annulus. The test respects the wired values. With accuracy \(\delta\) small depending on \(\beta\), the Dirichlet principle and the volume-speed deviation bound give
\[
 A(r,\beta r)\ge \big(2\pi\bar a/\log(\beta/\sqrt2)+2\delta\big)^{-1}
                  \ge\gamma\log\beta-C_0
\]
apart from \(e^{-c_\beta r^2}\); take, for example, \(\delta\) of order \((1+\log\beta)^{-2}\) with a fixed sufficiently small coefficient.

For the upper bound on resistance, use the dual lattice on square faces, with dual conductivity \(c^\star=1/a_e=r_e\) at the bond crossing \(e\). Its homogenized scalar is \(1/\bar a\). One quick proof of this reciprocal identity: the rotated stationary current \(a(\xi+g)\) on dual edges is curl-free and has mean \(J\bar A\xi\), where \(g\) is the potential minimizing gradient and \(J\) is quarter rotation. Its mean-zero part is a stationary potential field, since for a curl-free field \(w\) the gradient of \((\varepsilon+\nabla^*\nabla)^{-1}\nabla^*w\) tends in \(L^2\) to \(w-\mathbb Ew\) (commute the two shift gradients, and then use ergodicity). Multiplying by \(1/a\) gives the rotated primal potential field, divergence-free on the dual, of mean \(J\xi\). Uniqueness of the stationary variational solution gives \(\bar A^\star J\bar A=J\). The discrete rotation here maps each edge to its oriented crossing edge, so divergence and curl interchange; constant index shifts do not change the means.

Use the smooth stream one-form \(d\arg/(2\pi)\) on \(U_\beta\), with clockwise or counterclockwise orientation chosen to give positive flux. On each dual edge outside the hole, its baseline increment is the change in \(\arg/(2\pi)\) along the straight segment, unambiguously by integration of the one-form. Add the differences of the single-valued finite-coordinate correction above, defined on dual faces, and set it to zero in the fixed-width strip so only annular edges are read. The resulting signed increments across primal edges give an admissible unit flow between the wired boundaries: the sum of stream increments around the four dual faces of each interior primal vertex is zero, while a closed dual circuit around the inner square has increment one. The correction telescopes on both circuits. Edges within a wired boundary are unnecessary. This checks unit flux and conservation without a prescribed contact distribution on either boundary. Its primal resistance energy is exactly its dual conductivity energy. In polar coordinates the two homothetic square boundaries have radii in ratio \(\beta\) in every direction, so
\[
 (1/\bar a)\int_{U_\beta}|d\arg/(2\pi)|^2
       =\frac{\log\beta}{2\pi\bar a}=\gamma\log\beta.
\]
Use the one-form variational test bound with \(\delta<1/2\) and Thomson. This proves the matching upper half of (2) and the desired annulus estimate. No rate of homogenization or pointwise gradient estimate stronger than uniform ellipticity was required.

## 2. Separating the core at volume speed

Let \(R_r\) be the wired origin resistance to \(S_r\). For any \(\eta>0\), there is an event \(E_{R,\eta}\) of failure probability at most \(e^{-c_\eta R^2}\), on whose complement
\[
  \left|F-(R_R-\gamma\log R)\right|\le \eta\log R                  \tag{4}
\]
for all sufficiently large integer \(R\). More precisely \(E_{R,\eta}\) is the union of an event measurable off the edges internal to \(Q_R\) with probability at most \(e^{-c_\eta R^2}\), and an event of probability at most \(e^{-c_\eta R^{2+\kappa}}\) for some \(\kappa>0\). The latter need not be independent of the interior.

To prove this choose \(K\) so large that \(Ks>2\), with \(s\) the good-scale tail exponent of Dario–Gu (see (3) in the companion), and then choose a fixed integer \(\beta\) large in terms of \(K,\eta\). Let \(r_i=R\beta^i\), \(M=r_J\) the first of these radii at least \(R^K\). For the unit-current voltage \(u_M\) to \(S_M\), the oscillation on each \(S_{r_i}\) is uniformly bounded: the pinned Green potential has bounded annular oscillation as in the companion, and subtracting the harmonic exterior boundary values changes global oscillation by at most another fixed constant. By the same exit formula for squares, \(|R_M-\gamma\log M+K_0|\le C\) provided the Dario–Gu good scale is at most \(M\), since the Euclidean exit distance is between \(M\) and \(\sqrt2 M\) on \(S_M\).

On any shell, let \(h_i\) be voltage one on the inner boundary and zero on the outer boundary, harmonic inside the shell. Its current out of the inner boundary and into the outer boundary have nonnegative magnitudes of total charge \(1/A(r_i,r_{i+1})\) each. Testing the flux of \(u_M\) against \(h_i\) gives one, since the total flux through the inner boundary is one. Discrete summation by parts in \(h_i\) now writes \(A(r_i,r_{i+1})\) as the difference of two probability-weighted averages of \(u_M\) on the two boundaries. Thus it differs by at most \(2C\) from the difference of any chosen reference values there. In the core, \(R_R\) is \(u_M(0)\) minus the exit-law average of \(u_M\) on \(S_R\); this follows by subtracting the harmonic boundary extension. It differs by at most \(C\) from the corresponding reference voltage difference. The reference values telescope exactly, giving
\[
 \left|R_M-R_R-\sum_{i<J}A(r_i,r_{i+1})\right|\le C(2J+1).
\]
On all the shell good events (2), their sum differs from \(\gamma\log(M/R)\) by at most \(C_0J\). Since \(J\le (K-1)\log R/\log\beta+1\), the combined error is at most \(\eta\log R\) for large \(R\) by choosing \(\beta\) large, also absorbing the constant \(\mathbb E K_0\). The union of shell failures is off the edges internal to \(Q_R\) and has probability at most \(J C_\beta e^{-c_\beta R^2}\). The homogenization-scale failure is at most \(C e^{-c M^s}\le C e^{-cR^{Ks}}\). This proves (4) and its stated event decomposition.

## 3. Exact two-sign rates

Monotone comparison to constant resistance networks gives deterministically
\[
 \frac{r_{\min}}{2\pi}\log R-C\ \le R_R\le\
 \frac{r_{\max}}{2\pi}\log R+C .
\]
Here the homogeneous logarithm also follows by the pinned exit formula and the homogeneous potential kernel, with only a bounded square-boundary angular correction. The same proof bounds \(R_R\) below by \((r_{\max}-h)\log R/(2\pi)-C\) on the event \(D^+_{R,h}\) that every internal resistance of \(Q_R\) is at least \(r_{\max}-h\); the event \(D^-_{R,h}\) that all are at most \(r_{\min}+h\) gives the corresponding upper bound. These events have probability at least \(e^{-C_h R^2}\) by the definition of essential extrema and independence. Conditional on either event, the probability of failure in (4) tends to zero: the shell-event part is independent, and the stretched homogenization failure retains a vanishing bound after division by \(e^{-C_hR^2}\).

On the good event in (4), deterministically \(\pm F\le(d_\pm+\eta)\log R+C\). Take \(R=\lfloor\exp(t/(d_\pm+2\eta))\rfloor\) to get the upper tail bound \(e^{-c_\eta R^2}\). Conversely, on \(D^\pm_{R,h}\) and the good event, \(\pm F\ge(d_\pm-\eta-h/(2\pi))\log R-C\). Choose \(h/(2\pi)<\eta\) and \(R=\lceil\exp(t/(d_\pm-3\eta))\rceil\) with \(3\eta<d_\pm\); the lower probability is at least \(\tfrac12e^{-C_hR^2}\) for large \(t\). Sending \(\eta\downarrow0\) proves the first limit in (1). For independent copies, \(\Pr(\pm F>t/2)^2\) and \(2\Pr(\pm F>t/2)\) bound the sum tail below and above, giving the second limit.
