# Positive second-order terms for small Brownian convex hulls

Let \(K_1\) be the convex hull of standard Brownian motion on \([0,1]\) from 0 in \(\mathbb R^d\), \(d\ge2\), or of the Brownian bridge \(0\to0\). For each \(1\le j\le d\), put \(R_j=(V_j(K_1)/V_j(B^d))^{1/j}\), where \(V_j\) is the intrinsic volume, and write \(\lambda=\lambda_1(B^d)\) for the first Dirichlet eigenvalue of \(-\Delta\). Set \(\alpha=(d-1)/(d+1)\). There are \(0<c<C<\infty\) such that, for all sufficiently small \(r\),
\[
 -\frac{\lambda}{2r^2}+c r^{-2\alpha}
 \ \le\ \log\Pr(R_j\le r)\
 \le\ -\frac{\lambda}{2r^2}+C r^{-2\alpha}.                               \tag{1}
\]
The lower coefficient can be taken arbitrarily close to
\[
             \lambda\,\Gamma(1+2/(d+1))
              \left[\frac{c_d\lambda}{d\kappa_d}\right]^{-2/(d+1)},
 \qquad       c_d=\frac{2^{(d+1)/2}\kappa_{d-1}}{d+1}.                    \tag{2}
\]
In particular the correction is not a mere polynomial prefactor in the probability. Equivalently for the Laplace transform there are \(0<c'<C'<\infty\) such that
\[
 c' z^{2\alpha/3}\le
 \log\mathbb E e^{-zR_j}+\tfrac32\lambda^{1/3}z^{2/3}
 \le C' z^{2\alpha/3}\qquad(z\text{ sufficiently large}).                 \tag{3}
\]
Neither assertion evaluates the exact second coefficient. In the plane \(R_1\) is the perimeter divided by \(2\pi\), \(R_2\) is \(\sqrt{\mathrm{area}/\pi}\), and the respective log-correction powers in (1), (3) are \(r^{-2/3}\), \(z^{2/9}\).

**Prior scope.** [Goldman (1998)](https://projecteuclid.org/journals/annals-of-probability/volume-26/issue-4/Sur-une-conjecture-de-D-G-Kendall-concernant-la-cellule/10.1214/aop/1022855880.pdf#page=1) obtained the leading logarithmic Laplace asymptotic for the planar perimeter. [Mukherjee–Smith (2024), §II.A.2, (15)–(16)](https://arxiv.org/pdf/2311.08193#page=6) identify the leading left-tail exponents for planar area and perimeter by the optimal confinement argument, and their [§IV.A, (50)–(51)](https://arxiv.org/pdf/2311.08193#page=10) gives that prediction for higher-dimensional volume and surface area. The new claim here is the positive **order** of the correction, including the rigorous upper control over the continuum of possible hulls. This is different from the [conditioned-cap and Hausdorff laws](../s0203-goldman-confined-brownian-hull-all-ball-gumbel/goldman-confined-brownian-hull-sharp-hausdorff-and-parabolic-limit.md) used for the lower bound. No diameter analogue is claimed.

## Lower bound: a ball slightly bigger than the target radius

Brownian scaling makes the event \(V_j(K_T)\le V_j(B^d)\) at duration \(T=r^{-2}\); here \(K_T\) denotes the unconditioned hull. The normalized first intrinsic volume \(W=V_1/V_1(B^d)\) is the average support function. The Alexandrov–Fenchel inequalities give \((V_j/V_j(B^d))^{1/j}\le W\) for every \(j\). Put \(p=(d+1)/2\), and \(\mu=\Gamma(1+1/p)(c_d\lambda/(d\kappa_d))^{-1/p}\).

Confine the path to the centered ball of radius \(s=1+bT^{-1/p}\), with fixed \(0<b<\mu\). Conditional on this event the hull divided by \(s\) is the unit-ball conditioned hull at duration \(T/s^2\). The companion's mean-width law (2), and its unit-ball identity \(|\partial_n\phi|^2=2\lambda/(d\kappa_d)\), give
\[
 (T/s^2)^{1/p}(1-W(K_T/s))\longrightarrow\mu
 \quad\text{in conditional probability}.
\]
It follows that \(W(K_T)\le1\) with conditional probability \(1-o(1)\). The centered ball survival probability is \(\exp[-\lambda T/(2s^2)+O(1+\log T)]\) from its first heat term, for motion and bridge (the bridge free-density division accounts for the allowable logarithm). The extra \(1-o(1)\) factor is for the full continuously sampled hull, not a finitely tested approximation. Since \(1-1/p=\alpha>0\), expanding \(s^{-2}\) gives the lower correction \((\lambda b+o(1))T^\alpha\). Let \(b\uparrow\mu\) to obtain the stated lower coefficient.

## Upper bound: thin hulls and metric entropy

First fix a large constant \(L\). The event that the hull has diameter \(>L\) but \(V_j\le V_j(B^d)\) costs a strictly larger leading exponent, for sufficiently large \(L\). For \(j=1\) it is impossible once \(L\) is large, by monotonicity of the first intrinsic volume on segments. For \(j\ge2\), let \(a_1\ge\cdots\ge a_d>0\) be the semiaxes of a John ellipsoid of the hull. The hull is full dimensional almost surely, by the density of positions at \(d\) fixed distinct interior times together with the starting point. John's containment gives \(a_1\ge\operatorname{diam}(K_T)/(2d)\) and smallest width at most \(2d a_d\). The \(j\)-ellipsoid on the first \(j\) principal directions lies in the hull and has \(j\)-volume at least \(\kappa_j a_1 a_d^{j-1}\), which is at most \(V_j(K_T)\) by monotonicity. The smallest width is therefore at most \(w_L=C_{d,j} L^{-1/(j-1)}\).

With probability cost \(O(e^{-c_d A^2 T})\) we can discard paths reaching distance \(A T\), by the Gaussian reflection bound in each coordinate for motion; for the bridge write it in law as \(B_t-(t/T)B_T\) and use twice the same supremum. Choose \(A\) large. A path in a slab of width \(w_L\) has all projections on the slab normal in \([-w_L,w_L]\), since the slab contains the start 0; thus no uncontrolled offset search is needed. A spherical net of mesh \(w_L/(A T)\) needs at most \(O_L(T^{d-1})\) points and supplies one direction with all projections in \([-2w_L,2w_L]\). The one-dimensional killed interval bound for that projection is \(O_L((1+\sqrt T)e^{-\pi^2T/(32w_L^2)})\), for motion and for a bridge, by the first Dirichlet eigenvalue and the free transition density in the latter case. Choose \(L\) so large that these thin and far events have total probability \(O(e^{-(\lambda/2+c_0)T})\).

It remains to consider hulls of diameter at most \(L\), contained in the fixed \(L\)-ball (they contain 0). The [Bronshtein metric-entropy theorem, §2, Theorem 3 and Remark 1](https://www.personal.soton.ac.uk/cz1y20/Reading_Group/ep-2022/week2/epsilon-entropy%20of%20convex%20sets%20and%20functions.pdf#page=4) gives an \(\varepsilon\)-net of at most \(\exp(C_L\varepsilon^{-(d-1)/2})\) convex sets. Choose the centers within the required class \(V_j\le V_j(B^d)\), at the price of a fixed factor in net mesh, by choosing one member in each occupied covering ball of half the required mesh. If a realization is within distance \(\varepsilon\) of a center, it is strictly inside the center plus \(2\varepsilon B^d\). These inflated domains \(U\) all satisfy \(V_j(U)\le V_j(B^d)+C_L\varepsilon\): use Kubota's formula and the ordinary Steiner polynomial in each bounded \(j\)-dimensional projection. By Alexandrov–Fenchel and Faber–Krahn,
\[
   \frac{|U|}{|B^d|}\le (1+C_L\varepsilon)^{d/j},
   \qquad \lambda_1(U)\ge\lambda(1+C_L\varepsilon)^{-2/j}.
\]
Smoothing at time 1 by the killed heat kernel and bounding its \(L^2\) norm by the free Gaussian gives a uniform survival upper bound \(C_L e^{-(T-1)\lambda_1(U)/2}\); smooth at both endpoints for the bridge and divide by its free kernel, giving at most an extra \(O(T^{d/2})\) factor and two units instead of one. In either case apply the lower bound on \(\lambda_1(U)\) inside the exponential, so no upper eigenvalue bound on thin inflated net members is required. Union over the net yields log probability at most
\[
        -\lambda T/2+C_L T\varepsilon+C_L\varepsilon^{-(d-1)/2}+O_L(\log T).
\]
Choose the balanced mesh \(\varepsilon=T^{-2/(d+1)}\) and add the exponentially negligible thick-radius complement just controlled. This proves the upper bound in (1).

## Laplace transform

The optimal point for \(zr+\lambda/(2r^2)\) is \(r_0=(\lambda/z)^{1/3}\), with value \(\tfrac32\lambda^{1/3}z^{2/3}\). For the lower bound in (3) use \(e^{-zr_0}\Pr(R_j\le r_0)\). For the upper use \(z\int_0^\infty e^{-zr}\Pr(R_j\le r)\,dr\). On \(r\in[r_0/2,2r_0]\) the correction in (1) is at most \(C r_0^{-2\alpha}\). For small \(r\) outside that interval absorb the correction into an arbitrarily small fixed fraction of \(\lambda/(2r^2)\); the remaining exponent then strictly exceeds the leading saddle value by a fixed multiple of \(z^{2/3}\). The integral over radii bounded away from zero is exponentially smaller still. The logarithm of the polynomial integration factor is negligible relative to \(r_0^{-2\alpha}\). This proves (3).
