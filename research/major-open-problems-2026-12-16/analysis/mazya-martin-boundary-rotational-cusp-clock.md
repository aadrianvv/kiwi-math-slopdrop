# The Martin boundary of a rotational cusp: Maz’ya’s integral criterion

**Theorem.** Let \(n\ge3\), let \(\Omega\subset\mathbb R^n\) be bounded and connected, and suppose \(\partial\Omega\setminus\{O\}\) is \(C^2\). In a punctured neighborhood of \(O\), take spherical coordinates \((\rho,\tau,\omega)\) around a fixed axis, \(|\tau|<\pi/2\), \(\omega\in S^{n-2}\), and suppose the domain is
\[
       |\tau-\Psi(\rho)|<w_0(\rho)
\]
with all angles \(\omega\) allowed. Use logarithmic radial coordinates \(u=-\log\rho\), \(\psi(u)=\Psi(e^{-u})\), \(w(u)=w_0(e^{-u})\), and \(d(u)=\pi/2-|\psi(u)|\). Assume \(w>0\), \(w/d\to0\), \(|w'|+|\psi'|\to0\), and \(w(|w''|+|\psi''|)=O(1)\), with these derivatives in \(u\). Then the Martin fiber over \(O\) is a single minimal point if
\[
 \mathcal I=\int_0^{\rho_0}
       \frac{w_0(\rho)}{(\pi-2|\Psi(\rho)|)^2}\,\frac{d\rho}{\rho}
       =\infty .
 \tag{1}
\]
If \(\mathcal I<\infty\), the fiber is homeomorphic to \(S^{n-2}\), all its points are minimal, and approach to \(O\) at angular coordinate tending to \(\omega\) gives its corresponding Martin point. The conclusions require rotational symmetry only near \(O\).

**Scope and priority.** This proves the criterion (5.21) in [Maz’ya’s 2018 Problem 46, p.25](https://link.springer.com/content/pdf/10.1007%2Fs00020-018-2460-8.pdf#page=25), and the point/sphere and minimality assertions of Theorems 1–2 in [Maz’ya’s 1977 announcement, pp.27–29](https://www.mathnet.ru/eng/dan40320). The displayed integrals in both original PDFs have the radial factor \(\rho^{-1}\) (some text extraction drops it). The 1977 half-angular-width convention differs by a factor two; its printed small-slope and second-derivative bounds imply the logarithmic hypotheses above by the chain rule. The full quantified asymptotic reconstruction in its separate Theorem 3 is not claimed. [Murata (2005), Theorem 1.3](https://projecteuclid.org/journals/journal-of-the-mathematical-society-of-japan/volume-57/issue-2/Uniqueness-theorems-for-parabolic-equations-and-Martin-boundaries-for-elliptic/10.2969/jmsj/1158242064.pdf#page=7) proves the analogous split for Lipschitz graph horns at infinity with decreasing relative width, credits Aikawa–Murata and Ioffe–Pinsky for prior scopes, and calls Maz’ya's statements related announcements. [Murata (2002)](https://www.sciencedirect.com/science/article/pii/S0022123601939394) develops the general skew-product setting. The restrictions of the explicit graph-horn theorem do not cover all the original cusps by Kelvin inversion: e.g. \(d\asymp\rho^2\), \(w_0\asymp\rho^3\) or \(\rho^5\) gives an inverted horn whose cylindrical radius tends to zero, rather than to infinity. No monotonicity, fixed angular center, or such graph hypothesis is used below.

## 1. Straightening the logarithmic meridian

The logarithmic meridian is the planar graph strip \(\mathcal D=\{u>u_0,\ |v-\psi(u)|<w(u)\}\). In the one-point compactification it is a Jordan domain with two left corners and one boundary point at infinity. The Riemann mapping and the Jordan boundary extension give a conformal map to the straight half-strip \(\{s>0,\ -1<t<1\}\) taking the corners and infinity in order; write its coordinates \(s(u,v),t(u,v)\), with \(t=+1\) on the top wall, \(-1\) on the bottom. Its inverse followed by \(x+iy=e^{-u+iv}\) gives the physical meridian in cylindrical variables \((x,y)\), \(x=\rho\cos v\). Orientation reversal in this last map has no effect on metric dilation.

Uniformly over full cross-sections as \(u\to\infty\),
\[
    w\,t_v=1+o(1),\qquad w\,t_u=o(1).
 \tag{2}
\]
For proof, fix arbitrary \(u_j\to\infty\) and blow up about \((u_j,\psi(u_j))\) by the width \(w_j=w(u_j)\). On each compact horizontal interval in the new coordinates, the scaled boundaries converge to the two horizontal lines at heights \(\pm1\), in \(C^{1,\alpha}\) for every fixed \(0<\alpha<1\). Indeed the original slopes tend uniformly to zero, so \(w(u_j+w_j z)/w_j=1+o(1)\) on bounded \(z\)-intervals; the width-weighted second-derivative bound gives uniformly bounded scaled second derivatives there. The rescaled harmonic functions \(t\) are bounded by one and have constant specified data on the top and bottom. Local interior and boundary harmonic estimates on uniformly \(C^{1,\alpha}\) graph charts give subsequential \(C^1\) convergence, in flattened charts up to each wall. Every limit is the bounded harmonic function on the full infinite straight strip with side values \(\pm1\), hence is the vertical coordinate (the difference has bounded absolute value, vanishes on the sides, and planar Brownian motion hits a side a.s.). This proves (2) by contradiction, even for test points tending to either wall. The Cauchy–Riemann identities give \(s_u=t_v\) and \(s_v=-t_u\).

Put \(S(u)=s(u,\psi(u))\); \(S'(u)=(1+o(1))/w(u)>0\) eventually. Let \(U\) be its large-\(u\) inverse. The variation of \(s(u,v)\) across a cross-section is \(o(1)\) by (2). At fixed large \(s\), the width and pole distance are therefore comparable with \(w(U(s))\) and \(d(U(s))\): changing \(S\) by a bounded amount changes \(u\) by \(O(w(u))\), since \(S'\asymp1/w\) and \(w'\to0\); \(d\) is Lipschitz with local slope bounded by \(|\psi'|\), and \(w/d\to0\). The meridian metric dilation is comparable to \(\rho w(u)\), by (2); \(x=\rho\cos v\asymp\rho d(u)\). Consequently the coefficient
\[
 a(s,t)=\frac{|\mathrm D(x,y)/\mathrm D(s,t)|_{\mathrm{scale}}^{\,2}}{x(s,t)^2}
\]
is comparable, uniformly including near the walls, to
\[
 f(s)=\frac{w(U(s))^2}{d(U(s))^2}\longrightarrow0 .
 \tag{3}
\]
Here the numerator uses the conformal length scale squared, not its square as an area determinant. For \(|s-s'|\le2\), \(f(s)\asymp f(s')\) uniformly for large \(s\): the logarithmic slopes in \(s\) of \(w(U(s))\) and \(d(U(s))\) are bounded in absolute value by \(C|w'|\) and \(C|\psi'|w/d\), respectively, a.e. Finally \(S'\asymp1/w\) gives
\[
 \int^{\infty} f(s)\,ds \asymp \int^\infty \frac{w(u)}{d(u)^2}\,du
\]
at the level of tails, so divergence is exactly (1).

## 2. Strip diffusion and a positive-kernel comparison

Write \(m=n-2\), \(\nu=m(m-2)/4\). In cylindrical coordinates the Euclidean Laplacian is
\[
 \partial_x^2+\partial_y^2+(m/x)\partial_x+x^{-2}\Delta_{S^m}.
\]
Multiplying a harmonic function by \(W=x^{m/2}\) and using the conformal meridian coordinate yields the equation
\[
  (\partial_s^2+\partial_t^2+a(s,t)\Delta_{S^m}-\nu a(s,t))\,V=0.
 \tag{4}
\]
The positive \(W\), in these coordinates, solves \((\partial_s^2+\partial_t^2-\nu a)W=0\).

Let \(\phi(t)=\cos(\pi t/2)\), \(\alpha=\pi/2\), \(H(s,t)=e^{-\alpha s}\phi(t)\). Use the ground-state transform of flat Brownian motion by \(H\). Its two independent coordinates are \(S\) (standard Brownian motion with drift \(-\alpha\)) and \(T\) (Brownian motion in \((-1,1)\) conditioned by its first Dirichlet eigenfunction, or taboo diffusion). Write \(\mathbb E^Q_{s,t}\) for this law. For a deterministic level \(l\) below \(s\), put \(\tau_l=\inf\{r:S_r=l\}\), and
\[
       A_l=\int_0^{\tau_l} a(S_r,T_r)\,dr .
\]
Let \(B^\omega\) be independent standard spherical Brownian motion started at \(\omega\); its generator is \(\Delta_{S^m}/2\). If \(y_0\) is a Green pole outside the tail \(s>l\) and strictly separated from its reference cap, then
\[
 \frac{W(s,t)G_\Omega((s,t,\omega),y_0)}{H(s,t)}
  =\mathbb E^Q_{s,t}\!\left[
     e^{-\nu A_l/2} b_{y_0}(T_{\tau_l}, B^\omega_{A_l})\right],
 \qquad
 b_{y_0}(t,\theta)=\frac{W(l,t)G_\Omega((l,t,\theta),y_0)}{H(l,t)}.
 \tag{5}
\]
The function \(b_{y_0}\) is bounded and continuous, including the cap endpoints \(t=\pm1\), by local \(C^2\) boundary regularity and the nonzero conformal derivative on each finite smooth side segment. It is strictly positive, including there by the Hopf lemma. For later use (5) also applies to positive cap data or bounded harmonic functions which vanish on the other boundary, with the same normalization. To justify (5) probabilistically, ordinary killed Brownian motion represents the Green function near the tip by its cap values since the pole is outside and the tip is polar. After the meridian time change, its planar part is the \(W\)-transform of the flat Schrödinger diffusion with potential \(\nu a/2\), and conditional on the meridian path the angular part runs at clock \(A_l\). The \(H\)-transform removes the flat lateral killing and makes the coordinates independent. These changes can first be performed before reaching a finite right level, with all geometric coefficients bounded away from the singular tip, using the stopped Feynman–Kac/change-of-measure identity. The event of hitting the cap before the sides is the increasing union of events doing so without first reaching that right level; monotone convergence for positive cap data gives (5), even when \(\nu<0\). The same formula for the tail truncated at another cap uses only its local rotational geometry.

Take \(l\) a large integer so \(|\nu|a(s,t)/2\) is uniformly small for \(s\ge l\). On each integer descent \(k\to k-1\), define the meridian kernel
\[
 K_k(t,du)=\mathbb E^Q_{k,t}[e^{-\nu A_{k-1}/2};\ T_{\tau_{k-1}}\in du].
\]
Let \(\pi(du)=\phi(u)^2du\), which is a probability on \((-1,1)\) and is invariant for \(T\). There exist constants \(0<c<C<\infty\), independent of \(k,t\), such that
\[
        c\,\pi(du)\le K_k(t,du)\le C\,\pi(du).
 \tag{6}
\]
In fact the taboo heat kernel, relative to \(\pi\), is bounded by \(C(1+r^{-3/2})\) for time \(r>0\), and is bounded below by a positive constant after a fixed time. This follows from the sine eigenfunctions \(\phi_j\) for \((-1,1)\), \(|\phi_j/\phi|\le j\), and the transformed expansion with factors \(\exp[-(\lambda_j-\lambda_1)r/2]\). The independent hitting time for a one-unit descent of \(S\) has density \((2\pi r^3)^{-1/2}\exp[-(1-\alpha r)^2/(2r)]\). Bound the exponential weight above by \(e^{\varepsilon r}\) for small fixed \(\varepsilon<\alpha^2/2\) and integrate the heat upper bound. For a lower bound restrict this hitting time to a fixed finite interval of sufficiently large times and use \(e^{-\varepsilon r}\). This proves (6).

Define the positive angle-independent reference function
\[
 D(s,t)=\mathbb E^Q_{s,t}e^{-\nu A_l/2},\qquad R(s,t)=H(s,t)D(s,t)/W(s,t).
\]
It is finite and positive: at the base \(l\) its original cap value is \(H/W\), bounded and nonnegative, and (5)'s stopped argument applies to the expectation of those cap values. At integer \(j>l\), (6) implies \(\sup_tD(j,t)/\inf_tD(j,t)\le C/c\). For a cap function \(b(t)\) at any integer \(j\ge l\), with \(|b/D(j,\cdot)|\) bounded, the ratio
\[
 P_b(s,t)=\frac{\mathbb E^Q_{s,t}[e^{-\nu A_j/2}b(T_{\tau_j})]}{D(s,t)}
\]
converges uniformly in \(t\) to a constant as \(s\to\infty\). At integer \(k\) this ratio is obtained from its values at \(k-1\) by the probability kernel \(K_k(t,du)D(k-1,u)/D(k,t)\). By (6) it has common mass at least \(c/C\) of the probability proportional to \(D(k-1,u)\pi(du)\). Thus the range intervals are nested, and their lengths contract geometrically. Noninteger starting levels give a convex average of the next lower integer's values, by first hitting that level. This convergence is uniform over cap functions with the same bound on \(|b/D(j,\cdot)|\).

We will use the reference law \(\mathbb P^*_{s,t;j}\) for the meridian path up to \(\tau_j\): its density relative to \(Q\) is
\[
     e^{-\nu A_j/2} D(j,T_{\tau_j})/D(s,t).
 \tag{7}
\]
Spherical motion remains independent conditional on the clock. For a Green pole outside the deeper tail \(s>j\), the normalized kernel \(G_\Omega/R\) is the expectation, under (7), of \(b_{y_0}(T_{\tau_j},B^\omega_{A_j})/D(j,T_{\tau_j})\), with the cap function as in (5) at \(j\).

## 3. Divergent and convergent angular clocks

The occupation density on the full line of Brownian motion with drift \(-\alpha\) from \(s\) is \(\alpha^{-1}\exp[-2\alpha(y-s)_+]\) at \(y\): this follows from the one-dimensional drifted Brownian transition densities, or by hitting \(y\) and then computing occupation from \(y\). Stopping at a lower level only reduces it. Consequently
\[
 \mathbb E^Q_{s,t} A_j
 \le C_0\left(1+\int_j^s f(y)\,dy\right),\qquad
 \sup_{s\ge j,t}\mathbb E^Q_{s,t} A_j\le C_0\int_j^\infty f(y)dy
 \ \text{if this is finite}.
 \tag{8}
\]

**Divergent integral.** With \(j\) fixed sufficiently large, \(A_j\to\infty\) in probability under (7), uniformly in the initial \(t\), as \(s\to\infty\). For a proof, in each successive descent \(k\to k-1\) of \(S\) there is a fixed positive probability \(p_0\) it stays within \(1/2\) of \(k\) for a fixed time \(r_0>0\). Define this event using only the descent interval (it fails if the descent finishes before \(r_0\)); the events are independent by the strong Markov property. On it the clock contribution is at least \(c_0 f(k)\) using (3) and the local comparability of \(f\). Hence, for any fixed \(M>0\), after enlarging \(j\) to ensure \(M c_0 f(k)\le1\),
\[
 \mathbb E^Q e^{-M A_j}
 \le \prod_{k=j+1}^{\lfloor s\rfloor}(1-p_0(1-e^{-M c_0f(k)}))
 \le C_M\exp\!\left[-c_1 M\int_j^s f\right]
\]
with \(c_1>0\) independent of \(M\). The denominator of (7) is at least \(\inf_uD(j,u)\exp[-|\nu|\mathbb E^Q A_j/2]\) by Jensen. On \(A_j\le L\) the numerator is at most \(e^{|\nu|L/2}\sup D(j,\cdot)\). Markov's bound \(Q(A_j\le L)\le e^{ML}\mathbb E^Q e^{-M A_j}\), and (8) with \(M\) large, give the assertion for every fixed \(L\). The spherical heat kernel converges to uniform measure uniformly in the starting angle. Thus in (5)–(7) one can replace the cap data by their angular average with error \(o(1)\) uniformly in \(t,\omega\). The ratio comparison of §2 gives a constant limit \(G_\Omega/R\) for every pole \(y_0\). It is strictly positive since \(b_{y_0}/D(j,\cdot)\) has a positive lower bound on the cap. All Green ratios therefore converge to the same Martin kernel.

**Convergent integral.** Let \(\epsilon_j=\int_j^\infty f\to0\). From (8), the strong Markov property gives \(\sup \mathbb E^Q A_j^r\le r!(C_0\epsilon_j)^r\) for positive integers \(r\) (iterate the integrated remaining occupation). In particular for fixed \(\gamma\), \(\mathbb E^Q[A_j e^{\gamma A_j}]\le C_\gamma\epsilon_j\) uniformly for \(j\) large. Using (6) to compare the largest to the smallest \(D(j,t)\), and Jensen in the denominator of (7), gives
\[
       \sup_{s\ge j,t}\mathbb E^*_{s,t;j}A_j\le C\epsilon_j\longrightarrow0 .
 \tag{9}
\]
Fix a pole \(y_0\) and a first reference cap \(j_0\) outside the pole. The family \(G_\Omega/R\) on all deeper cross-sections has a common angular modulus of continuity: (7) represents it as an average of \(b_{y_0}/D(j_0,\cdot)\) acted on by spherical heat semigroups, which preserve any rotational modulus. By (9) and continuity of spherical Brownian motion, replacing the angle at the first crossing of \(j\) by the initial angle incurs an error \(\delta_j\to0\) uniformly in \(s\ge j,t,\omega\). For fixed \(j\), the resulting expression has a limit as \(s\to\infty\) uniformly in \(t,\omega\), by the scalar ratio comparison of §2 applied to the cap function \(b(\cdot,\omega)=D(j,\cdot)(G_\Omega/R)(j,\cdot,\omega)\). These limits, as \(j\to\infty\), are uniformly Cauchy as functions of \(\omega\) by the errors \(\delta_j\). Consequently \(G_\Omega/R\) converges uniformly over transverse positions and angles to a continuous family of positive kernels \(k^\Omega_\omega(y_0)\). Positivity holds by the positive lower bound of \(b_{y_0}/D(j_0,\cdot)\).

In both cases these are Martin limits after dividing by the value at a single reference pole. Convergence on compact sets of poles follows from interior Harnack estimates and equicontinuity: for \(x\) deep in the tail the normalized positive Green functions as functions of \(y\) are harmonic on such compact sets, and their values at a reference point stay positive and bounded. The arguments work in any bounded domain having this rotational tail, with no assumption on the symmetry of its cap data.

## 4. Distinctness, localization, and minimality

First work in the bounded, globally rotational tail domain \(V=\{s>l\}\subset\Omega\), with Dirichlet condition also on the artificial cap. It is smooth off \(O\) except for the Lipschitz transverse cap corners. Use the same reference \(R\) and denote its limiting Green functions by \(k^V_\omega\). Choose an interior orbit \(y(\xi)\) with \(\xi\in S^m\) and fixed meridian coordinates. Let \(\sigma\) be normalized spherical measure. By rotation invariance
\[
 \int k^V_\omega(y(\xi))\,d\sigma(\xi)=A_0>0
\]
independently of \(\omega\). In the convergent case we also have
\[
       \int k^V_\omega(y(\xi))\,\xi\,d\sigma(\xi)=A_1\omega,\qquad A_1>0 .
 \tag{10}
\]
To verify strict positivity, for a unit vector \(\zeta\) integrate the original Green kernel in the pole angle against \(\xi\cdot\zeta\). It equals \(\omega\cdot\zeta\) times a strictly positive meridian function, since the spherical semigroup on the first harmonic contributes \(e^{-\lambda A/2}>0\) and the resulting meridian Green kernel is the positive killed kernel with that additional nonnegative killing. Positivity follows also by restricting to paths in a compact connected meridian subdomain. Its cap data at any fixed deeper \(j\) are \(q(t)\,\omega\cdot\zeta\), with \(q>0\) in the interior. The scalar coefficient after normalization is \(\mathbb E^*[q(T_{\tau_j})e^{-\lambda A_j/2}/D(j,T_{\tau_j})]\). Choose \(j\) large enough for (9). The final transverse landing is in a fixed interior interval with probability bounded below uniformly in \(s\ge j+1,t\), by the common mass in (6) and the reference transform (7). By the uniform finite mean in (9), for some fixed \(L\) this happens jointly with \(A_j\le L\) with probability bounded below. Thus the limiting coefficient in (10) is positive. The two linear statistics distinguish the directions even projectively, and imply the convex-extremality statement: if \(k^V_\omega=\int k^V_\xi\,d\mu(\xi)\) for any finite positive measure, then \(\mu\) has mass one and barycenter \(\omega\), so \(\mu=\delta_\omega\).

There is a local transfer of these assertions even if \(\Omega\) is only rotational near its tip. For \(x,y\in V\), the strong Markov decomposition is
\[
 G_\Omega(x,y)=G_V(x,y)+
    \mathbb E_x[G_\Omega(X_{\tau_V},y);\ X_{\tau_V}\text{ on the cap}].
\]
After dividing by \(R(x)\) and taking the directional limit, the second term is a function \(B_\omega(y)\) bounded uniformly in \(\omega\) and \(y\) near the tip. Indeed \(y\) in a deeper tail is uniformly separated from the cap and its endpoints. The Green function on the cap, seen as data in its first variable, is uniformly bounded and vanishes linearly at its two smooth-side intersections, by local boundary gradient estimates. Therefore the adjusted cap data \(WG_\Omega/H\) are uniformly bounded at level \(l\), and (7) with \(D(l,\cdot)=1\) proves the assertion. For each fixed \(y\in V\) the same limit exists by §3, since its distance from the cap is positive. We have \(k^\Omega_\omega=k^V_\omega+B_\omega\) on \(V\).

The functions \(k^V_\omega\) vanish continuously at all boundary points of \(V\) except \(O\), uniformly in the angular parameter on compact portions of that boundary; the local boundary Harnack estimate on its smooth or Lipschitz-corner patches gives this for the normalized Green limits. A bounded harmonic function on \(V\) which vanishes there is zero, since bounded-domain Brownian motion exits a.s. and does not hit the single point \(O\). It follows that any identity \(k^\Omega_\omega=\int k^\Omega_\xi\,d\mu(\xi)\) with finite positive \(\mu\) transfers to the same identity for \(k^V\): the difference of those \(k^V\)'s is bounded near \(O\) by the \(B\) bound and has zero data elsewhere. By (10), \(\mu=\delta_\omega\). In particular the global directional limits are distinct up to positive factors (apply this to a multiple of a point mass). Angular compactness and the uniform limit of §3 now identify the entire fiber homeomorphically with \(S^m\).

For minimality, the kernels obtained at \(O\) vanish continuously on each smooth boundary patch away from \(O\), again by the local boundary Harnack estimate and the normalized positive Green limits. The ordinary boundary point \(z\ne O\) instead has its usual Poisson Martin kernel by smooth boundary regularity. A nonnegative harmonic function dominated by a tip kernel has Martin representing measure supported on the tip fiber. For clarity, on a compact interior portion \(F\) of any smooth boundary patch, integrate the function on a parallel patch at inward distance \(\varepsilon\). Its uniform zero boundary trace makes this integral tend to zero. For each \(z\in F\), the integral there of its normalized Poisson kernel is bounded below uniformly: use an interior tangent ball of uniformly positive radius at \(z\), and inward-normal comparison of its Green function with that of \(\Omega\). At parallel points within \(O(\varepsilon)\) of \(z\) the resulting Poisson lower bound is \(c\varepsilon^{1-n}\), on a set of surface area \(\gtrsim\varepsilon^{n-1}\). Integrating the nonnegative Martin representation then forces zero representing mass on \(F\). Exhausting the boundary away from \(O\) gives the support assertion.

In the divergent case the tip fiber is a singleton, so domination implies proportionality. In the convergent case, a decomposition of a tip kernel as a sum of two nonnegative harmonic functions would give a finite positive measure on the raw kernels \(k^\Omega_\xi\). This is equivalent to the usual basepoint normalization because their values at the chosen reference pole are continuous and strictly positive on the compact sphere. The preceding transfer and (10) force all mass onto the corresponding direction, and hence proportionality again. This proves minimality and the claimed fiber classification. Since the rest of the Euclidean boundary is smooth, (1) also gives exactly the case where the Martin and Euclidean compactifications agree.
