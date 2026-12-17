# Infinitely many isolated interior critical points of a planar Neumann eigenfunction

**Theorem (answer to Judge–Mondal).** There is a bounded simply connected Euclidean planar domain with \(C^1\) boundary and a real Neumann Laplace eigenfunction at eigenvalue \(1\) whose interior critical set is infinite and discrete. In particular all its interior critical points are isolated.

Judge and Mondal ask exactly for a bounded Lipschitz planar domain with infinitely many isolated interior critical points of a Neumann eigenfunction in the introduction to [*Some remarks on critical sets of Laplace eigenfunctions*, arXiv:2204.11968](https://arxiv.org/abs/2204.11968) (journal 2025). Their second-eigenvalue theorem concerns polygons and is not contradicted. Buhovsky–Logunov–Sodin [arXiv:1811.03835](https://arxiv.org/abs/1811.03835) achieve infinitely many interior critical points by changing a metric on a torus, not on a flat Euclidean domain. The separate strictly convex disk perturbation with infinitely many *boundary* extrema does not answer this question; the construction below puts the oscillating ridge in the interior, and places the boundary through its limit point along the transverse strong stable direction. No claim of convexity, index two, or \(C^\infty\) boundary is made here.

## 1. An exact perturbation flat at one point

Use coordinates \(p=(0,0)\) and \(\zeta=y+ix\). Fix a small angular margin \(\delta>0\), let \(0<\alpha<1/2\), and choose \(\phi>0\) small enough that \(\phi+\alpha(\pi/2+2\delta)<\pi/2\). On \(|\arg\zeta|<\pi/2+2\delta\), \(0<|\zeta|<12\), put
\[
 f_\rho(\zeta)=\exp\!\big(-e^{i\phi}(\rho/\zeta)^\alpha\big),\qquad \rho>0.
\]
For fixed \(\rho>0\) this seed is flat at zero on the closed smaller sectors, and its modulus increases along every ray from zero. For a bounded holomorphic \(g\) on \(|\zeta|<12\) let \(I\) denote the complex primitive from zero along the ray, and set
\[
 {\cal T}(g f_\rho)(\zeta,\bar\zeta)
    =\sum_{j\ge0}\frac{(-1/4)^j}{j!}\bar\zeta^j I^j(g f_\rho)(\zeta).       \tag{1}
\]
As in the independent disk construction, the bound
\(|I^j(gf_\rho)(\zeta)|\le C|\zeta|^j|f_\rho(\zeta)|/j!\) and termwise differentiation show that the real part solves \((\Delta+1)w=0\) in the sector. It is flat at zero with every derivative, and
\[
 {\cal T}(g f_\rho)=g(\zeta)f_\rho(\zeta)+O(|\zeta|^2|f_\rho(\zeta)|),
 \qquad |\nabla{\cal T}(g f_\rho)|\le C_\rho|\zeta|^{-\alpha-1}|f_\rho(\zeta)|.  \tag{2}
\]
Multiply by smooth angular and radial cutoffs equal to one on \(|\arg\zeta|\le\pi/2+\delta\), \(|\zeta|\le10\), and supported in the larger sector and \(|\zeta|<12\); extend by zero. This is an ambient \(C^\infty\) function \(w\), flat at \(p\), with (1)–(2) on the smaller sector.

We need a specific reference \(v\) to control the shape well away from zero. For any real-entire Fourier-polynomial solution \(v\) of \((\Delta+1)v=0\), let \(V(\zeta,\eta)\) be its entire complexification in the independent variables \(\zeta=y+ix,\eta=y-ix\). Take
\[
 g(\zeta)=2V(\zeta,0)-V(0,0).
\]
Then \(\Re{\cal T}g=v\) on the real slice: the complexification of \(\Re{\cal T}g\) equals \(V\) on both axes \(\eta=0\), \(\zeta=0\) by the real symmetry of \(V\) and \(I^jg(0)=0\) for \(j\ge1\); the equation \(4\partial_\zeta\partial_\eta V=-V\) then gives identical Taylor coefficients. Here \({\cal T}g\) is (1) with \(f_\rho\) replaced by 1. In the smaller sector, \(w\to v\) in \(C^m\) on compact subsets away from zero as \(\rho\downarrow0\), for each finite \(m\). To see this, split each radial integral at a small fraction of the radius to get uniform convergence of the primitives on compact sets using \(|f_\rho|\le1\), then use locally uniform holomorphic convergence for the derivatives; the outer series and all fixed derivatives have factorial tails uniformly on slightly larger compact sets. This is the key simultaneous flatness and away-from-\(p\) approximation.

## 2. The guiding rectangular flow

Write \(a_0=\sqrt3/2\), and choose a small constant \(A>0\). The reference solution is
\[
 v(x,y)=-\cos y+A\cos(a_0x)\sin(y/2).
\]
Set \(U(x,y)=\cos x+\varepsilon w(x,y)\) with \(w\) from §1 for this \(v\), and list choices in the order: fixed small angular margin \(\delta\); small fixed height \(\eta>0\) and side tube width \(b>0\); sufficiently small \(A\) relative to \(\eta,b\); then sufficiently small \(\rho>0\); finally sufficiently small \(\varepsilon>0\). Choose \(\eta\) small so all \(|x\mp\pi|\le 2b\), \(-\eta\le y\le2\pi+\eta\) lie in the smaller sector, with radial cutoff one. All uses of \(C^2\) approximation away from \(p\) below concern these two tubes and a small fixed neighborhood of \((0,2\pi)\).

At \(x=0\), the zero of \(v_y\) near \(2\pi\) is
\(y_q^0=2\pi+A/2+O(A^2)\).
At each \(x=\sigma\pi\), \(\sigma=\pm1\), its zeros near 0 and \(2\pi\) are respectively
\[
 y_-^0=-(A/2)\cos(a_0\pi)+O(A^2)>0,\qquad
 y_+^0=2\pi+(A/2)\cos(a_0\pi)+O(A^2)<2\pi.
                                                               \tag{3}
\]
These expansions use \(v_y=\sin y+(A/2)\cos(a_0x)\cos(y/2)\) and simple roots at \(A=0\). In the low band \([-\eta,\eta]\) and high band \([2\pi-\eta,2\pi+\eta]\) in both side tubes, \(v_{yy}\) is positive and bounded below. In the low band \(\sigma v_{yx}<0\), and in the high band \(\sigma v_{yx}>0\): this follows from \(a_0\pi\in(\pi/2,\pi)\) and
\(v_{yx}=-(A a_0/2)\sin(a_0x)\cos(y/2)\). By making the fixed side tubes narrow and the \(C^2\) approximation of \(w\) sufficiently close, all of these signs, uniform lower bounds, and the strict inequalities \(0<y_-^0\), \(y_+^0<2\pi<y_q^0\) persist for the corresponding nearby zeros specified below. In particular \(w_y(x,-\eta)<0\) and \(w_y(x,2\pi+\eta)>0\) in the respective side tubes.

**Side graphs.** For each side, extend the perturbation smoothly to a long periodic \(y\)-cylinder by cutting it off outside \((-\eta-1,2\pi+\eta+1)\), leaving it unchanged on a neighborhood of the desired \(y\)-range. The gradient flow of \(\cos x\) there has the normally repelling circle \(x=\sigma\pi\) of equilibria, with normal rate \(+1\) and zero tangential rate. Compact normal hyperbolicity persistence gives an invariant \(C^2\) graph \(x=X_\sigma(y)=\sigma\pi+o_{C^2}(1)\) as \(\varepsilon\to0\); only its original \(y\)-range is used. This is the usual Fenichel theorem as in the disk construction; the reference time-one normal multiplier is \(e\), tangent multiplier 1. On this graph the roots of \(w_y(X_\sigma(y),y)=0\) in the low and high bands are unique, denoted \(y_{\sigma,-}\) and \(y_{\sigma,+}\). Their inequalities follow from (3), the \(C^2\) approximation, and small \(\varepsilon\).

**Central stable curves.** \(p\) is still an equilibrium with Hessian \(\operatorname{diag}(-1,0)\), because \(w\) is flat there. Its one-dimensional strong stable manifold for \(\nabla U\) has tangent horizontal. There is also an equilibrium \(q\) near \((0,2\pi)\), with \(q_x=O(\varepsilon)\) and \(q_y\) close to \(y_q^0>2\pi\). Indeed solve \(U_x=0\) there by the implicit function theorem and solve \(w_y=0\) on that graph by \(v_{yy}>0\), approximation and the same theorem. The Hessian at \(q\) has a strong eigenvalue near \(-1\) and weak positive eigenvalue of order \(\varepsilon\) (the Schur complement is \(\varepsilon w_{yy}+O(\varepsilon^2)>0\)). Its one-dimensional strong stable manifold is its ordinary stable manifold. These strong stable manifolds converge near their roots to horizontal segments as \(\varepsilon\to0\), even at the weak zero limit: the local strong stable theorem only needs a uniform gap between the strong eigenvalue near \(-1\) and the remaining eigenvalue near 0 (use a fixed weighted rate, e.g. \(1/2\)). Equivalently, in local strong/weak coordinates, prescribe the strong coordinate \(x_0\) and solve the forward stable path using the variation-of-constants integral from 0 to \(t\) in the strong variable and from \(\infty\) to \(t\) in the weak variable, a contraction on trajectories with norm \(\sup_{t\ge0}e^{t/2}|(x(t),y(t))|\) after restricting to a small neighborhood. This also gives the local \(C^2\) graph at \(p\), with \(h_-(0)=h'_-(0)=0\) for its \(y=h_-(x)\).

Continue both branches of each strong stable curve under **backward** flow. Away from central and side tubes, its \(x\)-velocity is \(\sin x+O(\varepsilon)\), fixing the direction towards the appropriate side and uniformly bounded away from zero on closed subintervals. Its \(y\)-velocity is \(O(\varepsilon)\) there. Therefore the two curves remain horizontal up to \(o(1)\) through the central rectangle and reach the lines \(x=\sigma(\pi-b)\). The branch from \(p\) enters its side tube at \(y=o(1)<y_{\sigma,-}\), in the low band; the branch from \(q\) enters at \(y=q_y+o(1)>y_{\sigma,+}\), in the high band. In the middle these curves are two disjoint graphs across \(x\) (via the local stable graph at each root and the fixed sign of the middle \(x\)-velocity).

## 3. The joins, with no cusp

In a fixed side tube let \(d=\sigma(X_\sigma(y)-x)\) be the positive horizontal gap from the inner side to its invariant graph. For the backward flow \((\dot x,\dot y)=(-U_x,-U_y)\) one has exactly
\[
 \dot d=\sigma(U_x-X'_\sigma U_y)=-a(x,y)d,\qquad
  1/2\le a(x,y)\le C .
                                                               \tag{4}
\]
Indeed \(U_x-X'_\sigma U_y=0\) on the graph and its \(x\)-derivative is bounded below by \(1/2\) throughout the tube by \(-\cos x>0\) there and smallness in \(C^2\). Thus the branches cannot hit the side graph in finite time and cannot leave the side tube towards its inner \(x\)-edge: their initial gap is \(b+o(1)\), the available width is \(2b+o(1)\), and \(d\) decreases. A low-band trajectory stays above \(-\eta\) and a high-band trajectory below \(2\pi+\eta\) by the signs of \(-w_y\) there.

For the lower branch put \(D=y_{\sigma,-}-y>0\); for the upper branch put \(D=y-y_{\sigma,+}>0\). In both cases, as long as the trajectory is in its fixed band,
\[
 \dot D=-\varepsilon B(y) D+\varepsilon E(x,y)d,\qquad
 0<c\le B(y)\le C,\quad 0<E(x,y)\le C.                       \tag{5}
\]
The \(B\) term is the derivative average of \(w_y(X_\sigma(y),y)\), positive in both bands; for \(E\) compare \(w_y(x,y)\) with its value on the graph using the low/high \(w_{yx}\) signs and \(x-X_\sigma(y)=-\sigma d\). In particular \(D>0\) persists, so the other band boundary cannot be reached either. Equations (4)–(5) show \(d\to0\), \(D\to0\), and \(D(t)\ge D(0)e^{-\varepsilon Ct}\). With \(\varepsilon C<1/2\), \(d/D\to0\). Consequently \(\dot D=-\Theta(\varepsilon D)<0\) eventually, and near each joining endpoint the trajectory is a graph over \(y\) with
\[
 \frac{dx}{dy}-X'_\sigma(y)=-\sigma\frac{\dot d}{\dot y}\ \longrightarrow\ 0.
\]
The lower trajectory approaches its endpoint with \(y<y_{\sigma,-}\), and the upper with \(y>y_{\sigma,+}\). Thus each joins the intervening side segment as a \(C^1\) graph across the endpoint, from opposite \(y\)-directions. The one-sided tangent coincidence does not create a cusp.

The two middle-to-side curves, together with the two pieces of side graphs between their endpoints, form a simple closed \(C^1\) curve. Middle segments are disjoint graphs in separated height bands; in the left/right side neighborhoods the lower and upper branches stay in disjoint bands, and each has no return or self-intersection by (4). The side segments intersect them only at their stated endpoint limits. Let \(\Omega\) be the bounded component, a bounded simply connected Lipschitz domain. At every point of the boundary, \(\nabla U\) is tangent: on open arcs by construction, and at joining endpoints, \(p,q\) by stationarity. Every vertical line in the middle stripe \(|x|\le\pi-2b\) meets the two middle graphs only, and the bounded interior on that line is the interval between them. Near \(p\) the interior is above \(h_-(x)=O(x^2)\). By the \(C^2\) local stable graph and its convergence as \(\varepsilon\to0\), this \(O(x^2)\) bound has a uniform constant and neighborhood for small \(\varepsilon\). In the middle away from that neighborhood the bottom height is \(o(1)\); in the side bands it is at least \(-\eta\) where \(|x|\) is bounded away from zero. It follows that every point of \(\Omega\) with \(y<0\) satisfies \(|y|<|x|\tan\delta\) after fixing the neighborhood and taking \(\varepsilon\) small, so the whole domain is in the sector and radial range where the perturbation solves Helmholtz (all \(y\ge0\) points, except boundary \(p\), are automatically in the angular range). Thus \((\Delta+1)U=0\) in \(\Omega\) and its exact Neumann condition holds. Green's formula shows that \(U\) is a nonzero real Neumann eigenfunction at eigenvalue one.

## 4. An infinite discrete interior critical set

Choose a small central vertical tube \(|x|\le r\). On it \(U_{xx}\le-1/2\) and for all relevant \(y>0\) the equation \(U_x=0\) has a unique root \(x=X_0(y)\), by opposite signs at its two horizontal endpoints. The root graph is analytic for \(0<y<2\pi+\eta\), since the underlying sector solution is real analytic there. For small \(y>0\), compare \(U_x(0,y)\) and use (2) and concavity to get
\[
 X_0(y)=O(\varepsilon y^{-\alpha-1}|f_\rho(y)|).
\]
This root is inside \(\Omega\) at small \(y>0\), because the bottom graph is \(O(x^2)\) at \(p\). The exponent in \(f_\rho(y+iX_0(y))\) differs from that in \(f_\rho(y)\) by \(O(y^{-\alpha-1}|X_0(y)|)=o(1)\), so (2) and the quadratic expansion of \(\cos X_0(y)\) give
\[
 U(X_0(y),y)-1 =
   \varepsilon\,g(0)\,|f_\rho(y)|\cos\!\left(\sin\phi\,(\rho/y)^\alpha\right)
       +o(\varepsilon|f_\rho(y)|).                                 \tag{6}
\]
Here \(g(0)=v(0,0)=-1\) is real. Hence the values of this analytic one-variable function alternate on successive chosen phase multiples of \(\pi\) tending to zero, giving infinitely many strict intervals with a local extremum in their interior (take alternate triples, which have pairwise disjoint interiors). Its derivative is \(U_y\) since \(U_x=0\). These are genuine interior critical points, and all critical points with \(x\) central and \(y>0\) are isolated: the one-variable function is analytic and not constant and its root graph is the unique \(U_x=0\) locus there.

Reduce \(r\) if necessary to lie in the local bottom graph neighborhood. If \(|x|<r\) and \(y\le0\) is in \(\Omega\), then \(x\ne0\), \(|y|\le Cx^2\) and hence \(U_x=-\sin x+O(\varepsilon x^2)\ne0\) by flatness. Away from the central and two side tubes, \(|\sin x|\) is bounded below and \(U_x\ne0\) by smallness. In each side tube every critical point is on \(x=X_\sigma(y)\): the equation \(U_x-X'_\sigma U_y=0\) forces zero horizontal gap by its strict \(x\)-monotonicity exactly as in (4). These graphs are boundary for the used \(y\)-segments. Even without this last location observation, their criticals are isolated since \(w_y(X_\sigma(y),y)\) has no roots away from fixed small bands of \(y=0,\pi,2\pi\) (approximate \(\sin y\)) and has derivative with the strict sign of \(\cos y\) in those bands by the \(C^2\) approximation, small \(A\), and \(X'_\sigma=o(1)\). This covers the whole domain and proves discreteness.

### References and scope

- Chris Judge and Sugata Mondal, [*Some remarks on critical sets of Laplace eigenfunctions*](https://arxiv.org/abs/2204.11968), Introduction; bounded planar Lipschitz question, with interior \(\mathrm{crit}(u)\).
- Neil Fenichel, [*Persistence and Smoothness of Invariant Manifolds for Flows*](https://iumj.org/article/2158/), Indiana Univ. Math. J. 21 (1972), 193–226, for the standard compact invariant graphs. Local strong stable curves alternatively follow from the indicated elementary exponentially weighted contraction.
- Lev Buhovsky, Alexander Logunov, Mikhail Sodin, [*Eigenfunctions with infinitely many isolated critical points*](https://arxiv.org/abs/1811.03835), IMRN 2020, for the metric-variation predecessor.
- A targeted search for the exact Judge–Mondal Lipschitz question and Euclidean constructions found their original statement, nearby hot-spots and analytic/metric results, and no matching prior answer. An independent priority check also found the varying-metric and first-positive-eigenfunction results, but no matching Euclidean example in the scope of the question.
