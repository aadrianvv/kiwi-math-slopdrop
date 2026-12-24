# One strictly convex Euclidean domain with infinitely many Neumann superlevel components

**Theorem.** For every finite integer \(k\ge2\), every \(C^k\) neighborhood of the unit disk among radial graphs contains a uniformly strictly convex planar domain \(\Omega\) of class \(C^k\) with the following property. The sixth Neumann eigenvalue (counted with multiplicities, starting at 0 as the first) is simple. Its real eigenfunction \(u\) has a level \(a>0\) for which \(\{u>a\}\) has infinitely many connected components. In fact \(u\) extends smoothly across the boundary as a function (though not as a solution across one point), and its boundary has infinitely many isolated critical points of that extension.

This strengthens the planar phenomenon in Bérard–Charron–Helffer, [*Non-boundedness of the number of super level domains of eigenfunctions*](https://arxiv.org/abs/1906.03668), Proposition 3.1: their sequence of regular \(N\)-gons gives \(N+1\) level-complement components at index six, while their infinite examples change the metric on \(T^2\) or \(S^2\). Here one fixed Euclidean domain already has infinitely many components. Their Question 1.3(2) was already answered negatively as stated via the polygon examples. The theorem does **not** claim a \(C^\infty\) boundary for one fixed domain, infinite interior critical points in the Judge–Mondal sense, or any counterexample involving the second Neumann eigenfunction. A targeted primary-source check did not locate the exact fixed-Euclidean-domain result; the key input from dynamics is standard.

## 1. A flat oscillatory Helmholtz field

Let \(p=1\in\mathbb C\), \(\zeta=1-z\), and fix \(0<\delta<\pi/8\), \(0<\alpha<1/2\). On
\[
 \Sigma=\{0<|\zeta|<3,\ |\arg\zeta|<\pi/2+2\delta\}
\]
choose the open branch of \(f(\zeta)=\exp(-\zeta^{-\alpha})\). In this sector
\(\Re\zeta^{-\alpha}\ge c_\alpha|\zeta|^{-\alpha}>0\). The seed and every derivative decay faster than each power of \(|\zeta|\), uniformly on the sector (or its closed smaller subsectors). Write \(I\) for the primitive from zero along the radial segment. The flatness at zero and holomorphy in the sector give \((Ig)'=g\) for the iterates in question. Also, since \(|f(t\zeta)|\le |f(\zeta)|\) for \(0<t\le1\),
\[
 |I^jf(\zeta)|\le |\zeta|^j|f(\zeta)|/j!.
\]
For any fixed \(\lambda>0\) define the smooth complex function
\[
 W(\zeta,\bar\zeta)=\sum_{j=0}^{\infty}
   \frac{(-\lambda/4)^j}{j!}\bar\zeta^j I^jf(\zeta).
\]
The displayed factorial estimate and differentiation of the primitives imply \(C^\infty\) convergence locally and sector-flatness of each derivative at zero: for a fixed number of derivatives, the sufficiently large \(j\) terms have only lower-index primitives, and the finitely many other terms have derivatives of \(f\). In Wirtinger coordinates \(\partial_\zeta\partial_{\bar\zeta}W=-(\lambda/4)W\), termwise, so \((\Delta+\lambda)W=0\). The same estimates give, as \(\zeta\to0\),
\[
 W=f+O(|\zeta|^2|f|),\qquad
 |\nabla W|\le C|\zeta|^{-\alpha-1}|f|.                 \tag{1}
\]
Indeed the derivatives of the \(j\ge1\) terms have envelope \(O(|\zeta||f|)\); the \(j=0\) derivative is that of \(f\).

Multiply \(\Re W\) by a smooth angular cutoff equal to one on \(|\arg\zeta|\le\pi/2+\delta\), supported in the strictly larger sector, and a radial cutoff equal to one on \(|\zeta|\le5/2\) supported in \(|\zeta|<3\). Extend by zero, including at \(\zeta=0\). This gives an ambient real \(C^\infty\) function \(w(z)\) flat at \(p\), equal to \(\Re W(1-z,1-\bar z)\) on the indicated smaller sector and away from the radial cutoff. It solves Helmholtz there, with (1).

## 2. Changing the domain, not the metric

Let \(\kappa=j_{1,1}\), the first positive zero of \(J_1\), \(\lambda=\kappa^2\), and set \(F(r)=-J_0(\kappa r)\). Then \(F\) is a smooth radial \((\Delta+\lambda)\)-solution, strictly increasing on \((0,1)\), and \(a=F(1)>0\), \(F'(1)=0\), \(F''(1)=-\lambda a<0\). The unit circle is a compact critical manifold for the gradient flow of \(F\): its tangential derivative is zero and its transverse linearization is the constant negative number \(-\lambda a\). Set \(u_\varepsilon=F+\varepsilon w\) with \(\varepsilon>0\). If desired, smoothly cut off the gradient field outside a fixed annulus when taking a global flow.

For each fixed finite \(k\), normal hyperbolicity persists for all sufficiently small \(\varepsilon\), giving an invariant \(C^k\) closed curve \(\Gamma_\varepsilon\) arbitrarily \(C^k\)-close to the circle and the unique maximal invariant set in a sufficiently thin fixed annular neighborhood. This is the standard compact persistence and \(k\)-smoothness theorem (Fenichel, [*Persistence and Smoothness of Invariant Manifolds for Flows*](https://iumj.org/article/2158/); alternatively the graph transform for the time-one map). At the reference manifold the time-one normal multiplier is \(e^{-\lambda a}<1\), tangent multiplier is 1, so all finite \(k\)-normal domination requirements hold strictly; we apply the theorem with the chosen fixed \(k\) before taking \(\varepsilon\) small. Compactness and \(C^1\) closeness give a radial graph \(r=R_\varepsilon(\theta)\). The point \(p\) remains a stationary point, thus belongs to the maximal invariant curve. At \(p\) the Hessian is unchanged because \(w\) is flat. Its invariant tangent line on the curve must be the tangent line of the disk, not its normal line, by closeness. Hence \(R_\varepsilon(0)=1\) and \(R'_\varepsilon(0)=0\). In particular
\[
 h(\theta):=R_\varepsilon(\theta)-1=O(\theta^2).                \tag{2}
\]
The domain \(\Omega_\varepsilon=\{r<R_\varepsilon(\theta)\}\) has \(C^k\) uniformly positive curvature by \(C^2\) closeness.

We check precisely why the cutoff of \(w\) does not affect the equation inside the moved domain. Near \(p\), if \(0\le r\le R_\varepsilon(\theta)\) and \(\Re(1-re^{i\theta})<0\), (2) gives \(|\Re(1-re^{i\theta})|\le C\theta^2\), whereas \(|\Im(1-re^{i\theta})|\ge c|\theta|\). The argument is therefore at most \(\pi/2+\delta\) in modulus for sufficiently small \(|\theta|\). The bound can be made uniform in small \(\varepsilon\), since \(\|R_\varepsilon''\|_\infty\) is bounded. At \(\theta=0\) the moved domain has \(r<1\). Away from a fixed small angular neighborhood of zero, the unperturbed closed disk has \(\Re(1-z)\) uniformly positive for points on those rays, and a small uniform radial perturbation preserves it. Also \(|1-z|<5/2\) on the whole moved domain. It follows that \(u_\varepsilon\) solves \((\Delta+\lambda)u_\varepsilon=0\) in \(\Omega_\varepsilon\). Invariance of the boundary under \(\nabla u_\varepsilon\) is exactly \(\partial_\nu u_\varepsilon=0\). Classical Green's identity therefore makes \(u_\varepsilon\) a genuine Neumann eigenfunction of its usual Euclidean Laplacian.

On the disk, \(\lambda=j_{1,1}^2\) is the sixth eigenvalue and simple, isolated on either side (Bérard–Charron–Helffer, equation (3.1)). The domains are \(C^1\)-close to the disk via diffeomorphisms converging to the identity in \(C^1\) (use the smooth radial change \(r\mapsto r+\chi(r)(R_\varepsilon(\theta)-1)\) in a boundary collar, identity near zero). The pullback Dirichlet energies and squared \(L^2\) norms are relatively \(1+o(1)\) close, uniformly in the trial function, by change of variables, so the first several Neumann eigenvalues converge by min-max. The exact eigenvalue \(\lambda\) on the perturbed domain therefore still has index six and multiplicity one.

## 3. Oscillation, negative barriers, and isolated boundary critical points

Write \(\zeta_0=1-e^{i\theta}\) and \(\zeta_b=1-R_\varepsilon(\theta)e^{i\theta}\). For \(0<|\theta|\) small, the segment joining these points satisfies \(|\zeta|\asymp|\theta|\). By (2) and the derivative of the exponent,
\[
 f(\zeta_b)=f(\zeta_0)(1+O(|\theta|^{1-\alpha})).
                                                        \tag{3}
\]
Tangency of the gradient to the radial graph says
\[
 F'(R_\varepsilon)+\varepsilon w_r(R_\varepsilon,\theta)
    =(\varepsilon R'_\varepsilon/R_\varepsilon^2)w_\theta(R_\varepsilon,\theta).
\]
Since \(|F'(1+h)|\ge c|h|\) near zero and \(R_\varepsilon,R'_\varepsilon\) are bounded with \(R_\varepsilon\) bounded below, (1) and (3) show
\[
 |h(\theta)|\le C\varepsilon|\theta|^{-\alpha-1}|f(\zeta_0)|,\qquad
 |(u_\varepsilon)_r(R_\varepsilon,\theta)|\le
 C\varepsilon|\theta|^{-\alpha-1}|f(\zeta_0)|.               \tag{4}
\]
In particular \(F(R_\varepsilon)-a=O(h^2)=o(\varepsilon|f(\zeta_0)|)\) as \(\theta\to0\) at any fixed small \(\varepsilon\). Hence
\[
 u_\varepsilon(R_\varepsilon(\theta)e^{i\theta})-a
   =\varepsilon\,\Re f(1-e^{i\theta})+o(\varepsilon|f(1-e^{i\theta})|).
                                                        \tag{5}
\]
For \(0<\theta\) sufficiently small, \(1-e^{i\theta}=2\sin(\theta/2)e^{i(\theta/2-\pi/2)}\); consequently \(\Im(1-e^{i\theta})^{-\alpha}\to+\infty\) continuously and is strictly decreasing in \(\theta\) sufficiently near zero (or differentiate its explicit sine expression). We choose a sequence decreasing to zero with this phase equal to successive integer multiples of \(\pi\). Formula (5) gives strictly alternating signs with magnitude at least \(\varepsilon|f(\zeta_0)|/2\), discarding finitely many terms.

On a fixed radial collar of the unit circle, \(F''\le-2b<0\) and \((u_\varepsilon)_{rr}\le-b\) by ambient \(C^2\) smallness. On a negative-sign ray of the sequence and any \(r\) in the collar inside \(\Omega_\varepsilon\), maximize the concave quadratic Taylor bound from its boundary endpoint:
\[
 u_\varepsilon(r,\theta)\le
 u_\varepsilon(R_\varepsilon,\theta)
   +\frac{|(u_\varepsilon)_r(R_\varepsilon,\theta)|^2}{2b}<a
\]
for all sufficiently late rays, by (4) and the exponential flatness in (1). On the rest of that ray, below the collar, \(F<a\) with a uniform gap by monotonicity, and \(\varepsilon\|w\|_\infty\) is smaller than that gap. Thus each negative ray from the center to the boundary is wholly outside the superlevel set. Each positive ray has superlevel points immediately inside the boundary. Removing the center and the two neighboring full negative radial segments separates the open radial-graph domain into angular sectors, so positive rays between successive negative rays belong to different superlevel components. This proves the infinite assertion.

For the additional statement about boundary critical points, on the punctured annular graph a small fixed polar interval about \(r=1\) is in the holomorphy sector locally near the curve. The zero set of \((u_\varepsilon)_r\) in that collar is a unique local real-analytic graph wherever its root lies in the Helmholtz region, by strict radial concavity. For each \(\theta\ne 0\) the unique root is within \(O(\varepsilon|\theta|^{-\alpha-1}|f(\zeta_0)|)\) of \(r=1\) near \(\theta=0\) (compare the radial derivative at 1 and use concavity); angles bounded away from zero work by smallness. Thus the roots form an analytic graph all around the punctured circle. The value of \(u_\varepsilon\) on that graph is a single real-analytic function of the angle; it satisfies (5) as well (use the root estimate in place of (4)), and is therefore nonconstant. Its isolated derivative zeros give all ambient critical points in the collar except \(p\). On \(\Gamma_\varepsilon\), a tangential stationary value means the ambient gradient vanishes since the normal derivative is zero. The alternating signs yield infinitely many such extrema by Rolle's theorem and compact subarcs, proving they are isolated away from \(p\). In fact by maximal invariance all critical points in a sufficiently thin collar belong to \(\Gamma_\varepsilon\); the accumulation here is on the boundary, not in the interior.
