# Nikliborc's constant-cavity shell question has a negative answer

[Nikliborc's Scottish Book Problem 129, printed p. 222](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=235) asks whether a homogeneous shell between two topological spheres must be bounded by homothetic ellipsoids if its Newtonian potential is constant in the cavity. It need not. The outer boundary can be any convex surface sufficiently close to a sphere; in particular it can be real-analytic, have positive principal curvatures, and not be an ellipsoid.

**Theorem.** Let \(d\ge3\), \(0<\delta\le10^{-4}\), and let \(K\subset\mathbb R^d\) be any convex body with \(\overline B_{1-\delta}\subset K\subset\overline B_{1+\delta}\), all balls centered at zero. There is a compact set \(D\subset\operatorname{int}K\), star-shaped with respect to a ball and with boundary homeomorphic to \(S^{d-1}\), such that
\[
 P(x)=\int_{K\setminus D}\frac{|x-y|^{2-d}}{(d-2)|S^{d-1}|}\,dy
\]
is the constant \(A=3/[8(d-2)]\) on \(D\). The boundary of \(D\) is real-analytic, by the classical regular-point theorem for the obstacle problem applied after the star-shapedness argument. In \(d=3\) the normalization is \(P=(4\pi)^{-1}\int_{K\setminus D}|x-y|^{-1}dy\), so this is the literal historical potential, up to scale.

**Background and scope.** The Newton–Dive–Nikliborc theorem with a *homothety hypothesis* is classical, as are obstacle-problem existence and local regularity. See [Ebenfelt–Khavinson–Shapiro, §4, printed pp. 38–40](https://www.acadsci.fi/mathematica/Vol27/ebenfelt.pdf#page=18) for the distinction between shell and solid potentials under homothety. [Karp's converse theorem](https://doi.org/10.1080/17476939408814757) concerns a solid's quadratic interior potential, not two arbitrary shell boundaries. Here the prescribed outer shape may be essentially arbitrary near the ball, and the proof gives a sphere-like cavity with a positive-volume shell of single constant density. No claim is made about Nikliborc's separate polynomial-potential Problem 128.

## 1. The upper obstacle produces the homogeneous shell

Write \(f=\mathbf1_K\), and let \(G(x)=|x|^{2-d}/[(d-2)|S^{d-1}|]\), the fundamental solution of \(-\Delta\). We solve for \(0\le U\le A\) with
\[
 -\Delta U=f\mathbf1_{\{U<A\}},\qquad U(x)\longrightarrow0\quad(|x|\to\infty).                     \tag{1}
\]
For \(0<\eta<A\), take a continuous nonincreasing cutoff \(\beta_\eta\) equal to one on \((-\infty,A-\eta]\), zero on \([A,\infty)\), with values in \([0,1]\). The weak equation \(-\Delta U_\eta=f\beta_\eta(U_\eta)\) is the Euler equation for the convex energy
\[
 \tfrac12\int_{\mathbb R^d}|\nabla U_\eta|^2
       -\int_K\int_0^{U_\eta(x)}\beta_\eta(s)\,ds\,dx
\]
on the homogeneous Sobolev space \(\dot H^1\), defined as the completion of compactly supported smooth functions under the gradient norm. Sobolev embedding into \(L^{2d/(d-2)}\) gives coercivity; weak compactness and local Rellich convergence on the bounded support of \(f\) give a minimizer. Strict convexity gives uniqueness. Testing with the negative part (using the negative sign) and \((U_\eta-A)_+\) gives \(0\le U_\eta\le A\). By uniqueness for the Poisson equation in \(\dot H^1\), \(U_\eta=G*[f\beta_\eta(U_\eta)]\).

The sources are uniformly bounded in \(L^\infty\), supported in fixed \(K\). Along a subsequence they converge weak-* to \(g\) with \(0\le g\le f\), and \(U_\eta\) converge locally uniformly to \(U=G*g\) (for example, standard local Poisson estimates give compactness, and the Newton kernel tested at a fixed point is integrable over \(K\)). On \(\{U<A\}\) there is local uniform convergence below the cutoff, so \(g=f\) there. On \(\{U=A\}\), \(g=0\) a.e.: \(U\in W^{2,p}_{\rm loc}\) for finite \(p\) by local Poisson regularity, the gradient vanishes a.e. on the level set, and applying Sobolev locality to the gradient components gives zero Hessian there a.e. This proves (1).

Equation (1) is unique among such \(\dot H^1\) functions, and increasing the nonnegative source \(f\) increases \(U\). To see this, compare \(U_1,U_2\) for \(f_1\le f_2\). On \(\{U_1>U_2\}\) one has \(U_2<A\), so \(-\Delta U_2=f_2\ge f_1\ge-\Delta U_1\) there. Testing the difference with \((U_1-U_2)_+\) proves \(U_1\le U_2\); a second comparison proves uniqueness for equal sources. The identical argument gives comparison on a halfspace if the traces are ordered on its plane and the positive part of the difference has zero trace; its zero extension is an admissible test. In particular these comparisons do not assume any boundary regularity of the cavity.

## 2. Spherical barriers and moving planes make the cavity topological

For \(f=\mathbf1_{\overline B_R}\) the solution is the potential of the annulus \(B_R\setminus\overline B_r\) where \(r^2=R^2-2(d-2)A>0\). By the elementary spherical shell formula the interior potential is \(A\), as also seen by evaluating its radial integral at zero, and it decreases strictly outside \(B_r\). Consequently it solves (1); uniqueness gives the assertion. With \(R=1\pm\delta\), comparison gives
\[
  \overline B_{r_-}\subset D:=\{U=A\}\subset\overline B_{r_+},\qquad
  r_\pm^2=(1\pm\delta)^2-\tfrac34 .
\]
In particular \(r_+<1-\delta\), and \(r_-/4>2\sqrt\delta\).

For a unit direction \(e\), any chord of \(K\) on a line \(y+\mathbb R e\), \(y\perp e\), is an interval \([a,b]\) in the \(e\)-coordinate. Its midpoint has absolute value at most \(2\sqrt\delta\). If \(|y|\le1-\delta\), the interval contains the inner-ball chord with half-length \(l=\sqrt{(1-\delta)^2-|y|^2}\) and is inside the outer-ball chord with half-length \(L=\sqrt{(1+\delta)^2-|y|^2}\). Then \(|a+b|\le L-l\le2\sqrt\delta\). If \(|y|>1-\delta\), both endpoints have absolute value at most \(2\sqrt\delta\). It follows that for each plane \(x\cdot e=t\), \(t\ge2\sqrt\delta\), reflection \(x\mapsto x^*\) sends the cap \(K\cap\{x\cdot e>t\}\) into \(K\): on each interval concerned \(2t-b\ge a\). Thus \(f(x^*)\ge f(x)\) on that halfspace. Apply the halfspace comparison in §1 (traces agree on the plane) to obtain \(U(x^*)\ge U(x)\).

Take any \(x\in D\), \(z\in B_{r_-/2}\) and \(y=\lambda x+(1-\lambda)z\), \(0\le\lambda<1\). If \(|x|\le r_-\), the segment is in \(D\) by the inner-ball bound. Otherwise \(y\) is the reflection of \(x\) across the plane perpendicular to \(e=(x-z)/|x-z|\) through their midpoint. Its offset is
\[
 t=\tfrac12(x+y)\cdot e\ \ge\ \tfrac12(x+z)\cdot e
   = \frac{|x|^2-|z|^2}{2|x-z|}\ \ge\ \frac{|x|-|z|}{2}\ >\ r_-/4>2\sqrt\delta .
\]
Thus \(U(y)\ge U(x)=A\), and \(y\in D\). This proves star-shapedness with respect to \(B_{r_-/2}\).

The compact set \(D\) has positive continuous radial function \(r(u)\): upper semicontinuity follows from closedness, and any strict contraction of a radial endpoint is interior because it is the center of the whole contracted segment family from the inner star ball. This gives lower semicontinuity, and the radial map \(u\mapsto r(u)u\) is a homeomorphism onto \(\partial D\). It also shows \(\partial D\) has zero volume by polar integration. Thus the closed shell between \(\partial K\) and \(\partial D\) has indicator \(\mathbf1_{K\setminus D}\) up to a null set. Equation (1) and the representation \(U=G*g\) show exactly that its density-one volume potential is constant in the whole cavity.

For the additional analyticity assertion, near \(\partial D\) the function \(A-U\) solves \(\Delta(A-U)=\mathbf1_{\{A-U>0\}}\) with \(A-U\ge0\), since \(D\) is separated from \(\partial K\). At every point of \(\partial D\) its contact set contains an interior cone, given by segments to the inner star ball. In the [classical regular/singular obstacle dichotomy](https://arxiv.org/pdf/1709.04002#page=2) a singular point has zero contact density (its quadratic blowup vanishes only in a proper subspace), so all these points are regular. Their free boundary is smooth. One-sided Poisson boundary regularity and the zero Cauchy data then give real analyticity by [Kinderlehrer–Nirenberg, Theorem 1(iii) and Example 1](https://www.math.utoronto.ca/~mccann/papers/KinderlehrerNirenbergASNSP77.pdf#page=5), with constant source. Neither this refinement nor a convexity assertion for \(D\) is needed for the topological conclusion.

Finally one may take \(K\) with support function \(1+\sigma Y_3\) for a nonzero spherical harmonic \(Y_3\) of degree three and sufficiently small \(\sigma\ne0\). It has analytic positive curvature and lies between the required spheres. It is not centrally symmetric about any point \(c\), since \(h(u)-h(-u)=2\sigma Y_3(u)\) is not \(2c\cdot u\); hence it is not an ellipsoid. Even homothety alone is impossible for this pair: if \(D\) were the image \(c+t(K-c)\) with \(0<t<1\), then \(c\) lies in both interiors by strict inclusion and contraction. The scaling of volume potential and constancy of the shell give \(P_K(c+x)-t^2P_K(c+x/t)=A\) near \(x=0\). The analytic expansion of \(P_K\) there has no positive-degree term except degree two, because the degree \(j\) factor is \(1-t^{2-j}\). Hence \(P_K\) is quadratic in the interior, and the classical solid-potential converse would make \(K\) an ellipsoid, a contradiction.