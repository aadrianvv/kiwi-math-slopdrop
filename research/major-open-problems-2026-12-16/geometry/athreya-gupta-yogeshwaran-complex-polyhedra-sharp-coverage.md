# Sharp coverage and optimal density for random complex polyhedra

This proves [Athreya–Gupta–Yogeshwaran, *Volume approximation of strongly \(\mathbb C\)-convex domains by random polyhedra*, Advances in Mathematics 432 (2023), 109243, Conjecture 1.1](https://arxiv.org/pdf/2203.12444#page=8) in both of their sampling models. It also gives exact probability exponents off the critical coefficient. Their Proposition 2.6 gave only domain-dependent sufficient and necessary bounds on the depth coefficients; the geometric reduction to boundary covering is theirs.

Let \(D\) be a bounded strongly \(\mathbb C\)-convex \(C^2\) domain in \(\mathbb C^d\), \(d\ge2\), in the authors' sense. Denote its boundary by \(M\), its Euclidean surface measure by \(\sigma\), and its complex-restricted curvature (their Definition B.3) by \(\nu_D\). Choose a positive continuous probability density \(f\) on \(M\) and a positive continuous depth coefficient \(g\). Put \(s_n=(\log n/n)^{1/d}\). The source points are either a Poisson process of intensity \(n f\,d\sigma\) or \(n\) independent samples from \(f\,d\sigma\); write \(P_n\) for the authors' induced polyhedron from those sources with depth \(s_n g(w)\) at \(w\). Define
\[
 c(z)=\frac{h_d\kappa_{2d-2}}{(16\nu_D(z))^{1/2}},\qquad
 h_d=2\int_0^{\pi/2}\cos^d\theta\,d\theta,\qquad
 A=\min_{z\in M} c(z)f(z)g(z)^d.
\]

**Theorem.** In both models, for \(A>1\) one has
\[
  \mathbb P(P_n\not\subset D)= n^{\,1-A+o(1)},
\]
and for \(0<A<1\) one has
\[
  -\log\mathbb P(P_n\subset D)=n^{\,1-A+o(1)}.
\]
No equality-case coverage assertion is needed for, or included in, these first-order probability laws. The conjectured infimum is consequently
\[
 v_D^*(f)=\inf_{\mathbb P(P_n\subset D)\to1}\int_M g\,d\sigma
   =(h_d\kappa_{2d-2})^{-1/d}\int_M
               \frac{(16\nu_D(z))^{1/(2d)}}{f(z)^{1/d}}\,d\sigma(z).
\]
Its infimum over \(f\) is attained uniquely by the normalized Möbius–Fefferman density \(f\propto(16\nu_D)^{1/(2d+2)}\). This agrees with the optimizer the authors predicted from their conjectural formula.

## 1. Forward and reverse small-cap volumes

Let \(L(y,w)=\ell_w(w-y)\) where \(\ell_w=\partial\rho(w)/\|\partial\rho(w)\|\) acts complex linearly, and \(\rho\) is a \(C^2\) defining function. The cap with source \(w\) and depth \(s\) is \(\{y\in M:|L(y,w)|\le s\}\). For a finite source set, the exterior of the cut tubes is the open set where all the inequalities \(|L(y,w)|>s_ng(w)\) hold, and \(P_n\) consists of the components of that open set meeting \(D\). It follows that \(P_n\subset D\) is equivalent to coverage of \(M\) by the closed caps: an uncovered boundary point has an open neighborhood meeting \(D\) in the same component, and a component crossing out of \(D\) must hit \(M\). This is [their Lemma 3.14](https://arxiv.org/pdf/2203.12444#page=26).

The strong \(\mathbb C\)-convexity estimate \(|y-w|^2\le C|L(y,w)|\) on \(M\times M\) is their (2.2), extended to the boundary by continuity. The normalized fields \(\ell_w\) are Lipschitz. In particular
\[
 |L(y,w)-L(z,w)-L(y,z)|\le C|z-w|\,|z-y| .                  \tag{1}
\]
This follows directly by subtracting the complex-linear forms.

The small-cap area required here is that of the **source set** for a target \(z\):
\[
 R_z(s)=\{w\in M:|L(z,w)|\le s\},\qquad
              \sigma(R_z(s))=(c(z)+o(1))s^d                 \tag{2}
\]
uniformly in \(z\). The forward cap has the same leading term, not necessarily the same shape. This is the leading term of the authors' visibility estimate (3.15) at \(t=0\). Here is a direct normalization and proof with only a uniform \(C^2\) Taylor remainder.

Translate \(z\) to zero and take unitary coordinates with inner normal \(i e_d\). Write \(w=(\xi,x+iF(\xi,x))\) on the boundary, \(\xi\in\mathbb C^{d-1}\), \(F(0)=0,\ \nabla F(0)=0\), and let \(Q(\xi)\) be the positive real quadratic form in the horizontal variables in the Taylor expansion of \(F\). Write \(\det Q\) for the determinant of its real matrix (the real Hessian in those variables is twice that matrix). Then \(\det Q=16\nu_D(z)\) in the authors' convention. Indeed in Definition B.3 the only normal first derivatives at this point are \(i/2,-i/2\), so expansion of the bordered determinant leaves a factor \(1/16\) times the complex Hessian of \(Q\); its determinant is \((-1)^{d-1}\det Q\) by the change from real coordinates to \((\xi,\bar\xi)\), with squared Jacobian \((-4)^{d-1}\). The sign in that definition cancels it.

The cap condition implies \(|w|=O(\sqrt s)\) by (2.2). With the graph defining function \(\rho=F-y_d\), the numerator of \(L(0,w)\), after doubling, is
\[
 2\sum_{j<d}(\partial_{\xi_j}F)\xi_j +(F_x+i)(x+iF),
\]
and its doubled denominator is \(\sqrt{1+|\nabla F|^2}\). Its imaginary part before normalization is \(x+O((|\xi|+|x|)^2)\); hence \(x=O(s)\) for \(w\in R_z(s)\). In the scaled coordinates \(\xi=\sqrt s\,v,\ x=s u\), the normalized \(L(0,w)/s\) equals
\[
                   Q(v)+i\big(u+B(v)\big)+o(1),             \tag{3}
\]
where \(B\) is a real quadratic form coming from the imaginary part of the horizontal derivative term. In particular its real part comes from \(2Q(v)-Q(v)\). All remainders are uniform on the bounded scaled boxes and over the compact boundary by the \(C^2\) Taylor remainder and compactness of the normal graph charts. The coefficient matrices remain bounded and \(Q\) remains uniformly positive. The corresponding forward argument uses \(L(w,0)\), proportional to \(x+iF\); its scaled modulus tends to \(|u+iQ(v)|\).

The limiting set in (3) is \(\{Q(v)^2+(u+B(v))^2\le1\}\). The shear \(u\mapsto u+B(v)\) preserves Lebesgue measure. Its volume is
\[
 \frac{\kappa_{2d-2}}{\sqrt{\det Q}}\int_{-1}^1(1-u^2)^{(d-1)/2}\,du
                 =\frac{\kappa_{2d-2}h_d}{\sqrt{\det Q}}.
\]
The graph area factor tends uniformly to 1 after the scaling, whose Jacobian is \(s^d\). For uniform convergence of the measures, squeeze the scaled sets between levels \(1\pm o(1)\) of the model modulus on a common large box containing the actual and model sets; model level volumes scale exactly as level to power \(d\). This proves (2) and the analogous forward estimate.

If the depth coefficient varies, set
\[
 R_z^g(s)=\{w\in M:|L(z,w)|\le s\,g(w)\},\qquad a(z)=c(z)f(z)g(z)^d.
\]
The strong convexity bound puts its sources within \(O(\sqrt s)\) Euclidean distance of \(z\). Uniform continuity of \(f,g\) and the fixed-depth cap formula then imply the uniform estimate
\[
                  \int_{R_z^g(s)} f\,d\sigma
                            = (a(z)+o(1))s^d.             \tag{4}
\]
The same argument applies to \(g-\epsilon>0\) for fixed small \(\epsilon\).

## 2. Probability of coverage

The symmetric distance function
\[
       d_0(y,z)=\max\{|L(y,z)|^{1/2}, |L(z,y)|^{1/2}\}
\]
is a quasimetric. Quasi-symmetry of either directional distance follows by comparing the forms and using \(|y-z|^2\le C|L(y,z)|\); the quasi-triangle inequality follows from (1) and the same quadratic estimate. Its radius-\(r\) balls have areas between constant multiples of \(r^{2d}\) for small \(r\), by quasi-symmetry and (2). Therefore a maximal \(d_0\)-separated set at separation \(r\) covers its ambient set with radius-\(r\) balls and has at most \(C r^{-2d}\) elements (use disjoint balls at a sufficiently smaller multiple of \(r\)). On any fixed positive-area patch a maximal separated set also has at least \(c r^{-2d}\) elements by coverage and the upper ball-area bound.

For an upper bound on the chance of a hole, use a net with \(r=\eta\sqrt{s_n}\) for a fixed sufficiently small \(\eta>0\). If a source \(w\) lies in \(R_z^{g-\epsilon}(s_n)\) for a net target \(z\), then it covers every \(y\) with \(d_0(y,z)\le r\). Indeed (1) implies
\[
          |L(y,w)-L(z,w)|\le (\eta^2+C_g\eta)s_n
\]
since \(|y-z|\le C\eta\sqrt{s_n}\) and \(|w-z|\le C_g\sqrt{s_n}\). Take \(\eta\) so the displayed error is smaller than \(\epsilon s_n\). This small-loss estimate, not the quasi-triangle inequality's fixed factor, is what preserves the sharp threshold. For any \(\delta>0\) one can choose \(\epsilon>0\) so that each tightened source region has mass at least \((A-\delta)s_n^d\) for large \(n\), by (4). There are \(O(s_n^{-d})=O(n/\log n)\) net targets. Thus failure is at most \(O(n^{1-A+\delta}/\log n)\) in either sampling model.

To obtain disjoint opportunities for a hole, choose a fixed positive-area patch on which \(a(z)<A+\delta/2\) and pack at separation \(R\sqrt{s_n}\) for a large fixed \(R\). Each \(R_z^g(s_n)\) lies inside a \(d_0\)-ball of radius \(C_g\sqrt{s_n}\); the corresponding source regions are disjoint by the quasi-triangle inequality when \(R\) is large. There are \(\Omega(n/\log n)\) targets in the patch. Each actual source region is empty with probability at least \(n^{-A-\delta}\) by (4), for Poisson or binomial sampling (in the latter case \(n(s_n^d)^2=o(1)\)). The empty indicators of the disjoint regions are independent in the Poisson model, and pairwise negatively correlated in the binomial model since \((1-p-q)^n\le(1-p)^n(1-q)^n\). If \(Z\) counts them, then \(\mathbb P(Z>0)\ge \mathbb E Z/(1+\mathbb E Z)\). For \(A>1\), comparison with the net bound, followed by \(\delta\downarrow0\), gives the claimed exact failure exponent.

For \(A<1\), the independent empty-region events give \(\mathbb P(P_n\subset D)\le \exp(-c n^{1-A-\delta}/\log n)\) in the Poisson model. Conversely it suffices to hit all tightened net regions. Their hit events are positively associated for a Poisson process, by partitioning the finite family of regions into membership cells and applying the elementary association inequality to independent Poisson counts. Consequently this sufficient event has probability at least
\((1-n^{-A+\delta})^{O(n/\log n)}\), for \(\delta\in(0,A)\). These inequalities give the asserted exponent. For fixed count, sandwich between Poisson counts of means \((1-\varepsilon)n\) and \((1+\varepsilon)n\), keeping the depth \(s_ng\) fixed. For the Poisson proof this simply changes \(A\) to \((1\pm\varepsilon)A\). Use monotonicity of coverage under added sources and the \(e^{-\Omega_\varepsilon(n)}\) Poisson count tails, negligible on both subcritical stretched-exponential scales because \(A>0\). Let \(\varepsilon\downarrow0\) to obtain the same binomial exponent.

## 3. Variational conclusion

Any admissible depth has \(c(z)f(z)g(z)^d\ge1\) everywhere, or else coverage tends to zero. Conversely any continuous \(g>[c f]^{-1/d}\) everywhere is admissible. In particular \((1+\epsilon)[c f]^{-1/d}\) is admissible for every \(\epsilon>0\), so the infimum of \(\int g\,d\sigma\) equals \(\int[c f]^{-1/d}\,d\sigma\) even without a statement at exact equality. This is Conjecture 1.1 in its stated continuous-density class. For \(v=c^{-1/d}\), the standard one-constraint minimization of \(\int v f^{-1/d}\,d\sigma\) under \(\int f=1\) gives \(f=v^{d/(d+1)}/\int v^{d/(d+1)}\), by Hölder or strict convexity. Thus \(\inf_f v_D^*(f)=(h_d\kappa_{2d-2})^{-1/d}\big(\int_M (16\nu_D)^{1/(2d+2)}\,d\sigma\big)^{(d+1)/d}\). No approximation theorem for the separate deterministic optimal constant is asserted.
