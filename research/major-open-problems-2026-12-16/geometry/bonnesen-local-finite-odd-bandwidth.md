# Bonnesen's section–projection questions: local joint rigidity at finite odd bandwidth

Research manuscript, 18 December 2026. Independently checked within the project. This is local; it does not settle the unrestricted Bonnesen questions.

**Theorem.** Fix \(d\ge3\), a positive integer \(N\), and \(0<\alpha<1\). In a sufficiently small \(C^{8,\alpha}(S^{d-1})\) neighborhood of the unit ball support function, let \(K,L\) be convex bodies whose odd support parts are spherical polynomials of degree at most \(N\). If their hyperplane brightness functions \(P_K,P_L\) and maximal parallel hyperplane-section functions \(M_K,M_L\) satisfy
\[
P_K=P_L,\qquad M_K=M_L,
\]
then \(L\) is a translate of \(K\) or of \(-K\). The even support parts are arbitrary in the indicated neighborhood; the common brightness need not be constant. In particular, if \(P_K\) and \(M_K\) are each constant (not assumed equal), then \(K\) is a ball in this class.

Here \(P_K(u)=\operatorname{vol}_{d-1}(K\mid u^\perp)\) means the volume of the orthogonal projection, and \(M_K(u)=\max_t|K\cap(tu+u^\perp)|_{d-1}\). Bonnesen's constant-data question is attributed to his 1926 paper by [Gardner–Ryabogin–Yaskin–Zvavitch, JDG 2012, §4](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-91/issue-2/A-problem-of-Klee-on-inner-section-functions-of-convex/10.4310/jdg/1344430824.pdf#page=16); [Nazarov–Ryabogin–Zvavitch, Mathematika 2013, p. 2](https://arxiv.org/pdf/1112.3976#page=2) date the joint reconstruction question in dimension three to 1929 and cite Bonnesen–Fenchel p. 51. Their Theorem 2 gives exact nonuniqueness in every even dimension at least four, with equality of central sections also; their localized reflections do not have fixed finite harmonic bandwidth. Their later [JAMS 2014 Theorem 1](https://www.math.kent.edu/~ryabogin/NRZKlee5.pdf#page=1) gives nonballs of constant \(M_K\) in every \(d\ge3\), with no constant-brightness assertion. See also [Gardner's 2026 update, p. 37, Problem 8.9](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=37). The equality-of-constants case \(P_K=M_K\equiv c\) is a known special case; our theorem permits both unrelated constants and arbitrary common nonconstant brightness. The reduction and obstruction concern maximal sections, not central sections or the width-plus-brightness problem.

## 1. Quadratic projection–section loss at the ball

Write \(\mathcal E_u=S^{d-1}\cap u^\perp\) and let \(d\theta\) denote its surface measure, of total mass \(s_{d-2}\). For any \(C^{8,\alpha}\) support \(h\) close to 1, the map
\[
\mathcal D(h): u\longmapsto P_K(u)-M_K(u)
\]
is \(C^2\) as a map into \(C(S^{d-1})\). Its quadratic Taylor term at \(h=1\), for a variation \(z\), is
\[
Q(z)(u)=\frac{s_{d-2}}2\operatorname{Var}_{\theta\in\mathcal E_u}
  \big[D_u z(\theta)\big].                                      \tag{1}
\]
Here \(D_u z\) is the spherical differential in the tangent direction \(u\), and variance uses probability measure on the equator.

For details, let \(H\) be the one-homogeneous extension of \(h\). The projection has support \(h|_{\mathcal E_u}\). The section compared as a body in \(u^\perp\) has support
\[
b_{h,u,t}(\theta)=H(\theta+\beta u)-\beta t,
\qquad \partial_\beta H(\theta+\beta u)=t,                       \tag{2}
\]
for all \(|t|\le t_0\) with \(t_0>0\) sufficiently small, and \(h\) close to 1. Indeed the one-variable spherical-near-Euclidean Hessian \(\partial_{\beta\beta}H\) is positive uniformly for \(|\beta|\le 1/2\); for the ball the derivative covers a fixed neighborhood of zero, so the equation has a unique solution in this interval. The gradient support point of \(H\) at \(\theta+\beta u\) has height exactly \(t\), attaining the upper bound given by that support plane. This proves (2), without requiring a separate nonsmooth duality theorem.

Evaluation of \(H\) and its spatial derivatives on the compact indicated annulus is jointly differentiable in the \(C^{8,\alpha}\) parameter and spatial coordinates through the orders used here. In local charts of the orthogonal pair manifold \((u,\theta)\), the scalar implicit function theorem in (2) gives \(C^7\) dependence jointly in these variables, \(t\), and \(h\). The section-volume formula \(\frac1{d-1}\int b\,\det(\nabla_\theta^2 b+b I)\,d\theta\) is therefore at least \(C^3\) in \(t,h\), with its derivatives continuous uniformly over \(u\). The support tensors are positive definite by closeness to the ball in these charts. Their uniformity follows by finite charts and compactness of the orthogonal pair manifold. For \(h\) close to 1 all maximizing heights belong to \((-t_0,t_0)\): between inner and outer concentric balls of radii \(1-\delta,1+\delta\), the central section is at least \(\kappa_{d-1}(1-\delta)^{d-1}\), and at \(|t|\ge t_0\) the outer-ball bound is strictly smaller for small \(\delta\). The ball section profile \(\kappa_{d-1}(1-t^2)^{(d-1)/2}\) has strictly negative second derivative on a sufficiently small height interval, and that remains uniform in \(u\) and nearby \(h\). Thus the scalar critical point is unique and is \(C^2\) in \(h\) by the implicit function theorem. Evaluation of the section volume there is \(C^2\), as claimed. In these statements maps into \(C(S^{d-1})\) use the uniform norm: the derivatives at a fixed \(h\) and their continuity are uniform by local joint continuity and compactness of the direction sphere.

For \(h=1+\varepsilon z\) the maximizing height is \(O(|\varepsilon|)\) uniformly. For \(t=O(|\varepsilon|)\), solving (2) and Taylor expanding at \(\beta=0\) gives
\[
h(\theta)-b_{h,u,t}(\theta)
  =\tfrac12(t-\varepsilon D_u z(\theta))^2+O(|\varepsilon|^3)
\]
uniformly. For example the linear coefficient of \(H(\theta+\beta u)-\beta t\) is \(\varepsilon D_u z(\theta)-t\) and its second derivative at the ball and \(\beta=0\) is one. The volume loss is the integral of this support loss with factor \(1+O(|\varepsilon|)\) in the integrand: interpolate linearly between the two support functions and differentiate volume, whose first variation is the integral of the normal speed against surface area. The support interpolation has normal speed equal to the support difference and area Jacobian \(\det(\nabla_\theta^2 b_s+b_sI)=1+O(|\varepsilon|)\) throughout. Minimizing over \(t\) now gives (1): for the upper bound use \(t=\varepsilon\mathbb E_{\mathcal E_u}D_u z\), and for the lower bound use the actual maximizing height and the unrestricted quadratic minimum. In particular \(D\mathcal D(1)=0\). The preceding Taylor formula holds for any fixed \(z\) in the support space and hence identifies the second Fréchet derivative by polarization.

## 2. The harmonic obstruction has no zero-divisors at finite odd bandwidth

Let \(V_N\) consist of the real odd spherical polynomials of degree at most \(N\) with no degree-one harmonic. For \(v,w\in V_N\), set
\[
B(v,w)(u)=\tfrac{s_{d-2}}2\operatorname{Cov}_{\theta\in\mathcal E_u}
     (D_u v(\theta),D_u w(\theta)).
\]
If \(v,w\ne0\), then \(B(v,w)\) is not constant. In particular it is not identically zero. To show this, let \(H_m,H_n'\) be the top homogeneous harmonic pieces of \(v,w\), with degrees \(m,n\) odd and at least three. Regard the covariance as an even polynomial in \(u\) restricted to the unit sphere. For a homogeneous polynomial piece \(H\), \(D_u H(\theta)=u\cdot\nabla H(\theta)\) on \(\mathcal E_u\). Use the sphere moment identity
\[
\mathbb E\theta_{i_1}\cdots\theta_{i_{2j}}
 =
 \frac{\sum_{\text{pairings}}\ \prod_{\{a,b\}}(\delta_{i_a i_b}-u_{i_a}u_{i_b})}
 {(d-1)(d+1)\cdots(d+2j-3)}.                                    \tag{3}
\]
It follows by normalizing an isotropic Gaussian in \(u^\perp\); the radial \(2j\)-moment gives the denominator. Odd moments vanish. Thus degree is at most \(m+n\), attained only by the top two pieces with every projector factor replaced by \(-u_i u_j\), and each derivative contraction then uses the Euler formula. The degree-\(m+n\) part, apart from the positive factor \(s_{d-2}/2\), is exactly
\[
mn(-1)^{(m+n-2)/2}
 \big(\mathbb E X^{m+n-2}-\mathbb E X^{m-1}\mathbb E X^{n-1}\big)
   H_m(u)H'_n(u),                                                \tag{4}
\]
where \(X\) is one coordinate of the uniform sphere in \(\mathbb R^{d-1}\). The expression in parentheses is strictly positive: it is the covariance of two positive powers of the nonconstant random variable \(X^2\), and its independent-copy difference formula is strictly positive.

Put \(q(u)=\sum u_i^2\). If the restriction were constant, subtract that constant and homogenize by powers of \(q\) to degree \(m+n\). The resulting homogeneous polynomial vanishes on the sphere and hence identically, so its top degree part before homogenizing must be divisible by \(q\). But \(q\) is irreducible even over \(\mathbb C\) in \(d\ge3\) (a product of linear forms has quadratic rank at most two), and a nonzero homogeneous harmonic is not divisible by \(q\), by the usual harmonic decomposition. For the latter fact one may also repeatedly apply \(\Delta(q^a R)=2a(2\deg R+d+2a-2)q^{a-1}R+q^a\Delta R\) to a hypothetical harmonic multiple of \(q\). This contradicts (4).

Fix a Euclidean norm on \(V_N\). When \(V_N\ne\{0\}\), continuity and compactness of its two unit spheres now give a constant \(\gamma>0\) such that
\[
\|B(v,w)\|_\infty\ge\gamma\|v\|\|w\|.                            \tag{5}
\]
No assertion is made that \(\gamma\) is uniform as \(N\) grows.

## 3. Nonlinear inverse at arbitrary common brightness

Translate each body to remove the degree-one harmonic of its support. This changes neither datum, and normalized supports still tend to 1 as the original supports do. Now write \(h=1+e+f\), with \(e\) even and \(f\in V_N\). For \(Q_b=\nabla^2 b+bI\), the surface-area density of \(K\) is \(\det Q_h\). Cauchy's projection formula and injectivity of the cosine transform on even functions show that a common brightness is equivalent to a common even surface-area density \(a\). The latter is near 1 in \(C^{6,\alpha}\). Explicitly, the equation is
\[
\Phi(e,f)=
 \tfrac12\{\det(I+Q_e+Q_f)+\det(I+Q_e-Q_f)\}=a.                 \tag{6}
\]
The antipodal pullback identifies the tangent spaces in the two determinants. The derivative of \(\Phi\) in \(e\) at \((0,0)\) is \(\Delta+(d-1)\), an isomorphism from even \(C^{8,\alpha}\) to even \(C^{6,\alpha}\) by spherical spectrum and elliptic Schauder theory: its only kernel on the full sphere is the degree-one space. The Banach implicit function theorem therefore gives a unique nearby even \(e=E(a,f)\), with \(E(a,f)=E(a,-f)\) from (6). It is at least \(C^2\) jointly in \((a,f)\), since the determinant is a polynomial map between the indicated Hölder spaces. This is where unrestricted near-ball even supports enter.

For fixed \(a\) put \(F_a(f)=\mathcal D(1+E(a,f)+f)\). It is even in \(f\), since negating \(f\) reflects the body through the origin. It is jointly \(C^2\). Equation (1), \(D\mathcal D(1)=0\), and \(D_f E(1,0)=0\) give \(D_f^2F_1(0)=2B\). Consequently \(R_a(f)=F_a(f)-F_a(0)-Q(f)\) has \(D_fR_a(0)=0\) and, uniformly for \(a,f\) sufficiently near \(1,0\),
\[
\|D_f R_a(f)\|\le \epsilon\,\|f\|,
\]
where \(\epsilon>0\) can be chosen less than \(\gamma\). Indeed along the radial segment from 0 to \(f\), the norm of \(D_f^2 R_a\) is at most \(\epsilon\) by continuity. If two bodies have common \(a\) and common \(M\), then \(F_a(f)=F_a(g)\). We may replace \(g\) by \(-g\) and assume \(\|f-g\|\le\|f+g\|\). Along the straight segment from \(f\) to \(g\), the norm of its argument is at most \(\max(\|f\|,\|g\|)\le\|f+g\|\). Therefore
\[
\|Q(f)-Q(g)\|_\infty
  =\|R_a(f)-R_a(g)\|_\infty
  \le\epsilon\,\|f-g\|\|f+g\|.
\]
But \(Q(f)-Q(g)=B(f-g,f+g)\), and (5) forces \(f=\pm g\). Equation (6) then gives the same even part. If \(V_N=\{0\}\), just use (6) with \(f=g=0\). This proves the two-body claim.

If \(P_K,M_K\) are separately constant, compare the centered \(K\) to every rotation of \(K\). The cutoff and the neighborhood persist under rotation (take invariant Hölder norms or shrink the neighborhood by equivalence of norms). Every rotated centered body is \(K\) or \(-K\). The rotation orbit is connected, so it consists of \(K\) alone and \(K\) is a Euclidean ball. The argument gives no unrestricted theorem: the two-unit-sphere compactness and the highest harmonic in §2 both use the fixed finite cutoff.
