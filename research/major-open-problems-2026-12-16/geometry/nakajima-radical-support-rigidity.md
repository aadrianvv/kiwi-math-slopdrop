# Nakajima rigidity when a power of the odd support is rational

Research proof, 17 December 2026. The fractional-pole and null-ray arguments have been independently checked.

**Theorem.** Let \(K\subset\mathbb R^d\), \(d\ge3\), be a convex body of constant width \(2R\), and put \(f=h_K/R-1\) on the sphere. Suppose that for some integer \(s\ge1\) the function \(f^s\) is the restriction of a rational function \(F\) on
\[
Q=\{z\in\mathbb C^d:z\cdot z=1\}
\]
regular in a neighborhood of the entire real sphere. If \(K\) has constant \(k\)-projection volume for some \(2\le k\le d-1\), then \(K\) is a ball up to translation.

No smoothness of \(f\) at its zeros and no assumption on the type of the rational denominator are imposed. The class \(s\ge1\) strictly contains the rational-support class: for example a sufficiently small multiple of \(u_1(2+u_2^2)^{1/s}\), \(s>1\), is the odd part of a smooth constant-width support, has polynomial \(s\)-th power, and is not rational on \(Q\), since \(2+z_2^2\) has simple-zero divisors. Of course the theorem precludes constant brightness for this example. The claim is not for arbitrary algebraic support functions.

## 1. Analytic identity and absence of finite poles

Scale \(R=1\), and let \(m=d-1\). Oddness of \(f\) follows from constant width. Moreover \(f\) is \(C^1\) on the real sphere: the supporting face in any nonzero direction of \(K+(-K)=2B\) is the Minkowski sum of the corresponding faces of \(K\) and \(-K\), so each of these faces is a singleton. The maximizing point of a compact convex body is continuous where it is unique, and gives the gradient of its support function. If \(f\not\equiv0\), take a real open patch where \(F=f^s\ne0\). There \(f\) is the real-analytic local root of \(F\). Write \(B[f]=\nabla_S^2 f+fI\).

Assume first full brightness \(k=m\). The Cauchy projection formula and injectivity of the cosine transform on even measures say that the even part of the surface-area measure of \(K\) is a constant multiple of spherical measure. On the patch this gives an analytic identity
\[
 \sum_{\substack{0\le j\le m\\ j\ {\rm even}}} \sigma_j(B[f])=\beta,\qquad \beta>0.
 \tag{1}
\]
Indeed the reflected support is \(1-f\) there; locally \(C^2\) supports have area density \(\det B[h]\). For local positive definite radius form this is the Jacobian of the support-point parametrization \(h(u)u+\nabla_Sh(u)\); for semidefinite radius form add \(\epsilon\) to the support of the same body, then use weak continuity of surface area measure and local uniform convergence of the densities. Thus global smoothness is not needed. This is the standard reduction in Howard–Hug, [*Smooth convex bodies with proportional projection functions*, §3](https://people.math.sc.edu/howard/Reprints/width.pdf#page=5).

The identity (1) continues analytically from that real patch to local holomorphic \(s\)-th roots of \(F\) reached by paths in the complement in \(Q\) of its zeros and poles. Starting from a real open subset suffices by holomorphic uniqueness on a maximal totally real chart. The complement is path connected: \(Q\) is connected and smooth, and removing its proper complex algebraic subsets (of real codimension at least two) does not disconnect it, by generic perturbation of paths in a finite local stratification. The continuation of \(f\) may have monodromy, but (1) holds for each reached germ; a reached germ suffices at every location used in the proof.

If \(F\) has a pole of order \(b>0\) along an irreducible divisor \(D\), then \(D\) is disjoint from the real sphere. Apply the nearest-point divisor lemma in the earlier [rational-support rigidity companion](nakajima-rational-support-rigidity.md), §2, avoiding singular points, all other zero and pole components, and zero leading coefficients. It supplies a smooth point \(u\) of \(D\) whose bilinear tangent metric is nondegenerate and whose second fundamental form \(\mathcal B\) in \(Q\) for the bilinear unit normal satisfies \(\sigma_q(\mathcal B)\ne0\) for \(0\le q\le m-1\). In a local equation \(t\) for the divisor, a reached branch has \(f=t^\alpha q\), where \(\alpha=-b/s<0\), \(q\) is holomorphic, and \(q(u)\ne0\); this means the equality on a local simply connected sector of the punctured neighborhood.

For clarity the same polar computation as in §3 of that companion works for fractional \(\alpha\). In a bilinear-orthonormal frame normal and tangent to the levels of \(t\), with \(\nabla t=\nu N\) at \(u\), the normal diagonal of \(B[f]\) has leading order \(t^{\alpha-2}\), coefficient \(\alpha(\alpha-1)q(u)\nu^2\). The mixed entries are \(O(t^{\alpha-1})\); the tangential block has leading order \(t^{\alpha-1}\), matrix \(-\alpha q(u)\nu \mathcal B\). This follows by the product rule for \(\nabla_S^2(t^\alpha q)\), and \(\nabla_S^2t|_{T_uD}=-\nu\mathcal B\). Along a transverse sector, the leading order of \(\sigma_j(B[f])\), \(j\ge1\), is therefore precisely \(t^{j(\alpha-1)-1}\), with coefficient
\[
 \alpha(\alpha-1)q(u)\nu^2(-\alpha q(u)\nu)^{j-1}\sigma_{j-1}(\mathcal B)\ne0 .
\]
Only minors using the normal diagonal can have this order. The largest even \(j=2\lfloor m/2\rfloor\) strictly dominates all smaller terms as \(t\to0\), contradicting (1). Thus \(F\) has no poles. Since \(Q\) is smooth normal affine, the absence of codimension-one poles makes \(F\) a polynomial restriction.

## 2. At infinity the effective degree must be one

Take a polynomial representative \(F=\sum_{i=0}^D F_i\) of minimal degree \(D\), with each \(F_i\) homogeneous in the ambient space. If \(D=0\), the continuous odd function \(f\) has a zero and \(F\) must vanish, so we are done. Otherwise \(F_D\) is not divisible by \(z\cdot z\), since such a top term could be lowered modulo \(z\cdot z-1\). The nondegenerate quadratic is irreducible for \(d\ge3\), so choose nonzero \(v\) with \(v\cdot v=0\) and \(F_D(v)\ne0\). Choose \(w\) with \(w\cdot w=0\) and \(v\cdot w=1\) (start with a vector of product one with \(v\), then subtract half its square times \(v\)). The path \(u(t)=tv+(2t)^{-1}w\) lies in \(Q\).

Put \(\ell=D/s>0\). Along sufficiently large positive \(t\), reach one local branch of \(F^{1/s}\) and continue it along this path. Use also that same branch as a holomorphic ambient function in the rescaled neighborhood of \(v\), since \(t^{-D}F(tz)\) stays nonzero near \(v\) and converges there to \(F_D(z)\). In local \(C^2\) (in fact holomorphic) convergence, after rescaling by \(t^{-\ell}\) this ambient branch converges to a root \(G(z)\) of \(F_D(z)\) near \(v\), with \(c=G(v)\ne0\). The local homogeneous identity for \(G\) under multipliers close to 1 gives Euler's identities of degree \(\ell\). At \(u=u(t)\), put \(H=\nabla^2_{\mathbb C^d}f\) and \(\tau=f-u\cdot \nabla_{\mathbb C^d} f\). The convergence and the Euler identities give
\[
 H=O(t^{\ell-2}),\qquad \tau=(1-\ell)c\,t^\ell+o(t^\ell),\qquad
 -u^{\mathsf T}Hu=\ell(1-\ell)c\,t^\ell+o(t^\ell).
 \tag{2}
\]
On \(Q\) the form \(B[f]\) is the tangential compression of \(H+\tau I\), by the restriction formula for Hessians. For a formal variable \(x\) its characteristic polynomial with plus sign equals
\[
 \det(xI+B[f])
 =u^{\mathsf T}\operatorname{adj}((x+\tau)I+H)u
 =(x+\tau)^m+(x+\tau)^{m-1}(\operatorname{tr}H-u^{\mathsf T}Hu)
   +\sum_{r\ge2}(x+\tau)^{m-r}u^{\mathsf T}N_r(H)u ,
 \tag{3}
\]
where \(N_r\) is homogeneous of degree \(r\) in the Hessian entries and \(r\le m\). The first equality is the normal-direction cofactor, using \(u\cdot u=1\); the second is the elementary adjugate expansion. Coefficient \(x^{m-j}\) in the summands with \(r\ge2\) is \(O(t^{j\ell-2r+2})\), since each ambient Hessian loses two powers and the outside \(u\)'s cost only two. Thus if \(\ell\ne1\),
\[
 \sigma_j(B[f])
 =\left(\binom mj+\ell\binom{m-1}{j-1}\right)((1-\ell)c)^j t^{j\ell}
    +o(t^{j\ell})\qquad(j\ge1).
\]
The coefficient is nonzero. The largest even \(j\) in (1) strictly dominates the smaller terms because \(\ell>0\), a contradiction. Consequently \(D=s\).

## 3. Zeros on great circles and lower orders

On any real great circle \(C\), \(F|_C\) is a trigonometric polynomial of degree at most \(s\). If it is not identically zero, \(f|_C\), being continuous and odd under the antipodal map, has an antipodal pair of zeros. Because \(f|_C\) is \(C^1\), at each such angle \(t_0\) one has \(F(t)=f(t)^s=O(|t-t_0|^s)\). Thus each of the two zeros has analytic multiplicity at least \(s\) in \(F|_C\). Writing \(z=e^{it}\), the polynomial \(z^s F(t)\) has degree at most \(2s\). Its two roots \(z_0,-z_0\) exhaust the degree with multiplicity \(s\) each; therefore \(F|_C\) is a constant times \(\sin^s(t-t_0)\). On each open semicircle, \(f(t)/\sin(t-t_0)\) is a constant real \(s\)-th root of that constant, by continuity. The two constants agree because \(f|_C\) is differentiable at \(t_0\). Hence \(f|_C\) is linear on the circle, also trivially if \(F|_C\equiv0\). The degree-one homogeneous extension to \(\mathbb R^d\) is additive on any pair, since every pair spans a subspace of dimension at most two, and is a global linear function. This proves the assertion for full brightness.

For \(2\le k<d-1\), restrict to each \((k+1)\)-plane \(W\). The support is the restriction to \(S^{d-1}\cap W\), the width stays two, and brightness there is the given constant \(k\)-projection volume. The rational representative restricts without a denominator ambiguity: one may write \(F=P/Q_0\) with \(Q_0\) nonvanishing on the real sphere. Indeed take finitely many local rational representatives \(P_i/Q_i\) whose nonvanishing-denominator opens cover that sphere, then use \((\sum_iP_i\overline{Q_i})/(\sum_iQ_i\overline{Q_i})\), with coefficientwise conjugation. This denominator stays positive on the real sphere, including in \(W\). The full-brightness result in \(W\) shows that the odd part there is linear. Applying this to a \(W\) containing any given pair of vectors gives global linearity as before.

## Prior and scope

The same project’s [rational-support rigidity companion](nakajima-rational-support-rigidity.md), Theorem A, gives the case \(s=1\) and supplies the complex nearest-point curvature lemma and polar expansion; its §4 provides the related single-Hessian polynomial argument. The new steps are using a fractional root through every complex pole, the effective-degree obstruction at infinity, and the great-circle zero multiplicities when the effective degree is exactly one. This is not a new proof of the whole three-dimensional theorem, already known by [Howard](https://ralph-howard.com/Papers/Reprints/brightness.pdf), or the orders already covered by [Howard–Hug](https://arxiv.org/abs/math/0601499), Theorems 1.2–1.3. Targeted searches for algebraic, rational-power and square-root support rigidity found no matching higher-dimensional result. Neither arbitrary algebraic extensions not of this form nor arbitrary analytic support are claimed.
