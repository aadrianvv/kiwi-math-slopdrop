# Universal conditional averaging on compact groups

**Theorem.** Let \(G\) be a compact second-countable group, not necessarily abelian. A Borel probability \(\mu\) satisfies
\[
  \mathbb E[Y_e\mid M]=M,\qquad M=\int_GY_x\,\mu(dx),
\tag{1}
\]
for every real jointly measurable field with left-translation-stationary finite-dimensional distributions and \(\mathbb E|Y_e|<\infty\), if and only if there are a closed subgroup \(K\leq G\) and a continuous homomorphism
\[
  b:\mathbb R\longrightarrow N_G(K)/K
\tag{2}
\]
such that \(\mu\) is the lift of the law of \(b(E)\), \(E\sim\operatorname{Exp}(1)\), by uniform normalized Haar probability on the corresponding \(K\)-cosets. Here \(N_G(K)\) is the normalizer. The trivial \(b\) gives Haar probability on \(K\). The field need not be Markov. Only stationary tests formed by translating real representative functions by a uniform point, and only their quadratic and cubic mixed moments, are needed for necessity.

**Scope.** This is the compact noncommutative counterpart to the [locally compact abelian classification](pitman-yor-exponential-averaging-lca-characterization.md), motivated by [Pemantle–Peres–Pitman–Yor, Proposition 3.8](https://arxiv.org/pdf/math/0404097#page=11). The one-sided exponential sampling identity itself is older, and for a trivial ray this is ordinary group averaging. No noncompact nonabelian statement is claimed.

## 1. The range is an algebra, and the reciprocal is a derivation

Let \(m\) be normalized Haar probability and \(Tf(u)=\int f(ux)\,\mu(dx)\). Write \(\mathcal P\) for the complex Peter–Weyl representative functions, finite sums of matrix coefficients of continuous finite-dimensional unitary representations. The basic Peter–Weyl decomposition, multiplicativity of \(\mathcal P\), and its uniform density in \(C(G)\) are used throughout. The operator \(T\) commutes with left translations and preserves the full finite-dimensional coefficient space for each fixed irreducible representation, as does its Hilbert adjoint. It preserves real-valued functions.

Take \(Y_x=f(Ux)\), \(U\sim m\), first for real \(f\in\mathcal P\). Equation (1) gives
\[
  \int(f-Tf)Tf\,dm=0,\qquad \int(f-Tf)(Tf)^2\,dm=0.
\tag{3}
\]
By polarization of the quadratic identity, \(T+T^*=2T^*T\) (use real functions, then complexify using conjugation invariance). Hence \(2T-I\) is an isometry, and is unitary on every full finite-dimensional coefficient space because it maps each such space to itself. In particular \(T\) is normal there. Inside \(\mathcal P\) write \(\mathcal P=\mathcal R\oplus\mathcal H\) orthogonally with \(\mathcal H=\ker T\cap\mathcal P\), \(\mathcal R=T\mathcal P\); this follows from that finite-block normality and holds both over the reals and over the complexes. The inverse of \(T|_{\mathcal R}\) is well defined on \(\mathcal R\), preserving each finite block.

Polarize the cubic identity. If one input lies in \(\mathcal H\) and two others have images \(g_1,g_2\in\mathcal R\), it reduces to \(\int h g_1g_2\,dm=0\) for every \(h\in\mathcal H\). Complex inputs are justified by multilinear extension from real tests, and \(\mathcal H\) is conjugation invariant; hence \(g_1g_2\in\mathcal R\). Thus \(\mathcal R\) is a unital conjugation-invariant algebra and is left-translation invariant. Put \(D=(T|_{\mathcal R})^{-1}-I\). Replacing the inputs in (3) by inverse images gives
\[
\int (Dg)g\,dm=0,\qquad \int (Dg)g^2\,dm=0
\qquad(g\in\mathcal R\text{ real}).
\]
After polarization, skew-symmetry applied to \(g_1g_2,g_3\) turns the cubic identity into
\[
 \int \bigl(D(g_1g_2)-(Dg_1)g_2-g_1Dg_2\bigr)g_3\,dm=0.
\]
The term in parentheses lies in \(\mathcal R\); testing by its conjugate proves Leibniz's rule. Also \(D\) commutes with left translations, preserves real functions and each full coefficient-block intersection with \(\mathcal R\), and \(D1=0\).

## 2. Integrate the derivation without Lie or regularity hypotheses

Say \(x\sim y\) when all functions in \(\mathcal R\) agree there. The equivalence is left-invariant, so the class \(K\) of \(e\) is a subgroup: for \(x,y\sim e\), left-invariance gives \(xy\sim x\sim e\) and \(x^{-1}\sim e\). It is closed, and all classes are the left cosets \(xK\). By definition the descended algebra separates points of \(G/K\), so Stone–Weierstrass gives uniform density in \(C(G/K)\). In particular the \(L^2(m)\) closure of \(\mathcal R\) is the right-\(K\)-invariant \(L^2\) subspace (normalize quotient Haar pushforward). Right-\(K\) Haar averaging \(P_K\) is its orthogonal projection. It maps \(\mathcal P\) into \(\mathcal P\), since right averaging a matrix coefficient only averages one of its vectors. The orthogonal decomposition above gives \(\left.P_K\right|_\mathcal P\) as projection onto \(\mathcal R\) with kernel \(\mathcal H\).

For complete detail on exponentiation, take a finite-dimensional real subspace \(V\) of \(\mathcal R\) invariant under \(D\) and all left translations. Every finite list of real functions in \(\mathcal R\) belongs to such a \(V\), by taking the sum of the finitely many relevant full coefficient blocks intersected with the real range. The evaluation map \(\Phi_V:G/K\to V^*\) has image the compact orbit \(O_V\) of \(\Phi_V(eK)\) for the induced left action. This orbit is the common zero set of the real polynomials vanishing on it. Indeed for any \(\ell\notin O_V\), its compact orbit is disjoint from \(O_V\). A continuous function equal to zero on \(O_V\) and one on the other orbit is uniformly approximated on their compact union by a real polynomial. Average that polynomial over the compact group action. The averaged polynomial is constant on each of the two orbits, with unequal constants; subtract its value on \(O_V\) to separate \(\ell\) by a vanishing polynomial.

On \(V^*\) let \(L_t\ell=\ell\circ e^{tD|_V}\). Polynomial functions of \(\ell\) of degree at most \(d\) are a finite-dimensional space invariant under infinitesimal differentiation along \(L_t\). The subspace of those vanishing on \(O_V\) is invariant under that differentiation: if \(p(\Phi_V(xK))\) is identically zero, \(D\) of that relation is identically zero, and Leibniz is exactly the derivative of \(p(\Phi_V(xK)\circ e^{tD|_V})\) at zero. Exponentiating in this finite-dimensional polynomial space shows \(p(L_t\ell)=0\) whenever \(\ell\in O_V\) and \(p|_{O_V}=0\). The common-zero description gives \(L_t O_V=O_V\) (also apply \(-t\)).

For \(xK\in G/K\), any finite list of conditions
\[
 f(\Psi_t(xK))=(e^{tD}f)(xK),\qquad f\in\mathcal R ,
\tag{4}
\]
is now consistent, by using one common \(V\) for the real and imaginary parts. Compactness supplies a point satisfying every condition; separation gives uniqueness. The evaluation embedding of \(G/K\) into the product of its \(\mathcal R\)-coordinates shows joint continuity in \((t,xK)\). Equation (4) and the finite-block group law give \(\Psi_{s+t}=\Psi_s\circ\Psi_t\), in particular homeomorphisms. Commutation of \(D\) with left translations makes each \(\Psi_t\) equivariant.

An equivariant homeomorphism of \(G/K\) sends \(eK\) to a point with exactly the same stabilizer \(K\); writing that point \(aK\), its stabilizer is \(aKa^{-1}\), so \(a\in N_G(K)\). The map is \(xK\mapsto xaK\). The class of \(\Psi_{-t}(eK)\) therefore defines \(b(t)\) in (2), a continuous homomorphism: the flow group law gives the product law, with the harmless reversal of order because its one-parameter elements commute.

## 3. Identify the convolution law and prove sufficiency

On every finite coefficient-block range, \(D\) is skew-adjoint by (3), so \(e^{-tD}\) is unitary. Finite-dimensional integration by parts gives
\[
  T f=(I+D)^{-1}f=\int_0^\infty e^{-t} e^{-tD}f\,dt\qquad(f\in\mathcal R).
\]
On all of \(\mathcal P\), \(Tf=T P_K f\). By (4) we obtain \(Tf(e)=\int_0^\infty e^{-t}(P_K f)(b(t))\,dt\), which is precisely integration against the described Haar lift of \(b(E)\). Uniform density of \(\mathcal P\) determines the Borel probability.

Conversely, for such a lift choose Borel coset representatives in \(N_G(K)\), and let \(Z_t\) integrate \(Y\) over the right \(K\)-coset above \(b(t)\). A jointly measurable section exists for this quotient of compact metrizable groups (choose nested basis balls of diameters tending to zero, testing nonempty coset intersection by openness of the quotient map). Each coset has the canonical translated Haar probability. Multiplication on the left by a representative of \(b(h)\) carries the coset measures at \(b(t)\) to the ones at \(b(t+h)\), so left stationarity implies stationarity of \(Z\). This law transfer for stochastic integrals follows from finite-dimensional stationarity by taking empirical samples independently from the deterministic integration measures, applying the conditional law of large numbers, and passing to their joint limit. Integrability and joint measurability follow by Fubini, with arbitrary zero definitions on the null exceptions at deterministic times. The lift is left \(K\)-invariant as well as right \(K\)-invariant because \(b(t)\) lies in the normalizer quotient. Thus for bounded Borel \(g\),
\[
 \mathbb E[Y_e g(M)]=\mathbb E[Z_0 g(M)],
 \qquad M=\int_0^\infty e^{-t}Z_t\,dt .
\]
Finally \(A_t=e^t\int_t^\infty e^{-u}Z_u\,du\) is stationary together with \(Z_t\) by the same law transfer and has locally absolutely continuous paths with \(A_t'=A_t-Z_t\) almost everywhere. Integrability and Fubini justify these claims on all bounded \(t\)-intervals. For smooth \(F\) with compactly supported derivative, integrating the derivative of \(F(A_t)\) over a unit interval and taking expectations gives \(\mathbb E[F'(A_0)(A_0-Z_0)]=0\). Such derivatives test all finite signed measures of \(A_0\). Thus \(\mathbb E[Z_0\mid A_0]=A_0=M\); the averaging identity follows.