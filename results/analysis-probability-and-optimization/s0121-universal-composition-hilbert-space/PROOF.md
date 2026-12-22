# No nonconstant Hilbert space on a higher-dimensional ball supports all composition operators

For \(d\ge2\), let \(\mathcal H\) be a complex Hilbert space of actual holomorphic scalar functions on the Euclidean unit ball \(B_d\). If every holomorphic self-map \(\phi:B_d\to B_d\) induces a bounded operator \(C_\phi f=f\circ\phi\) on \(\mathcal H\), all functions in \(\mathcal H\) are constant.

More precisely, for a Hilbert space with continuous point evaluations, it already suffices to require the operators for all linear unitaries, one fixed hyperbolic ball automorphism, and one fixed rank-one quadratic map. The Hilbert norm is not assumed to be rotation-invariant initially, and no containing space, radial-weight condition, presence of polynomials, or separability is required.

**Source and priority.** Cowen and MacCluer, *Some problems on composition operators*, Contemp. Math. 213 (1998), pp. 17–25, [DOI 10.1090/conm/213/02846](https://doi.org/10.1090/conm/213/02846), dated April 19, 1997. In the opening of §9 on composition operators in several variables, the [authors' manuscript, accessible text mirror](https://www.docsity.com/en/docs/some-problems-on-composition-operators/8246645/) proposes seeking a separable Hilbert space of analytic functions on the ball on which all composition operators are bounded, contrasting the Banach Lumer–Hardy spaces. The DOI publisher's body was inaccessible in this check; the mirror exposes that opening but skips the rest of the manuscript page. As usual the question is substantive for a space containing a nonconstant function. The quadratic witness below is classical: Koo–Li, *Composition operators on the ball and on strongly pseudoconvex domains*, [Pacific J. Math. 268 (2014), p. 136](https://msp.org/pjm/2014/268-1/pjm-v268-n1-p08-s.pdf#page=3), explicitly credits Shapiro with this symbol's unboundedness on standard \(H^p(B_2)\). The new assertion here is the obstruction for **every** Hilbert norm, including nonradial ones and spaces initially given without a point-evaluation assumption. The recent Lefèvre–Li–Queffélec–Rodríguez-Piazza [Theorem 1.1, Analysis & PDE 18 (2025), p. 1924](https://msp.org/apde/2025/18-8/apde-v18-n8-p04-s.pdf#page=5) characterizes disk automorphism invariance of weighted Hardy spaces and concerns the distinct §8 issue; the orbit estimate here does not need that classification. Searches for the literal several-variable question, the quadratic map, and universal RKHS boundedness found these antecedents, not the general no-go conclusion.

## 1. Reproducing evaluations and unitary renorming

If the assumption is boundedness of all self-maps, take any nonzero \(f\in\mathcal H\) and a point \(x\) with \(f(x)\ne0\). The constant self-map with value \(x\) implies \(1\in\mathcal H\). Applying each constant self-map gives \(|f(x)|\|1\|\le \|C_{\mathrm{const}\,x}\|\|f\|\) for every \(f\), so all evaluations are bounded. This step is unnecessary if bounded evaluations are assumed directly.

Write \(T_U f(z)=f(U^{-1}z)\) for the representation of \(U(d)\). For fixed \(f\) and any \(v\) in the finite linear span of the evaluation representers, \(U\mapsto\langle T_U f,v\rangle\) is continuous by pointwise continuity. This span is dense since a holomorphic function zero at every point is zero. Consequently \(\|T_U\|\) is lower semicontinuous, as the supremum over unit \(f\) and unit \(v\) in that span of those absolute matrix coefficients. Its closed sublevel sets cover \(U(d)\). By Baire one has nonempty interior; right-translating that open set by the inverse of one of its elements and using the representation law gives a bounded operator norm on a neighborhood of the identity. Finite translates cover the compact group, proving \(M:=\sup_U\|T_U\|<\infty\). Since the inverse also has norm at most \(M\), averaging the inner product over normalized Haar measure gives an equivalent Hilbert norm, for which all \(T_U\) are unitary. The uniform norm bound makes \(U\mapsto T_U f\) weakly continuous by approximating test vectors in the evaluation span. Its norm is lower semicontinuous, so the averaged inner products are measurable by polarization. In this norm the specified composition operators and evaluations stay bounded.

Fourier projections over any diagonal torus acting in the coordinates may be defined weakly by integrating the bounded matrix coefficients, and commute with point evaluation. Thus homogeneous Taylor parts and coordinate-torus monomial projections belong to \(\mathcal H\). If a nonconstant function belongs to \(\mathcal H\), select a nonzero homogeneous part \(P_m\) of degree \(m\ge1\). Rotate so its value at \(e_1\) is nonzero; projecting onto terms independent of \(z_2,\ldots,z_d\) then shows \(z_1^m\in\mathcal H\).

## 2. A hyperbolic automorphism forces polynomial lower bounds

Fix \(a=1/3\) and let
\[
A(z)=\left(b(z_1),\,\frac{\sqrt{1-a^2}}{1+a z_1}z_2,\ldots,\frac{\sqrt{1-a^2}}{1+a z_1}z_d\right),
\qquad b(w)=\frac{w+a}{1+a w}.
\]
The identity \(1-|A(z)|^2=(1-a^2)(1-|z|^2)/|1+a z_1|^2\), and the inverse obtained by replacing \(a\) by \(-a\), show that \(A\) is a ball automorphism. The coefficient of \(z_1\) in \(b(z_1)^m\) is \(m a^{m-1}(1-a^2)\ne0\), so \(C_A\) followed by a Fourier projection puts \(z_1\) in \(\mathcal H\). Applying \(C_A\) again gives \(b(z_1)\in\mathcal H\). Its coefficient \((1-a^2)(-a)^{n-1}\) of \(z_1^n\) is nonzero for every \(n\ge1\). Write \(\beta_n=\|z_1^n\|^2>0\) in the averaged norm.

For \(j\ge1\), \(A^j(0)=r_j e_1\) with \(r_j=(2^j-1)/(2^j+1)\), by conjugating \(b\) with the Cayley map. If \(j=\lceil\log_2(4n)\rceil\), then \(r_j\ge 1-1/(2n)\) and \(r_j^n\ge1/2\). Set \(L=\max(1,\|C_A\|)\) and \(D=\|\mathrm{ev}_0\|>0\). Thus
\[
\tfrac12\le |(C_A^j z_1^n)(0)|\le D L^j\sqrt{\beta_n}.
\]
In particular \(\beta_n\ge c (n+1)^{-2\log_2 L}\), with a positive constant independent of \(n\).

## 3. Shapiro's quadratic map forces faster than every power

In the averaged norm, rotating \(z_1\) within the first two coordinates shows that for any \(0<t<1\), \(\|\big(\sqrt t\,z_1+\sqrt{1-t}\,z_2\big)^k\|^2=\beta_k\). Its mixed monomials belong to the space by torus projection and are mutually orthogonal. Hence
\[
\beta_k=\sum_{i=0}^k {k\choose i}^2 t^i(1-t)^{k-i}\|z_1^i z_2^{k-i}\|^2 .
\]
Uniqueness in the Bernstein basis (divide by \((1-t)^k\) and use \(t/(1-t)\)) gives \(\|z_1^i z_2^{k-i}\|^2=\beta_k/{k\choose i}\).

Now \(\Phi(z)=(2z_1z_2,0,\ldots,0)\) maps the open ball into itself, because \(2|z_1z_2|\le |z_1|^2+|z_2|^2<1\). Bounded \(C_\Phi\) would imply
\[
\frac{4^n}{\binom{2n}{n}}\beta_{2n}=\|C_\Phi z_1^n\|^2\le\|C_\Phi\|^2\beta_n.
\]
The central binomial bound gives \(\beta_{2n}\le C n^{-1/2}\beta_n\). At \(n=2^j\), iteration gives \(\beta_{2^j}\le\beta_1 C^j 2^{-j(j-1)/4}\), contradicting the polynomial lower bound proved in §2. This proves the theorem. The one-dimensional Hardy Hilbert space is the classical opposite case.
