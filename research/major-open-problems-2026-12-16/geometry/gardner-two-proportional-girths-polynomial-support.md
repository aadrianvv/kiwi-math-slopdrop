# Two proportional girths determine convex bodies with polynomial support

A support function is called polynomial here if its restriction to the unit sphere is a finite sum of spherical harmonics, equivalently the restriction of an ambient polynomial. No bound on its degree is fixed.

**Theorem.** Let \(1\le i<j\le k<n\). Let \(K,H\) be convex bodies in \(\mathbb R^n\) with polynomial support and with \(H\) centrally symmetric. If there are constants \(\lambda_i,\lambda_j>0\) such that
\[
 V_s(K|U)=\lambda_s V_s(H|U)
 \qquad(U\in G(n,k),\ s\in\{i,j\}),
 \tag{1}
\]
then \(K=cH+a\) for some \(c>0\) and \(a\in\mathbb R^n\). Here \(V_s\) denotes the \(s\)-th intrinsic volume inside the projection space. If \(i=1\), only \(K\) needs to be assumed to have polynomial support.

This is a finite-harmonic case of the proportional-girth rigidity question in Gardner's *Geometric Tomography*, 2nd ed., Problem 3.9, p. 125. [Gardner's author update, p. 3 correction to p. 134 and pp. 9–10](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=10) distinguishes the original intrinsic-volume data of projections from the formally stronger two proportional projection functions (proportional \(s\)-volume on every \(s\)-plane for each of the two orders). The theorem also covers the latter data by Kubota averaging inside \(k\)-planes. The constant-width/constant-brightness instance with a ball comparator is the classical Nakajima question. More general regularity but different ranges of projection orders are covered by [Howard–Hug](https://arxiv.org/abs/math/0601499), [their smooth-body paper](https://people.math.sc.edu/howard/Reprints/width.pdf), and Hug's results in the cited author update; the smooth-body paper, p. 3, also explicitly identifies the error in Haab's earlier claim in the unrestricted constant-width and hyperplane-brightness setting. No unrestricted assertion is made here.

As a one-body consequence, for a polynomial-support \(K\), \(V_s(K|U)\) cannot be proportional for all \(U\in G(n,k)\) to \(V_s((K-K)/2|U)\) for any one \(2\le s\le k\), unless \(K\) is centrally symmetric: the first girth of \(K\) and its central symmetral already agrees. In particular, this gives the polynomial-support case of the equivalent brightness formulation of Schneider's relative problem (Gardner Problem 3.5). The [non-polynomial product-of-triangles example discussed in the update at p. 9](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=9) is outside this scope.

## 1. Reduction to curvature polynomials

First work in dimension \(n=k+1\), so the projection spaces are hyperplanes. Translate the center of \(H\) to zero. Write \(m=n-1\), and on the sphere decompose the supports as \(h_K=E+O\) (even and odd parts) and \(h_H=P\) (even). Translating \(K\) removes the degree-one part of \(O\); neither the data nor the conclusion changes. Put \(A_f=\nabla_S^2 f+fI\) on \(u^\perp\), and write \(\sigma_s\) for the \(s\)-th elementary symmetric polynomial in a symmetric endomorphism's eigenvalues.

For each of the two orders in (1), the corresponding identity on \(S^{n-1}\) is
\[
 \frac{\sigma_s(A_E+A_O)+\sigma_s(A_E-A_O)}2
 =\lambda_s\,\sigma_s(A_P). \tag{2}
\]
To see this, apply Cauchy's projection formula to \(K+tB^n\). Its surface area density is \(\det(A_{h_K}+tI)\); this formula for \(C^2\) support does not require a strictly positive support Hessian, by the area formula for \(u\mapsto \nabla_S h_K(u)+h_K(u)u\), using the unique outward normal at almost every boundary point. Alternatively use the positive \(t\) bodies and pass to polynomial coefficients. On the projection side apply the Steiner formula in \(u^\perp\), since adding \(tB^n\) becomes adding \(tB^{m}\). The \(t^{m-s}\) coefficient shows that \(V_s(K|u^\perp)\) is, up to a constant depending only on \(m,s\), the cosine transform of \(\sigma_s(A_{h_K})\). The transform is injective on even functions, and the curvature matrices at antipodes have the stated even/odd signs (identify the tangent hyperplanes). This proves (2).

If \(i=1\) and only \(h_K\) is initially known to be polynomial, first use the mean-width formula inside the projection: \(V_1(K|u^\perp)\) is a fixed multiple of \(\int_{S^{n-1}\cap u^\perp}h_K(v)\,dv\). The Funk transform is injective on even functions. Thus \(E=\lambda_1 P\) and the symmetric comparator is automatically polynomial. This argument uses only continuity of its support.

## 2. The highest homogeneous term

Use the canonical polynomial representatives that are sums of homogeneous harmonic polynomials. The following computation applies more generally to \(F=\sum_a z_a F^{(a)}\), where the \(z_a\)'s are scalar indeterminates and each polynomial \(F^{(a)}\) has top harmonic \(Q_a\ne0\) of degree \(d_a\). Suppose all the \(d_a\) used below differ from 1. We represent \(\sigma_s(A_F)\) by a polynomial in \(x,z\) on the unit sphere. In any coefficient of total degree \(s\) in \(z\), assign weight \(d_a\) to each occurrence of \(z_a\). The coefficient's degree in \(x\) is at most the sum of those weights, and at that assigned highest degree all coefficients are given by the corresponding terms of
\[
 \binom m s\,L^s+\binom{m-1}{s-1} L^{s-1}J,\qquad
 L=\sum_a (1-d_a)z_a Q_a,\quad
 J=\sum_a d_a(1-d_a)z_a Q_a . \tag{3}
\]

Indeed let \(M=D^2 F\) be the ambient Hessian, \(M_T\) its compression to \(x^\perp\) on \(|x|=1\), and \(b=F-x\cdot\nabla F\). Then \(A_F=M_T+bI\). In
\(\sigma_s(M_T+bI)=\sum_{h=0}^s\binom{m-h}{s-h}b^{s-h}\sigma_h(M_T)\),
the first two terms give (3): the top part of \(b\) for index \(a\) is \((1-d_a)Q_a\), and the compressed trace is \(\operatorname{tr}M-x^{\mathsf T}Mx\), with top part \(d_a(1-d_a)Q_a\) by Euler's identity. For \(h\ge2\) use the exact polynomial representative on the sphere
\[
 \sigma_h(M_T)=\sigma_h(M)+
       \sum_{r=1}^h(-1)^r\sigma_{h-r}(M)\,x^{\mathsf T}M^r x .
\]
This follows by taking the coefficient of the adjugate identity
\(\det(tI_{m}+M_T)=x^{\mathsf T}\operatorname{adj}(tI_n+M)x\).
A term using \(h\) Hessians lowers the sum of their input degrees by \(2h\); the two explicit \(x\)'s add at most two, so for \(h\ge2\) every such contribution has a deficit of at least two. Lower harmonic inputs have strictly smaller degree as well. This proves (3) without any assumption about curvature eigenvalue multiplicities.

We will compare the top terms modulo \(q(x)=|x|^2\). A polynomial vanishing on the real unit sphere is divisible by \(q-1\): divide by \(x_n^2+|x'|^2-1\) and evaluate the linear-in-\(x_n\) remainder on both hemispheres. Thus a purported identity cannot have an unmatched top homogeneous term nonzero modulo \(q\). Over \(\mathbb C\), \(q=\sum x_l^2\) is irreducible for \(n\ge3\), since a product of two linear factors has quadratic rank at most two; the quotient by \(q\) is an integral domain. No nonzero homogeneous harmonic polynomial is divisible by \(q\): applying the Laplacian to \(q^a R\), for homogeneous \(R\), gives \(2a(2\deg R+n+2a-2)q^{a-1}R+q^a\Delta R\), so harmonicity would force successive extra divisibility until zero. In particular all the nonzero products of top harmonics used below are nonzero modulo \(q\).

## 3. Comparing the two orders

Let \(e=\deg E\) and \(p=\deg P\) (nonnegative even), and if \(O\ne0\) let \(\ell=\deg O\) (odd, at least 3). The even average in (2) retains exactly even counts of \(O\). For a term with \(r\) such factors in order \(s\), (3) has degree bound \((s-r)e+r\ell\), attained modulo \(q\) with a nonzero multiple of \(E_e^{s-r}O_\ell^r\). Indeed apart from the nonzero factor \((1-e)^{s-r}(1-\ell)^r\), the coefficient is
\[
 \binom m s\binom s r+
 \binom{m-1}{s-1}
 \left(e\binom{s-1}{r}+\ell\binom{s-1}{r-1}\right)>0 ,
\]
with out-of-range binomials zero. The same formula for the pure even comparator gives degree \(sp\).

If \(O\ne0\) and \(\ell>e\), then for any even order \(s\) the left top degree is \(s\ell\), which would imply \(p=\ell\), impossible by parity. If both orders are odd, each gives \(sp=(s-1)\ell+e\) (also for \(s=1\)), and subtraction at the two distinct orders again forces \(p=\ell\). Thus this case is impossible.

In the remaining case \(O=0\) or \(\ell<e\), the top terms give \(p=e\) and \(E_e^s=\lambda_s P_e^s\) modulo \(q\) for both orders; the common coefficient in (3) is nonzero. Factoring at one order over \(\mathbb C\) in the integral domain gives \(E_e=cP_e\) modulo \(q\), with \(c^s=\lambda_s\). The scalar \(c\) is real, since conjugation gives \((c-\bar c)P_e=0\) modulo \(q\). The two top harmonics then agree as polynomials after scaling (their difference is harmonic and divisible by \(q\)). Both \(\lambda_s=c^s\). Replace \(P\) algebraically by \(cP\), even if this scalar is provisionally negative, so the identities now have coefficient one and \(P_e=E_e=:Q\).

Let \(D=E-P\), which is zero or has even degree \(d<e\). The term \(\sigma_s(A_E)-\sigma_s(A_P)\), if \(D\ne0\), has top degree \((s-1)e+d\): expand in \(P,D\) and keep the unique term with one \(D\) at maximal weight. Its top coefficient is nonzero modulo \(q\) by (3). If \(i=1\), the order-one equation has no odd contribution, so it already gives \(D=0\) by this degree comparison. For orders \(s\ge2\), the odd contribution if \(O\ne0\) has top degree \((s-2)e+2\ell\), from the term with two odd factors; all higher even counts have strictly smaller weight. If either contribution is present without the other, or if both are present with distinct top degrees, (2) is impossible at any fixed \(s\ge2\). The only case left to rule out has \(i,j\ge2\), \(D,O\ne0\), and
\[
 d+e=2\ell. \tag{4}
\]

Put \(a_0=1-e,\ d_0=1-d,\ b_0=1-\ell\). For order \(s\), the coefficient from one \(D\) in (3) is
\[
 a_0^{s-1}d_0\,\binom m s\,s\left(1+\frac{d+(s-1)e}{m}\right) Q^{s-1}D_d .
\]
The coefficient from two odd factors is
\[
 a_0^{s-2}b_0^2\,\binom m s\,\frac{s(s-1)}2
     \left(1+\frac{(s-2)e+2\ell}{m}\right)Q^{s-2}O_\ell^2 .
\]
These are the respective mixed terms of (3), using \(\binom{m-1}{s-1}=(s/m)\binom m s\). By (4) the parenthesized factors coincide. Divide the top-degree equation modulo \(q\) by the common nonzero scalar and \(Q^{s-2}\) in the integral domain, obtaining
\[
 a_0 d_0\,Q D_d+\frac{s-1}{2}b_0^2 O_\ell^2=0\pmod q.
\]
Subtracting the equations at \(s=i,j\) is impossible because \(O_\ell^2\not\equiv0\bmod q\). Hence \(D=O=0\). The original \(P=h_H\) was positive and \(E=h_{(K-K)/2}\) is positive, so the eventual identity \(E=c h_H\) forces \(c>0\). Restoring translations proves the theorem for hyperplane data.

## 4. Fixed projection dimension

For arbitrary \(k<n\), restrict to any \((k+1)\)-space \(V\) and the projected bodies \(K|V,H|V\). Their supports are still polynomial restrictions when required, their \(k\)-plane data inside \(V\) are exactly (1), and the comparator remains symmetric. The hyperplane result in \(V\) gives homothety with scale \(c_V=\lambda_i^{1/i}>0\), the same for every \(V\). The homogeneous support difference \(h_K-c_V h_H\) therefore restricts to an ambient linear form on each such \(V\). Every pair of vectors and its sum lie in some \((k+1)\)-space, so this difference is additive; by continuity it is globally linear. This proves one homothety in \(\mathbb R^n\).
