# Synge's repeated-incircle limit has no elementary formula

Croft–Falconer–Guy, [*Unsolved Problems in Geometry*, B25, p. 77](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html), ask for Synge's limit “specified in finite terms (i.e. by a formula involving the vertices of T₁).” The iteration takes the three actual points of contact of the ordinary incircle of the current triangle, and repeats on their triangle. Ismailescu and Jacobs, [“On Sequences of Nested Triangles,” Theorem 2 and the following paragraph, printed p. 172](https://dynamicmathematicslearning.com/Ismailescu-Jacobs2006-OnSequencesOfNestedTriangles.pdf#page=4), prove convergence and the angle recursion, and explicitly leave the finite-form question open. Croft–Falconer–Guy also trace this question to Moser and Pach, *Research Problems in Discrete Geometry*, Problem 69. Clemenz and Odehnal, [“Limits of Triangle Centers,” KoG 29 (2025), §3.2.2, pp. 49–50](https://hrcak.srce.hr/file/493239#page=6), study this very same intouch iteration numerically and prove regularization of the triangle angles; their discussion points to algebraic complexity, not a proof of nonalgebraicity of the limiting point.

**Theorem.** Already on a one-parameter family of nondegenerate isosceles triangles with fixed unit circumcircle, the coordinate of the repeated-incircle limit is differentially transcendental: with the input vertices given by Laurent polynomials in a parameter \(w\), the coordinate solves no nonzero polynomial differential equation over \(\mathbb C(w)\), linear or nonlinear. Consequently there is no formula for Synge's point by finitely many elementary operations on the vertex coordinates, allowing algebraic branches, logarithms, exponentials and trigonometric functions. An unrestricted language using named special functions or implicitly defined limits is not ruled out.

## 1. The exact entire function

Identify the plane with \(\mathbb C\). Set \(q=-1/2\), \(u=\pi/3+t\), and take the triangle \(1,e^{2iu},e^{-2iu}\) with \(|t|<\pi/12\) real. The angles are \(\pi-2u,u,u\). Its incenter lies on the real axis at
\[
D(t)=2\cos u-1.
\]
Indeed the apex weight in the side-length barycenter is \(2\sin(2u)\) and the other two weights are \(2\sin u\), giving \((\cos u+\cos(2u))/(1+\cos u)\). The inradius is \(r=D(t)-\cos(2u)=2\cos u(1-\cos u)\). The three outward unit edge normals are \(-1,e^{iu},e^{-iu}\). Hence the contact triangle is the translation by \(D(t)\) of the scaled triangle with vertices \(1,e^{2iu'},e^{-2iu'}\), where the **signed** scale is \(-r\) and \(u'=\pi/2-u/2=\pi/3+qt\).

Write \(P(t)=2\sin^3 u\cos u\), the product of the three angle sines. The angle recursion \(\alpha'_i=(\pi-\alpha_i)/2\) and \(r/R=4\prod_i\sin(\alpha_i/2)\) give \(r=P(t)/(2P(qt))\), since \(\prod_i\sin\alpha_i=8\prod_i\sin(\alpha_i/2)\cos(\alpha_i/2)\). The signed scale after \(n\) iterations is therefore \(q^nP(t)/P(q^nt)\). Summing the successive circumcenter displacements gives the real coordinate of the limit:
\[
 X(t)=P(t)\sum_{n\ge0}q^n\frac{D(q^nt)}{P(q^nt)}. \tag{1}
\]
Indeed all angles remain in the specified window, and \(r\le1/2\) there (also directly from \(2\cos u(1-\cos u)\le1/2\)), so the common limit of nested triangles is the limit of their circumcenters.

The zeros of the entire function \(P\) are the real lattice points \(t_m=\pi m/6\) for \(m\equiv1\pmod3\). Their multiplicities are three for even \(m\) and one for odd \(m\). Every pole of the \(n\)-th summand of (1) is removable after multiplication by \(P(t)\): its location is \(q^{-n}t_m=t_{(-2)^nm}\) on the same lattice, of order three in \(P(t)\) when \(n\ge1\). On any compact subset of the complex plane the tail converges normally since \(P(0)\ne0\) and \(q^nt\to0\) uniformly. Thus (1) extends to an entire function of \(t\).

## 2. A dyadic signature at the removable poles

Let \(m\) be even with \(m\equiv1\pmod3\), and \(N=\nu_2(|m|)\ge1\). For \(n<N\), \(q^nt_m+\pi/3=\pi\ell_n\) for \(\ell_n=(q^nm+2)/6\in\mathbb Z\). Put \(\epsilon_n=(-1)^{\ell_n}\). Reduction modulo four gives \(\epsilon_n=-1\) for \(n<N-1\), and \(\epsilon_{N-1}=1\).

Write \(t=t_m+\delta\). At any cubic zero the same local expansion is \(P(t_m+\delta)=2\delta^3(1-\delta^2+O(\delta^4))\). In the \(n\)-th term, \(D(q^nt)=2\epsilon_n-1-\epsilon_n q^{2n}\delta^2+O(\delta^4)\). Division yields for \(n<N\)
\[
 q^nP(t)\frac{D(q^nt)}{P(q^nt)}
 =4^n(2\epsilon_n-1)
   +[-4^n(2\epsilon_n-1)+\epsilon_n-1]\,\delta^2+O(\delta^4).
\]
The constants sum to \(-3(4^{N-1}-1)/3+4^{N-1}=1\). For \(n=N\), the denominator is at a simple zero of \(P\) and equals \(-2q^N\delta+O(\delta^3)\); its \(D\) equals \(-1+O(\delta)\), so this term contributes \(+\delta^2+O(\delta^3)\). All later terms, including their normally convergent tail, vanish to at least third order. Therefore
\[
 X(t_m)=1,\qquad X'(t_m)=0,\qquad X''(t_m)=-4\bigl(\nu_2(|m|)-1\bigr). \tag{2}
\]

The entire functions \(X(t+2\pi k)\), \(k\in\mathbb Z\), are linearly independent over \(\mathbb C\). In any proposed finite relation, pick one index \(k_0\). For arbitrarily large \(N\) choose even \(m\equiv1\pmod3\) with \(m+12k_0\equiv2^N\pmod{2^{N+1}}\), possible by the Chinese remainder theorem. At every other index \(k\), \(\nu_2(|m+12k|)=\nu_2(|12(k-k_0)|)\) once \(N\) exceeds that fixed valuation. Evaluate the twice-differentiated relation at \(t_m\), divide by \(N\), and use (2). The coefficient at \(k_0\) is zero.

## 3. An additive difference equation and differential transcendence

Set \(F(t)=tX(t)/P(t)\) and \(G(t)=F(t)-t/P(t)\). Let \(\mathcal M\) be the field of meromorphic germs at \(t=0\), and let
\[
 K=\mathbb C\bigl(t,e^{it/2^j}:j=0,1,\ldots\bigr)\subset\mathcal M,\qquad
 \sigma f(t)=f(qt),\qquad \delta f(t)=t f'(t).
\]
The two operators commute, both preserve \(K\), and \(\sigma\) is an automorphism of both fields. The \(\sigma\)-fixed field of \(\mathcal M\) is \(\mathbb C\), by examining the Laurent expansion and noting \(q^k\ne1\) for any nonzero integer \(k\). From (1),
\[
 F(t)-F(qt)=tD(t)/P(t),
\]
so \(\sigma G-G\in K\).

**Additive difference observation.** If the elements \(b_j=\delta^jG\) for \(0\le j\le r\) satisfy a polynomial dependence over \(K\), then a nonzero constant linear combination of them belongs to \(K\). To see this, put \(a_j=\sigma b_j-b_j\in K\). Among nonzero polynomial relations choose \(Q(\mathbf T)\) with least leading monomial in graded lexicographic order, scaled to have leading coefficient one. Acting by \(\sigma\) on the coefficients and then substituting \(\mathbf T+\mathbf a\) gives another relation with the same leading monomial and coefficient. Subtracting and using minimality gives
\[
 Q(\mathbf T)=\sigma(Q)(\mathbf T+\mathbf a).
\]
The top homogeneous part \(Q_d\) then has constant coefficients, since translation does not affect that degree. The next degree gives
\[
 Q_{d-1}(\mathbf T)-\sigma(Q_{d-1})(\mathbf T)
       =\sum_{j=0}^r a_j\,\partial_{T_j}Q_d(\mathbf T).
\]
The degree \(d\) is positive, so some monomial on the right has a coefficient \(\sum_j c_j a_j\) with a nonzero constant vector \(\mathbf c\), by characteristic zero. For the corresponding coefficient \(g\in K\) on the left this gives \(g-\sigma g=\sum_j c_j a_j\). Hence \(g+\sum_jc_j b_j\) is fixed by \(\sigma\) and belongs to \(\mathbb C\). This proves the observation.

**The pole obstruction.** At every even lattice point of (2), \(G\) has at most a simple pole. Equations (2) and the cubic leading coefficient \(2\) of \(P\) give its residue
\[
 -t_m\bigl(\nu_2(|m|)-1\bigr).
\]
Thus for \(L=\sum_{j=0}^r c_j\delta^j\) with constant coefficients and \(c_r\ne0\), the coefficient of \((t-t_m)^{-r-1}\) in \(LG\) equals
\[
 -c_r(-1)^r r!\,t_m^{\,r+1}\bigl(\nu_2(|m|)-1\bigr). \tag{3}
\]
Indeed each differentiation gives an extra pole order with the successive factors \(-1,-2,\ldots,-r\) and a leading factor \(t_m\); all lower derivatives have smaller pole order.

If \(LG\) were in \(K\), it would equal \(R(t,e^{it/2^s})\) for some \(s\ge0\) and \(R(T,Z)\in\mathbb C(T,Z)\), first as germs and then as meromorphic functions on \(\mathbb C\). Choose a positive residue class of \(m\) modulo \(12\cdot 2^s\) with \(m\equiv1\pmod3\) and \(m\equiv0\pmod{2^{s+2}}\). Then \(e^{it_m/2^s}\) is one fixed constant \(z_*\) on this progression. Any fixed Laurent coefficient in the variable \(h\) of
\[
 R(T+h,z_*e^{ih/2^s})
\]
is rational in \(T\). In fact expand the polynomial numerator and denominator as power series over \(\mathbb C(T)\), and formally divide by the first nonzero coefficient of the denominator. The denominator series cannot vanish identically: before replacing \(T\) by \(T+h\), its nonzero polynomial coefficients in \(T\) cannot vanish identically at the nonconstant exponential; the shift in \(T\) is then invertible. This Laurent expansion specializes at \(T=t_m\) to the genuine one except at the finitely many roots of the leading denominator coefficient. In particular (3) must be a fixed rational function of \(t_m\) there.

The chosen progression contains infinitely many positive \(m\) with exact valuation \(s+2\), and infinitely many with larger valuation, since its step divided by \(2^{s+2}\) is \(3\). On the first subsequence (3) is a fixed monomial in \(t_m\) and must therefore equal that monomial identically as a rational function. On the second subsequence it differs. This contradiction proves that no such \(LG\) belongs to \(K\).

The additive difference observation shows that all finite tuples of \(\delta\)-derivatives of \(G\) are algebraically independent over \(K\). Since \(X=1+(P/t)G\), the same holds for \(X\) (the two derivative tuples are related by an invertible triangular affine substitution over \(K\)). A polynomial differential relation for the coordinate in \(w=e^{it}\) would pull back to one for \(X(t)\) over \(K\), because \(d/dw\) pulls back to \((it e^{it})^{-1}\delta\). This is again an invertible triangular transformation on derivative variables, so a nonzero relation cannot become the zero polynomial. Any identity on another open subinterval of this family also continues to the same meromorphic identity near \(t=0\). Finally, algebraic functions and elementary functions are differentially algebraic, and finite composition with elementary operations preserves that property. One can see this directly by adjoining the intermediate functions successively: an algebraic extension is stable under derivation in characteristic zero, and adjoining an exponential or a logarithm adds only one field generator whose derivative is already in the resulting field. Trigonometric and inverse trigonometric branches reduce to exponentials, logarithms and algebraic operations. This proves the stated elementary-formula conclusion.

## 4. Distinguishing a different Poncelet limit

A nearby finite Poncelet limit is the X(3513) construction of Halbeisen and Hungerbühler, [“The Exponential Pencil of Conics,” §5, pp. 569–570](https://math.ch/norbert.hungerbuehler/publications/The_exponential_pencil_of_conics.pdf#page=22). Their successive tangency conics are picked from an exponential pencil, not taken as the ordinary incircle of each new triangle. For example, take initial circle matrices \(G_0=\operatorname{diag}(1,1,-1)\) and \(G_1=\left(\begin{smallmatrix}1&0&-d\\0&1&0\\-d&0&d^2-r^2\end{smallmatrix}\right)\), corresponding to the unit circle and the inner circle centered at \((d,0)\) of radius \(r\). The next pencil conic \(G_1G_0^{-1}G_1\) has quadratic coefficients \(1-d^2,1\), so for concentricity defect \(d\ne0\) it cannot be a Euclidean circle. Their positive formula therefore concerns a different iteration.
