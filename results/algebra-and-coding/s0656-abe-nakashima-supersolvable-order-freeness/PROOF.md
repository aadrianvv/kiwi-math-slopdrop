# Supersolvable arrangements need not be second-order free

Proposed proof, not externally refereed. Here is a negative answer to [Abe–Nakashima, *A characterization of high order freeness for product arrangements and answers to Holm's questions*, Problem 4.2, author PDF p. 20](https://arxiv.org/pdf/1705.07417#page=20) (2017 preprint, published 2021). That problem asks whether all supersolvable arrangements are \(m\)-free for every \(m\ge1\), where \(m\)-freeness means freeness of Holm's module \(D^{(m)}\) of homogeneous differential operators of order \(m\) preserving the ideal of the arrangement. This is the symmetric differential-operator notion, not the exterior-power modules in [Abe, arXiv:2610.38550, Definition 1.1](https://arxiv.org/pdf/2610.38550#page=1).

**Theorem.** Over every characteristic-zero field, the rank-three arrangement
\[
 {\cal A}=B_3\setminus\{z=0\},\qquad
 Q({\cal A})=xy(x^2-y^2)(z^2-x^2)(z^2-y^2)
\]
is supersolvable but not \(2\)-free. If \(S=K[x,y,z]\) with its standard grading, its second-order module has Hilbert series
\[
 \operatorname{Hilb}D^{(2)}({\cal A};t)
   =\frac{t^2+2t^4+4t^5-t^6}{(1-t)^3}.
\]
More generally, \(B_\ell\setminus\{x_\ell=0\}\) is supersolvable and not \(2\)-free for every \(\ell\ge3\); for \(\ell\ge4\) it is not \(m\)-free for any \(m\ge2\).

## 1. Supersolvability and the order-two module

Regard \(B_\ell\setminus\{x_\ell=0\}\) as a base \(B_{\ell-1}\) in variables \(x'\) and the fiber hyperplanes \(x_\ell=u_i(x')\) for \(u_i\in\{\pm x_1,\ldots,\pm x_{\ell-1}\}\). All nonzero differences \(u_i-u_j\) define base hyperplanes. The same property holds for \(B_\ell\) with \(0\) added to the fiber list. The projection of any intersection flat to the base is a base intersection flat: if a fiber equation is present, eliminate \(x_\ell\) against one selected equation, imposing just the appropriate differences in addition to the selected base equations. If no fiber equation is present this is immediate. For any modular flat \(U\) of the base, the sum of \(U\times K\) with a flat \(F\) is \((U+\operatorname{pr}F)\times K\), another intersection flat. Thus every modular flat of the base lifts to a modular flat (a sum with every flat again is a flat, so the lattice rank identity holds by linear dimension). Lift the base modular chain and add the origin. Starting with rank one this proves supersolvability of both arrangements in the asserted ranks.

A symmetric polynomial \(3\times3\) matrix \(M\) represents the order-two operator \(\Theta_M=\sum_{i,j}M_{ij}\partial_i\partial_j\), where the coefficients stand to the left of the derivatives. This is a bijection in characteristic zero. For a squarefree product \(Q\) of linear forms \(\lambda\), its logarithmic operator condition is exactly
\[
 M n_\lambda\in\lambda S^3\quad\text{for all defining forms},\qquad n_\lambda=\nabla\lambda.
\tag{1}
\]
Indeed, if \(\Theta_M\) preserves \((Q)\), use \(\Theta_M(Qx_i)-x_i\Theta_M(Q)=2(M\nabla Q)_i\) and reduce modulo \(\lambda\), where \(\nabla Q\equiv (Q/\lambda)n_\lambda\). Conversely \(\Theta_M(\lambda g)=\lambda\Theta_M(g)+2(Mn_\lambda)\cdot\nabla g\) and \((Q)=\bigcap_\lambda(\lambda)\).

## 2. The exact normal-column quotient

Let \(R=K[x,y]\), \(e_z=(0,0,1)^T\), and \(\pi(M)=(M e_z)|_{z=0}\). By (1) its kernel on \(D^{(2)}({\cal A})\) is \(D^{(2)}(B_3)\). We claim that its image is the following free \(R\)-module:
\[
 \operatorname{im}\pi
 =x^2y^2\bigl(Re_z\oplus R(x,y,0)^T\oplus R(y,x,0)^T\bigr).
\tag{2}
\]
To prove containment, put \(a=M_{xx},d=M_{xy},u=M_{xz},v=M_{yz},w=M_{zz}\), and evaluate only the \(z\)-variable in expressions such as \(u(x)\). The entries \(a,d,u\) are divisible by \(x\). At \(z=x\), (1) gives \(u=a=w,\ v=d\); at \(z=-x\) it gives \(u=-a=-w,\ v=-d\). Modulo \(x^2\), \(2u(0)\), \(2v(0)\), and \(2w(0)\) are therefore respectively \(a(x)-a(-x)\), \(d(x)-d(-x)\), and \(u(x)-u(-x)\), all zero since \(a,d,u\in xS\). Interchanging \(x,y\) gives divisibility by \(y^2\) as well. After removing \(x^2y^2\), the first two components \(U,V\) satisfy \(U-V\in(x-y)\) and \(U+V\in(x+y)\) from the two diagonal base hyperplanes. Both \(xU-yV\) and \(xV-yU\) are consequently divisible by \(x^2-y^2\). Solving for the two coefficients expresses the pair as an \(R\)-linear combination of \((x,y)\) and \((y,x)\); these are independent over \(R\).

For the lifts write \(P=(z^2-x^2)(z^2-y^2)\), \(X=(x,y,z)^T\). The first two generators are lifted by \(P e_z e_z^T\) and \(P(e_zX^T+Xe_z^T)\), respectively. For the base forms the tests (1) use \(n_\lambda\cdot e_z=0\), \(n_\lambda\cdot X=\lambda\); for the fiber forms \(P\) already vanishes. The third generator is lifted by
\[
 \begin{pmatrix}
 zxy(y^2-x^2)&0&x^2y(y^2-z^2)\\
 0&zxy(x^2-y^2)&xy^2(x^2-z^2)\\
 x^2y(y^2-z^2)&xy^2(x^2-z^2)&zxy(x^2+y^2-2z^2)
 \end{pmatrix}.
\]
At \(x=0\) or \(y=0\) all entries vanish. At \(x=\pm y\) the first two diagonal entries vanish and \(M_{xz}=\pm M_{yz}\), as needed. At \(z=\pm x\) one has \(M_{yz}=0\) and \(M_{xx}=M_{zz}=\pm M_{xz}\); at \(z=\pm y\) interchange \(x,y\). These are precisely (1). Specializing its last column to \(z=0\) gives \(x^2y^2(y,x,0)^T\). This proves (2), including all lifting assertions.

## 3. The Hilbert obstruction and higher ranks

The second-order basis and exponents for \(B_\ell\) are known from [Nakashima (2014), Theorem 4.4(2)](https://arxiv.org/pdf/1111.6712#page=10). In rank three they can also be checked directly: let \(U=(x^3,y^3,z^3)^T\). Use \(XX^T,XU^T+UX^T,UU^T\) and the three single-diagonal matrices with respective entries \(x_i\prod_{j\ne i}(x_i^2-x_j^2)\). By (1) all six belong to \(D^{(2)}(B_3)\). The off-diagonal rows of the first three columns have entries \(x_ix_j(1,s_i+s_j,s_is_j)\), \(s_i=x_i^2\), for the three pairs \(i<j\). Their determinant is \(\pm(xyz)^2\prod_{i<j}(s_i-s_j)\) by subtracting the first row from the other two after extracting \(x_ix_j\). Multiplying the three diagonal factors gives full determinant \(\pm Q(B_3)^3\). At any defining prime \((\lambda)\), the allowed symmetric matrices have the three entries of the \(\lambda\)-normal column divisible by \(\lambda\) in a basis with that normal as the first vector; this follows by a constant congruence change of basis, and the local module has determinant a unit times \(\lambda^3\). Thus the displayed columns span this module at every defining prime; away from those primes their determinant is a unit. Cramer's rule and unique factorization then show that no rational coefficient of an allowed matrix in this basis has any denominator prime. The columns form a basis of degrees \(2,4,5,5,5,6\).

The quotient (2) has generator degrees \(4,5,5\); adding its Hilbert series to that of the kernel gives
\[
\frac{t^2+t^4+3t^5+t^6}{(1-t)^3}
 +\frac{t^4+2t^5}{(1-t)^2}
 =\frac{t^2+2t^4+4t^5-t^6}{(1-t)^3}.
\]
A finite graded free module has a nonnegative sum of monomials as numerator; equivalently a free graded module here has a homogeneous basis by choosing and lifting a basis modulo the graded maximal ideal. Hence this arrangement is not \(2\)-free. The ambient \(B_3\) itself and its restriction to \(z=0\), the rank-two \(B_2\), are \(2\)-free, so this also gives a single-hyperplane deletion obstruction even between these supersolvable arrangements.

For \(\ell\ge4\) localize at the flat \(x_1=x_2=x_\ell=0\) (obtained using \(x_1=0,x_2=0,x_\ell-x_1=0\)). Exactly the forms supported in these three coordinates contain the flat, so this localization is \({\cal A}\times\varnothing_{\ell-3}\), where the second factor is empty in the indicated positive dimension. By [Abe–Nakashima, Proposition 1.7 and Theorem 1.2](https://arxiv.org/pdf/1705.07417#page=3), an \(m\)-free arrangement has \(m\)-free localizations, and an \(m\)-free positive-dimensional product has each factor \(j\)-free for \(1\le j\le m\). The localization is therefore not \(m\)-free for any \(m\ge2\). This gives the stated higher-rank conclusion without altering the original order-two counterexample.

Priority screen: the older theorem for full Weyl arrangements is credited above; Shi examples in the problem paper settle a different question about ordinary free arrangements and do not give a supersolvable counterexample. Searches of the named question, the short-root deletion of \(B_3\), and both repositories found no exact matching result. We make no claim about all supersolvable deletions or a characterization of \(m\)-free arrangements.
