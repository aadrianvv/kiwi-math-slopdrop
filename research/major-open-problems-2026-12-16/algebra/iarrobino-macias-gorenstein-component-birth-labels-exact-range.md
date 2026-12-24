# Exact range of component labels for the fixed-Hilbert Gorenstein family

This is a companion to [the unbounded-components theorem](iarrobino-macias-unbounded-gorenstein-components-codimension-three.md), with the same algebraically closed field of arbitrary characteristic and the same fixed Hilbert function and notation:
\[
 e\ge4,\quad r\ge3,\qquad H_0=1,\quad H_1=r,\quad
 H_i=\min\{i+2,e-i+1\}\quad(2\le i\le e).
\]
The possible values of the last new tangent-direction degree
\(D_{\max}(A)=\max\{e-b:b\ge1,\ H_1^{(b)}(A)>0\}\)
are exactly
\[
                        \lceil e/2\rceil,\ldots,e-1.                 \tag{1}
\]
Every value occurs generically on an irreducible component. In particular \(\mathrm{Gor}(H)\) has at least \(\lfloor e/2\rfloor\) components; when \(e\) is even this adds the previously excluded midpoint component. The classification is of the birth labels, not an upper bound on the number of components with a given label.

## 1. No earlier label

Write \(D=D_{\max}(A)\). In the divided-power normal form from the original proof, all terms of degree \(>D\) in the dual generator depend on the two top variables, and \(A\)'s extra coordinate directions annihilate these terms. For every \(D\le i<e\), any order-\(i\) monomial involving an extra coordinate thus differentiates the whole generator to zero or to a constant: it kills all terms of degree \(>D\), and \(i\ge D\). A constant is already in the span of order-\(\ge i+1\) derivatives, since an order-\(e\) derivative is a nonzero constant. The pure binary order-\(i\) monomials therefore span \(\mathfrak m^i/\mathfrak m^{i+1}\). In particular \(H_i\le i+1\) for such \(i\).

For \(e\ge5\), apply this at \(i=\lfloor(e-1)/2\rfloor\ge2\) if \(D\le i\). The prescribed function has \(H_i=i+2\), a contradiction. When \(e=4\), \(D\ge2\) is part of the definition: positive-index symmetric rows have zero in degree zero and hence vanish there and in their symmetric last degree. This gives (1)'s lower bound, and \(D\le e-1\) is immediate. The original component construction supplies every admissible label except the even midpoint.

## 2. A closed rank test at the even midpoint

Let \(e=2d\), \(d\ge2\). Take the divided-power generator
\[
         F=X^{[d]}Y^{[d]}+Z^{[d]}+\sum_{j=1}^{r-3}W_j^{[2]}.
\]
Let \(A_d\) be its algebra, the connected sum of the binary degree-\(2d\) monomial complete intersection with the indicated univariate algebras. The binary Hilbert function is \(\min(i+1,2d-i+1)\), and \(Z^{[d]}\) adds one in degrees \(1,\ldots,d-1\); each other summand adds one only in degree one. Thus \(A_d\) has the prescribed \(H\), its top row uses all of \(H_i\) for \(i\ge d\), and \(D_{\max}(A_d)=d\). In fact each univariate summand of smaller socle degree supplies its symmetric row with value one in degrees one through one before its own socle degree; this follows directly from the connected-sum splitting of nonsocle filtered contributions and pairings.

Use the intrinsic bundle \(\widetilde K\subset\mathfrak m\) from (7) of the original proof, the full preimage of the kernel of the top tangent pairing. At every point of the fixed-\(H\) locus consider the bundle flattening of the \(d\)-fold product:
\[
 \Phi_A:\widetilde K_A\longrightarrow
     \operatorname{Hom}_k(\operatorname{Sym}^{d-1}\widetilde K_A,\mathfrak m^d),
 \qquad
 \Phi_A(a)(a_2\cdots a_d)=a a_2\cdots a_d .
\]
This uses symmetric products, not a polarization of powers, and is valid even in characteristic two. Its rank cannot increase at specialization.

If \(D_{\max}(A)<d\), work in the same normal form. Any term of a \(d\)-fold product involving an extra linear coordinate annihilates the dual generator: its order is at least \(d\), larger than \(D_{\max}\), and the higher terms are binary. Only products of the \(\mathfrak m^2\) parts survive, landing in \(\mathfrak m^{2d}\). In the first slot the resulting map therefore factors through the top binary degree-two pairing, of rank at most three. More explicitly, on \(\mathfrak m^2\) the last \(d-1\) slots give its socle pairing against \(\mathfrak m^{2d-2}\), since products of \(d-1\) elements of \(\mathfrak m^2\) span that power. Higher-degree terms in the first slot cannot contribute, and the rank of the top degree-two pairing is \(H^{(0)}_2\le3\). Thus the rank-\(\le3\) locus contains every point with \(D_{\max}<d\).

At the split witness \(A_d\), restricting the input to \(x^2,xy,y^2\) and testing against products of \(d-1\) binary quadratics gives rank three. Their respective complement monomials \(x^{d-2}y^d,x^{d-1}y^{d-1},x^dy^{d-2}\) have total degree \(2d-2\), hence are such products, and the \(3\times3\) socle pairing in these bases is the identity. But \(\Phi_{A_d}(z)\) vanishes on all those tests (mixed summand products are zero) and is nonzero on \(z^{d-1}\) in the symmetric power, since \(z^d\) is the common socle. The rank is at least four, including \(d=2\) and arbitrary \(r\); other quadratic summands need not vanish from the flattening when \(d=2\).

Now take any component containing \(A_d\). Its generic label cannot be less than \(d\) by this closed rank test. It cannot be \(d'>d\) by the original top-row rank test in degree \(d'-1\): the generic positive-index row born from a tangent direction in degree \(d'\) contributes there, whereas the witness's top row already equals all of \(H_{d'-1}\). Consequently the generic label is exactly \(d\). Together with the original witnesses this realizes all of (1).