# Arbitrarily many local Gorenstein components in fixed embedding dimension three

Let \(k\) be algebraically closed, in arbitrary characteristic. For every socle degree \(e\ge4\) and embedding dimension \(r\ge3\), consider the local Gorenstein Hilbert function
\[
             H_0=1,\qquad H_1=r,\qquad
             H_i=\min\{i+2,e-i+1\}\quad(2\le i\le e).
\tag{1}
\]
The reduced fixed-support variety \(\mathrm{Gor}(H)\) of embedded local Artinian Gorenstein quotients with this one fixed function has at least
\[
                              \lceil e/2\rceil-1
\tag{2}
\]
irreducible components. In particular the maximum number \(b(e,3)\) of components at socle degree \(e\) and embedding dimension three goes to infinity, at least linearly. This answers the unboundedness question in [Iarrobino–Macias Marques, 2021, Question 3.8](https://arxiv.org/pdf/2112.14664#page=35), including its explicit fixed-embedding-three part. It does not determine the exact maximum \(b(e,r)\), dimensions of these components, or whether the closed components meet.

The same article constructs infinite families with at least two components (Theorems 3.3 and 3.6), and asks for an unbounded count. [Boij–Iarrobino (2007)](https://arxiv.org/abs/0707.2148) prove unbounded counts for **graded type-three level** algebras, not for local type-one Gorenstein quotients. [Abdallah–Emsalem–Iarrobino–Yaméogo (2023)](https://arxiv.org/abs/2302.00287) distinguish components of a larger **graded** parameter space, not the fixed-support local Gorenstein locus here. We use the [Iarrobino normal form, as restated by Iarrobino–Macias Marques, Theorem 2.7](https://arxiv.org/pdf/1812.03586#page=42), and a binary two-monomial realization of the familiar first relatively compressed modification ([their Proposition 1.18(b), going back to Emsalem–Iarrobino 1994](https://arxiv.org/pdf/1812.03586#page=15)). The component obstruction below uses two opposing rank/vanishing restrictions, not a generic Jordan-type estimate.

## 1. The witnesses have a common Hilbert function

Use
\[
          \lfloor e/2\rfloor+1\ \le d\le e-1,\qquad a=e-d+1.
\]
Let \(B_d\) be the binary apolar algebra with dual generator
\[
 f=X^{[d]}Y^{[a-1]}+
          X^{[u]}Y^{[2a+v]},\qquad
 u=\lfloor n/2\rfloor,\quad v=\lceil n/2\rceil,\quad n=d-a-2.
\tag{3}
\]
If \(n<0\), omit the second term. The first term has degree \(e\) and the second, when present, has degree \(e-1\). Its top symmetric row is the graded monomial complete-intersection Hilbert function
\[
                       H^{(0)}_i=\min(i+1,a,e-i+1).
\tag{4}
\]
The binary Hilbert function itself satisfies
\[
 H_i(B_d)=
 \begin{cases}
     \min(i+1,e-i),&0\le i<d,\\
     e-i+1,&d\le i\le e.
 \end{cases}
\tag{5}
\]

Here is a direct divided-power check of (5). The derivatives of the first monomial have distinct leading monomials in the exponent rectangle \([0,d]\times[0,a-1]\), and a leading monomial of degree \(j\) is obtained at differential order \(e-j\). Derivatives killing that first monomial have order at least \(d+1\) in \(x\) or at least \(a\) in \(y\). The former also kill the second monomial. The latter span second-monomial outputs in the rectangle \([0,u]\times[0,a+v]\), with a monomial of degree \(j\) obtained at order \(e-1-j\). If a monomial belongs to both rectangles, its first-term derivative has \(x\)-order at least \(d-u>u\), so has no second-term contribution. Moreover that derivative has order one higher than the overlapping second-term derivative. Consequently, in the order-\(\ge i\) derivative span the overlaps can simply be removed: the first-term leading vectors and the extra monomials outside the first rectangle are independent, by distinct leading monomials. The extra rectangle is \([0,u]\times[a,a+v]\). It gives, in the Hilbert function, the box count of \([0,u]\times[0,v]\) shifted to degrees \(a,\ldots,d-2\) (reverse the total degrees in the rectangle to convert them to differential orders). Its contribution is therefore \(\bigl(\min(i+1,e-i)-a\bigr)_+\). Adding (4) gives (5), also when \(n<0\), for which the displayed contribution is zero identically.

Make \(A_d\) the connected sum of \(B_d\), a univariate algebra of socle degree \(d\) in a new variable \(z\), and \(r-3\) univariate quadratic algebras in further disjoint variables. In inverse systems this adds \(Z^{[d]}\) and the independent quadratic divided powers. For a connected sum the nonsocle filtered contributions add in positive degrees and all top socles are identified in the largest degree. The \(z\)-summand therefore adds one to each degree \(1,\ldots,d-1\), and each quadratic summand adds one only in degree one. Formula (5) now gives exactly (1). The degree-\(e\) top inverse form of \(A_d\) is still the first monomial in (3), so by (4)
\[
                     H^{(0)}_i(A_d)=H_i\qquad(d\le i\le e).
\tag{6}
\]
Also \(z^d\ne0\) in \(A_d\): it is the common socle.

## 2. A closed vanishing test for new tangent directions

For any point \(A\) of this fixed \(\mathrm{Gor}(H)\), we have \(H_{e-1}=2\). Its top symmetric row has \(H^{(0)}_1=H_{e-1}=2\): positive-index rows have degree-zero value zero and, by symmetry, no contribution in degree \(e-1\). Thus every top form is essential in exactly two variables, both on and off the proposed components. Equivalently, the bilinear multiplication map
\[
 (\mathfrak m/\mathfrak m^2)\times
 (\mathfrak m^{e-1}/\mathfrak m^e)\longrightarrow \mathfrak m^e
\tag{7}
\]
has rank two. Its right radical is zero, because annihilation by \(\mathfrak m\) means membership in the one-dimensional socle \(\mathfrak m^e\). Denote its left kernel by \(K_A\) (of dimension \(r-2\)), and its full preimage in \(\mathfrak m\) by \(\widetilde K_A\). These are vector bundles throughout the fixed-Hilbert-function locus: the universal maximal-ideal powers are the images of constant-rank maps from the fixed ambient polynomial powers, and (7) has constant rank. In inverse coordinates \(K_A\) consists exactly of the linear directions annihilating the top inverse form, by the perfect top apolar pairing.

For an integer \(j\), the condition that all \(j\)-fold products of elements of \(\widetilde K_A\) vanish is closed in \(\mathrm{Gor}(H)\), as the zero locus of the bundle multiplication map \(\operatorname{Sym}^j(\widetilde K_A)\to \mathfrak m^j\). Using all products rather than just diagonal powers also avoids any characteristic qualification.

Define \(D_{\max}(A)\) to be the greatest \(e-b\) such that \(b\ge1\) and \(H^{(b)}_1(A)>0\), where \(H^{(b)}\) denotes the \(b\)-th symmetric row. This is the highest degree at which a direction beyond the two top ones first occurs in the divided-power normal form. It exists since \(r>2\), and lies between 2 and \(e-1\). The cited normal-form theorem, in divided powers, makes all homogeneous terms of degree greater than \(D_{\max}(A)\) depend only on the two top variables. The isomorphism used for this normal form preserves the intrinsic bundle definition (7). In these coordinates every element of \(\widetilde K_A\) is a linear combination of the extra coordinate generators plus an element of \(\mathfrak m^2\).

If \(j>D_{\max}(A)\) and \(2j>e\), any \(j\)-fold product of elements of \(\widetilde K_A\) consequently vanishes. Indeed a term using at least one extra linear coordinate has differential order at least \(j\). It kills all terms of degree at most \(D_{\max}(A)\) by its order, and all higher terms by that extra coordinate. A term using only the \(\mathfrak m^2\) parts has order at least \(2j>e\). This proves the claimed vanishing in all characteristics. In contrast the product test at \(j=d\) fails at \(A_d\), since \(z\in\widetilde K_{A_d}\) and \(z^d\ne0\).

## 3. Why the witnesses lie on different irreducible components

Take any irreducible component \(\mathcal X\) containing \(A_d\). Its generic symmetric decomposition is constant on a dense open subset: the finitely many decompositions at this fixed \(H\) are the simultaneous rank strata of the restricted socle pairings. Let \(d'\) be the generic value of \(D_{\max}\) on this component.

If \(d'<d\), the closed \(j=d\) product test holds on the dense open, as \(2d>e\). It then holds at \(A_d\), a contradiction. If \(d'>d\), take \(i=d'-1\ge d\). The row \(b=e-d'\) generically contributes at least one in degree \(i\), by symmetry with degree one. Hence the generic top-row value is at most \(H_i-1\). That value is the rank of the top catalecticant, or equivalently the product pairing
\[
      (\mathfrak m^i/\mathfrak m^{i+1})\times
      (\mathfrak m^{e-i}/\mathfrak m^{e-i+1})\longrightarrow\mathfrak m^e,
\]
again a map of bundles on the fixed-\(H\) locus. Its rank cannot increase at specialization, whereas (6) makes it \(H_i\) at \(A_d\). This is another contradiction. We conclude that every component containing \(A_d\) has generic \(D_{\max}=d\). Distinct \(d\)'s therefore require distinct irreducible components, giving (2).
