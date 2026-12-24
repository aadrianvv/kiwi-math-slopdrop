# Sparse Boolean moment designs, special directions, and a linear high-cardinality gap for Fuglede in three dimensions

Let \(p=2a+1\) be an odd prime. All polynomial degrees are total degrees. A planar set is a *stripe set* if it is a union of complete parallel affine lines (the empty and full sets are allowed).

**Theorem A (planar moment gap).** Suppose \(0\le d\le p-1\) and \(U\subset\mathbb F_p^2\) satisfies
\[
  \sum_{x\in U}h(x)=0\quad\text{in }\mathbb F_p
       \qquad(\deg h<d).
\]
Then either \(U\) is a stripe set, or
\[
                      |U|\ \ge\ a(d+2-a).                 \tag{1}
\]

**Theorem B (special directions).** Let \(1\le r<a\) and \(|U|=rp\). A direction is special when the counts on the \(p\) lines of that direction are not all \(r\). Unless \(U\) is a stripe set, its number of special directions is at least
\[
                    a+4-2r=\frac{p+7}2-2r.               \tag{2}
\]
One may apply the assertion to the complement. The bound is of interest for \(r<p/4+O(1)\), and is \((1/2-o(1))p\) throughout \(r=o(p)\).

**Theorem C (finite-field Fuglede, high multipliers).** Suppose \(S\subset\mathbb F_p^3\) is spectral and \(p<|S|<p^2\). Then \(|S|=(p-r)p\) and
\[
                 r\ \ge\ \frac{a(a+3)}{3a+1}>\frac p6. \tag{3}
\]
In particular there are no intermediate spectral sets of size at least \(5p^2/6\). This is a linear-fraction exclusion, not the full three-dimensional conjecture.

## 1. Minimal curves and interpolation

Write \(H_U(j)\) for the dimension of degree-at-most-\(j\) evaluations on \(U\) over an algebraic closure, taking zero in negative degrees. The moment condition extends by scalars, and the ordinary nondegenerate pairing on the coordinate space gives
\[
        H_U(i)+H_U(j)\le |U| \qquad (i+j<d).       \tag{4}
\]

Here is the elementary interpolation fact we need. For two coprime plane polynomials of positive degrees \(b,c\), polynomials of degree at most \(b+c-2\) interpolate arbitrary values on any subset of the distinct common affine zeros. Indeed their projective homogenizations are coprime (neither has the homogenizing variable as a factor), with finite common zero set. The degree-\(j\) piece of their quotient ring has dimension
\[
 D(j)-D(j-b)-D(j-c)+D(j-b-c),\quad D(i)=\binom{i+2}2\ (i\ge0),\ D(i)=0\ (i<0),
\]
by coprimality. This is \(bc\) for \(j\ge b+c-2\). Multiplication by a linear form missing the common zeros is injective on the quotient: reducing a relation \(LF=AG+BH\) modulo \(L\) gives a syzygy of the coprime binary restrictions of \(G,H\), hence a multiple of \((H,-G)\). After subtracting this multiple, both coefficients are divisible by \(L\). Thus multiplication by \(L\) is an isomorphism between the consecutive pieces in the constant range. Evaluation at the distinct affine points is onto in sufficiently high degree by elementary interpolation, and descends by those isomorphisms since \(L\) is nonzero at the points.

Suppose now that \(U\) is nonempty and \(|U|<a(d+2-a)\). Necessarily \(d\ge1\) (the only positive right side at \(d=0\) is 1). Let \(C\) be a nonzero polynomial of least degree \(s\) vanishing on \(U\). We have \(s\le\lfloor d/2\rfloor\). Otherwise (4) applied at the two integers \(\lfloor(d-1)/2\rfloor,\lceil(d-1)/2\rceil\) gives
\[
        |U|\ge \lfloor(d+2)^2/4\rfloor\ge a(d+2-a).
\]
In particular \(d\ge2\). Work over the algebraic closure; \(C\) is squarefree, and for each irreducible factor \(C_i\), of degree \(c\), the points of \(U\) on this factor but on no other form a nonempty set \(U_i\), by minimality.

Set \(q=d+1-s\). Every polynomial \(G\) of degree at most \(q\) vanishing on \(U\) is divisible by \(C\). In fact if \(C_i\nmid G\), multiply the moment condition by \(C/C_i\). It gives a weighted relation on \(U_i\), with every weight nonzero, annihilating all polynomials through degree
\[
             d-1-(s-c)=q+c-2.
\]
But \(C_i,G\) are coprime, and the preceding interpolation fact contradicts this (a nonzero constant cannot vanish on \(U_i\)). Therefore
\[
 H_U(q)=D(q)-D(q-s),\qquad H_U(s-2)=D(s-2).
\]
Since \(q+s-2=d-1\), (4) yields
\[
            |U|\ge s(d+2-s).                             \tag{5}
\]
As \(s\le d/2\), comparison with \(a(d+2-a)\) forces \(s<\min(a,d+2-a)\), in particular
\[
                       s\le d+1-a.                        \tag{6}
\]

## 2. A Boolean derivative and Frobenius

Let \(g\) be the reduced interpolating polynomial of \(1_U\) (individual degrees \(<p\)). The moment assumption gives \(\deg g\le 2(p-1)-d\). Indeed, expand
\[
 g(X,Y)=\sum_{(u,v)\in U}(1-(X-u)^{p-1})(1-(Y-v)^{p-1}).
\]
All terms of larger degree involve only moments of order below \(d\), since a single factor alone has degree at most \(p-1\).

As \(gC\) vanishes on the whole grid, monomial reduction modulo \(X^p-X,Y^p-Y\) gives
\[
     gC=(X^p-X)B_1+(Y^p-Y)B_2,\qquad
             \deg B_i\le p-2-d+s .                      \tag{7}
\]
Every reduction uses a quotient monomial of degree at most the initial degree minus \(p\), and the remainder is zero by univariate interpolation twice. Differentiate and evaluate at \(U\). Since \(g=1\) and \(C=0\) there, both \(B_1+C_X\) and \(B_2+C_Y\) vanish on \(U\). Their degrees are at most \(q\): for the \(B_i\) use \(2s\le 2d+3-p\) from (6). Section 1 shows that **both** are multiples of \(C\). Hence for the derivation
\[
 {\cal D}=(X^p-X)\partial_X+(Y^p-Y)\partial_Y
\]
we have \(C\mid {\cal D}C\), and
\[
           g=-\frac{{\cal D}C}{C}
                    \quad\text{as functions on }\mathbb F_p^2.           \tag{8}
\]
Here the quotient is taken as a polynomial before evaluation, by substituting \(B_i=-\partial_i C+C V_i\) in (7) and cancelling \(C\).

Every irreducible factor \(F\) of \(C\) divides \({\cal D}F\) by squarefreeness. Since \(\deg F<p\), such a factor is a line over \(\mathbb F_p\). For completeness, if \(F_Y=0\) then \(F\) is univariate, hence a vertical line and its coordinate satisfies \(X^p=X\). Otherwise choose a point on the irreducible curve over the algebraic closure with \(F_Y\ne0\) and \(X^p-X\ne0\), possible since neither is a multiple of \(F\). Locally write \(Y=\phi(X)\) in formal power series at this point, solving recursively since \(F_Y\ne0\). The identity becomes
\[
             \phi^p-\phi=(X^p-X)\phi'.
\]
Differentiation gives \((X^p-X)\phi''=0\). Thus the Taylor coefficients of orders \(2,\ldots,p-1\) vanish. Substitution of the tangent line into \(F\) now gives a polynomial of degree \(<p\) with a root of order at least \(p\); the whole line lies in \(F=0\). Irreducibility gives the line, and substituting \(Y=mX+b\) in the identity gives \(m^p=m,\ b^p=b\).

For each such linear factor \(\ell\) normalized over \(\mathbb F_p\), \({\cal D}\ell=\ell^p-\ell\). By (8) and the product rule, \(g\) counts the factor lines through the point, modulo \(p\). There are \(s<p\) lines and \(g\) is Boolean, so two lines cannot meet at any rational affine point. They are all parallel, and their union is \(U\). This proves Theorem A.

## 3. Special directions

Write \(t\) for the number of special directions. There is at least one: if every line met \(U\) in \(r\) points, the sum of the counts over all lines through a point \(x\) would give \((p+1)r=|U|+p1_U(x)\), impossible. If \(t=1\), the same identity says that the special line through each \(x\) has count \(p1_U(x)\), so \(U\) is a stripe set.

For \(t\ge2\) put \(d=p+1-t\le p-1\). For \(0\le j<d\), the binary homogeneous form \(\sum_{x\in U}(u\cdot x)^j\) vanishes on all \(d\) nonspecial projective normals by the power sums in \(\mathbb F_p\). It is identically zero, as it has more projective zeros than its degree. Its coefficients give all degree-\(j\) moments, since \(j<p\). For a nonstripe set, (1) gives \(rp\ge a(a+4-t)\), whence \(t\ge a+4-2r-r/a\). With \(r<a\), taking the ceiling gives (2).

## 4. Spectral pairs in three dimensions

The elementary reductions and energy charging below are included for clarity; stronger chord-degree bounds are in [Peng–Wu, Theorem 2 and §§2,4](https://hexagonmath.org/pdf/2612.01266v1). Let \(S,A\subset\mathbb F_p^3\) be a spectral pair, meaning that the square matrix \((e^{2\pi i x\cdot y/p})_{x\in S,y\in A}\) has pairwise orthogonal rows, hence also columns. Assume \(p<N=|S|=|A|<p^2\). For any \(X=S,A\) write \(D_X\) for the projective directions of its nonzero differences. For a projective normal \(u\) choose a representative and write \(n_{X,u}(t)=|\{x\in X:u\cdot x=t\}|\). Since the \(p\)-th cyclotomic polynomial is \(1+\cdots+T^{p-1}\), we have \(N=kp,\ 1<k<p\), and every normal in \(D_S\) is balanced on \(A\) (all counts \(k\)), and vice versa. Put \(r=p-k\); write \(Z_X\) for the balanced normals and \(B_X\) for the others.

Both \(Z_X\) and \(B_X\) meet every projective line. Indeed \(D_{\rm opposite}\subseteq Z_X\) meets every line by pigeonholing the \(N>p\) points among \(p\) translates of the corresponding plane. On a pencil \(v^\perp\) of normals, the sum of the plane counts through \(x\) equals
\[
  \sum_{u\perp v} n_{X,u}(u\cdot x)=N+p|X\cap(x+\langle v\rangle)|,   \tag{9}
\]
since points off the line are counted once. All balanced would give \(k\equiv0\bmod p\). Consequently every affine plane contains at most \(p\) points of \(X\): otherwise its directions are all determined and the partner has a balanced pencil.

Call a normal full if every count belongs to \(\{0,p\}\). Not every member of \(B_X\) is full. Otherwise (9) modulo \(p\) would force exactly \(p\) balanced points on every pencil, since each meets \(Z_X\). Exactly one point of \(B_X\) on each projective line is impossible: two would share a line and a singleton misses a line.

Define \(d\) as the least positive degree \(\le p-2\) for which
\[
       P_{A,d}(u)=\sum_{y\in A}(u\cdot y)^d
\]
is not the zero polynomial over \(\mathbb F_p\). This exists: if the lower powers \(0,\ldots,p-2\) all vanish for a given normal, its plane counts must be constant modulo \(p\), since the common orthogonal complement of those power vectors is the line of constants. By the plane cap such a normal is balanced or full. We have seen other normals exist. All mixed moments of \(A\) below \(d\) vanish by the multinomial coefficients, and \(P_{A,d}\) vanishes on \(D_S\).

Here is a short version of the chord-degree bound \(d\ge k\). For \(S\) write \(C(v)\) for its number of ordered distinct pairs in direction \(v\), and \(e(u)=\sum_t(n_{S,u}(t)-k)^2\) in the integers. Counting in the projective plane gives
\[
 e(u)=N(1-k)+\sum_{v\perp u} C(v),\quad
 \sum_{u\perp v} e(u)=N(p-k)+pC(v),\quad
 \sum_u e(u)=N(p^2-k).
\]
The second equality uses that two distinct directions have a unique common projective normal; the third follows from \(\sum_v C(v)=N(N-1)\). If \(P_{A,d}\) has \(\ell\) distinct rational line factors, the ordered chords on their union total at most \(\ell N(p-1)\), by the plane cap on each parallel class. The remaining chord directions are off these factor lines, and at most \(d-\ell\) lie on any other projective line by polynomial restriction after dividing out the factors. Summing the pencil energy identity over those remaining directions bounds \(p\) times their ordered chord count by \((d-\ell)N(p^2-k)\). Therefore
\[
       N-1\le \ell(p-1)+(d-\ell)(p^2-k)/p<dp,
\]
giving \(d\ge k\).

Now choose a normal \(u\in B_A\) which is not full, and choose \(v\in B_S\) perpendicular to it by blocking. Projection along \(v\) is injective on \(A\) since \(v\notin D_A\). Let \(U\) be the complement of the image in the quotient affine plane; it has \(rp\) points. Its moments below \(d\) vanish because those of \(A\) do, while sums on the whole plane vanish in this degree range. It is not a stripe set: in such a projection all original plane-count profiles for normals in \(v^\perp\) would be balanced or full, contrary to the choice of \(u\). Apply Theorem A:
\[
                rp\ge a(d+2-a)\ge a(a+3-r).
\]
This is (3), with the strict comparison to \(p/6\) following from \(p=2a+1\).

## 5. Scope and comparisons

* At \(r=1\), (2) recovers the classical sharp Rédei–Megyesi bound. Compare [Ghidelli](https://arxiv.org/abs/1903.03881), giving \(\lceil(p+r+2)/(r+1)\rceil\) in this setting, and [Ghidelli–Kiss–Somlai](https://arxiv.org/abs/2609.21779), whose order \(\sqrt p/\log p\) exclusion for at least four special directions applies **without** our restriction to small density. The latter paper's introduction explains the binary-set and Fourier formulations. Our argument assumes a genuine set: the Boolean differentiation in (7) uses the value one at every point of the support.
* Theorem C concerns one direction of Fuglede's conjecture in three dimensions over prime fields. Compare the sublinear defect range \(2r^3\le p^2\) of [Pullagurla](https://doi.org/10.5281/zenodo.24829811), as reported in [Peng–Wu, §1](https://hexagonmath.org/pdf/2612.01266v1). That range and its refinements may be stronger for small primes. Peng–Wu give \(d\ge k+2\), improving the numerator \(a(a+3)\) of the real lower bound in (3) to \(a(a+5)\) if their full result is used. Neither the small-multiplier problem nor the general prime-field conjecture is settled here.
* Priority is provisional. The scope change is the linear gap for sparse Boolean designs and the resulting linear defect bound, not a new verification at an individual small prime.

For a small independent check, exact enumeration of all 53,130 five-point subsets of the plane over F5 gave a minimum of four special directions among nonstripe sets. Deterministic sampling of 100,000 seven-point subsets of the plane over F7 gave a minimum of five. Neither check enters the proof.
