# Propp Problem 29: exact counts for both families with diagonal edges

We give an explicit coefficient determinant of size only half the color excess for the first family, and a scalar formula with no determinant for the second family (the central hole). These count precisely the graphs of [James Propp, *Enumeration of Matchings: Problems and Progress*, MSRI 38 (1999), Problem 29, printed p. 284, Figures 12–13](https://faculty.uml.edu/jpropp/matchings.pdf#page=30); the [author's later update, PDF p. 41](https://faculty.uml.edu/jpropp/eom.pdf#page=41) still lists both clauses. The ordinary bipartite holey Aztec rectangles of [Krattenthaler](https://arxiv.org/abs/math/9712204) lack the added edges. The term “augmented Aztec rectangle” in [Lai, EJC 24(4), p. 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i4p19/pdf/#page=2) refers instead to adding a square to each row. The recent [Dunkelberg, arXiv:2609.38493](https://arxiv.org/abs/2609.38493) treats the different Problems 30 and 31. Focused searches found no matching formula for either family here.

For \(a\le b\) and \(b-a=2d\), put
\[
 H_a(\zeta)=\sum_{j=0}^{\lfloor a/2\rfloor}
 2^{a-2j}\left(\binom{a+1}{2j+1}+\binom a{2j+1}\right)
                    (2+\zeta+\zeta^{-1})^j .
\]
The count in **the first clause** is
\[
 \boxed{\displaystyle
 2^{a(a+1)/2}\left|\det_{0\le r,s<d}
                  [\zeta^{r-s}] (1-\zeta)H_a(\zeta)\right| .}       \tag{1}
\]
The notation inside the determinant means its \((r,s)\)-entry and the empty determinant is \(1\). Interchange \(a,b\) when necessary. In particular for \(b=a+2\) this reduces to the explicit Catalan transform
\[
  2^{a(a+1)/2}\sum_{j=0}^{\lfloor a/2\rfloor}
 2^{a-2j}\left(\binom{a+1}{2j+1}+\binom a{2j+1}\right)
                         \frac{1}{j+1}\binom{2j}{j}.              \tag{2}
\]
It gives \(12,168,4224,206848,20316160\) at \(a=1,2,3,4,5\), agreeing with the printed specimens and [OEIS A071103](https://oeis.org/A071103).

For **the central-hole clause** write \(a=2n-1,\ b=2n\). For \(\sigma\in\{+1,-1\}\) define
\[
 K_\sigma=\{k<n:\ 0\le k,\ \sigma(-1)^k=-1\}\cup\{n\}
       \cup\{k>n:\ k\le2n,\ \sigma(-1)^k=1\},\qquad
 V(K)=\prod_{\substack{k,l\in K\\ k<l}}(l-k),
\]
and explicitly put
\[
 A_\sigma(z)=\frac{V(K_\sigma)}{\prod_{q=0}^{n-1}q!}
   \sum_{k\in K_\sigma}
     \frac{(-1)^k z^k}{\prod_{l\in K_\sigma\setminus\{k\}}(k-l)},\quad
 Q_\sigma(z)=\frac{A_\sigma(z)}{(1+z)^n},\quad
 p_{\sigma,j}=[z^j] (1+z)^{n-1}Q_\sigma(z).
\]
Here \(Q_\sigma\) is a polynomial, as proved below. Write \(r_j=1\) for \(j<n\) and \(r_j=-1\) for \(j\ge n\). The answer is
\[
 \boxed{\displaystyle
 2^{n^2}\left|
 [z^0]\bigl(Q_+(z^{-1})Q_-(z)(z^{-1}-z)H_{n-1}(z^2)\bigr)
           -\sum_{j=0}^{2n-1}r_j(-1)^j p_{+,j}p_{-,j}\right| .}   \tag{3}
\]
This is finite arithmetic in binomial products and coefficients of polynomials of degree \(O(n)\), without a matching or Pfaffian oracle. From \(n=1\) the first values are \(2,448,1018368,32505856000,21457409146880000\). Propp's Figure 13 is \(n=2\), and [OEIS A071104](https://oeis.org/A071104) starts at that parameter, with its parameter shifted by one. The original examples \(2^6\cdot7,\ 2^9\cdot3^2\cdot13\cdot17,\ 2^{23}\cdot5^3\cdot31\) are recovered. As checks, (3) was also compared to the squared count from the full integer skew determinant for \(1\le n\le5\).

## 1. Graph and orientation

In the tilted chessboard description of the Aztec rectangle, take one part at sites \((2i,2j+1)\) of the \((2a+1)\)-by-\((2b+1)\) board, and the other at sites \((2i+1,2j)\), connecting opposite parts along diagonally adjacent sites. Thus after changing lattice units, for \(a<b\) the majority vertices are the rectangular grid \((i,j)\), \(0\le i\le a,\ 0\le j<b\). In the strip between rows \(i,i+1\), the minority sites \(w_{i,k}\), \(0\le k\le b\), have the neighboring black columns \(k-1,k\) in each row whenever present. Adding the four nearest same-color edges draws precisely the ordinary grid edges on the majority rectangle. This is the graph of Figure 12. For the second clause the absent central minority vertex is \(w_{n-1,n}\), where the majority rectangle is \(2n\)-by-\(2n\). For \(a=b\) there is no majority, and adding edges to just one part would not affect any perfect matching.

Order the majority rows in increasing \(i\), and think of increasing \(i\) as upwards and increasing \(j\) as eastwards. Orient every majority grid edge to the east or upwards, with skew entry \(+1\) in that direction. Set the skew entries from a majority vertex to a minority center to \(+1\), except that its upper-left vertex has entry \(-1\). This includes the two half-squares at a strip's ends by omitting the nonpresent vertices. All bounded triangles have odd clockwise orientation; equivalently the product of their clockwise skew signs is \(+1\). For example at the bottom and right sides the clockwise signs multiply to \(+1\) because the black edge is traversed opposite to its orientation and the two spokes have equal majority-to-minority signs; at the top and left the spokes are opposite. Thus absolute Pfaffian gives the matching count. The same criterion below also applies to the one hole face. To recall why clockwise odd bounded faces suffice: summing clockwise parities over faces inside an even alternating cycle gives that this cycle's clockwise parity is \(1\) minus its interior vertex count modulo two, by Euler's formula. The interior vertex count is even for a superposition of two perfect matchings, since the cycle vertices themselves are matched on the cycle and edges cannot cross it. Thus all matching terms have the same Pfaffian sign.

We use the following elementary elimination. For a skew matrix on majority then minority, with blocks \(A,B;-B^\top,0\), let the columns of \(K\) be a basis of \(\ker B^\top\) whose restriction to some \(d_0\) majority coordinates \(I\) has determinant \(\pm1\). Set \(J=I^c\). In the majority basis given by \(K\) and the standard columns at \(J\) the change of coordinates has determinant \(\pm1\). The minority block can pair only with the standard \(J\) columns; its size is \(|J|\), so all those columns are consumed, leaving the skew block \(K^\top A K\). Consequently the absolute Pfaffian is \(|\det B_J|\,|\operatorname{Pf}(K^\top A K)|\). We can also eliminate just a specified subset of minority vertices: those vertices still consume all the corresponding \(J\) columns; the other minority vertices and their incidences on the retained \(K\) columns remain. This follows directly by expanding the Pfaffian, and does not need an inverse over the integers.

## 2. Full rectangle reduction

Write a majority test vector as row polynomials \(P_i(z)=\sum_{j=0}^{b-1}p_{i,j}z^j\). The minority equations \(B^\top p=0\) are exactly all coefficients of
\[
 (1+z)P_i(z)+(1-z)P_{i+1}(z)=0,\qquad 0\le i<a .                 \tag{4}
\]
This also accounts for the first and last minority sites in each strip, because of the constant and highest coefficient of (4). Since \(1-z\) is coprime to \(1+z\), the kernel is
\[
 P_i(z)=P_i^0(z)Q(z),\quad
 P_i^0(z)=(-1)^i(1+z)^i(1-z)^{a-i},\quad \deg Q<b-a.
\]
Choose \(Q=1,z,\dots,z^{b-a-1}\). On the first \(b-a\) coordinates of the bottom row the restriction is triangular with unit diagonal. The complementary incidence determinant is \(2^{a(a+1)/2}\), as follows. Put \(w=1-z\) and in each output polynomial \(F_i=(2-w)P_i+wP_{i+1}\) take its constant term \(f_i\) and \((F_i-f_i)/w\). These changes and the \(z\)-to-\(w\) coefficient changes on full polynomial spaces are unimodular. The quotient outputs successively eliminate \(P_1,\ldots,P_a\) with coefficient identity. With those outputs set to zero, the recurrence on the coefficient vector \(c\) of \(P_i\) in \(w\) is \(c'_k=c_k-2c_{k+1}\), and \(f_i=2c_0\) at each step. Therefore \(f_0,\ldots,f_{a-1}\) are triangular functions of the first \(a\) coefficients of \(P_0\) in \(w\), with diagonal entries \(2(-2)^i\). The permitted bottom row monomials are \(z^{b-a},\ldots,z^{b-1}\), and their first \(a\) coefficients in \(w\) have determinant of absolute value \(1\): the matrix is the evaluation of \((-1)^k\binom{x}{k}\) on \(a\) consecutive integers, so its Vandermonde factor cancels \(\prod_{k=0}^{a-1}k!\). This proves the complementary determinant, including the empty case \(a=0\).

The horizontal edge contribution to the compressed skew entry for \(Q=z^r,z^s\) is the coefficient \([z^{r-s}]\) of \((z^{-1}-z)\sum_i P_i^0(z^{-1})P_i^0(z)\). The vertical contribution is the same coefficient of
\(\sum_i(P_i^0(z^{-1})P_{i+1}^0(z)-P_{i+1}^0(z^{-1})P_i^0(z))\). These follow by summing with zero coefficients beyond the rows; there is no cyclic wrap. Put \(x=2+z+z^{-1}\), \(y=2-z-z^{-1}\) and \(h_\ell(x,y)=\sum_{i=0}^\ell x^i y^{\ell-i}\), with \(h_{-1}=0\). Then \(P_i^0(z^{-1})P_i^0(z)=x^i y^{a-i}\), and \(P_{i+1}^0/P_i^0=-(1+z)/(1-z)\). Its conjugate under \(z\mapsto z^{-1}\) has opposite sign, and \((1+z)y/(1-z)=z-z^{-1}\). Hence the symbol of the skew block is
\[
 F_a(z)=(z^{-1}-z)\bigl(h_a(x,y)+2h_{a-1}(x,y)\bigr)
                 =(z^{-1}-z)H_a(z^2).                           \tag{5}
\]
The last equality follows by expanding \(\big((2+w)^{a+1}-(2-w)^{a+1}\big)/(2w)\), \(w=z+z^{-1}\), and the corresponding expression for \(h_{a-1}\). Only odd powers of \(z\) occur, so only even-to-odd index entries remain. Reordering gives a Pfaffian equal in absolute value to the determinant of this cross block, which is the coefficient matrix in (1). For \(d=1\), taking the difference of the two adjacent coefficients of each \((2+\zeta+\zeta^{-1})^j\) gives \(\binom{2j}{j}-\binom{2j}{j-1}\), proving (2).

## 3. Hole orientation and the two null polynomials

In the hole graph reverse the upward majority edge of the central strip precisely in columns \(j\ge n\), so its entry is \(r_j\). For minority sites on that strip except the removed center, set a bottom spoke's majority-to-minority entry \(+1\), a top-right entry \(r_k\) and a top-left entry \(-r_{k-1}\) at the site \(w_{n-1,k}\). As before ignore absent outer corners. At each present site the column signs agree when both exist, so the same triangle check holds. On the square face left by the missing site there is precisely one reversed majority edge; the square therefore also has odd clockwise parity. All other orientations are unchanged.

Eliminate the \(n-1\) ordinary minority strips on each side using §2, leaving \(n+1\) majority coordinates per half, and a total factor \(2^{n(n-1)}\). Parameterize the lower half rows \(i=0,\ldots,n-1\) and upper half rows \(i=n+j,\ j=0,\ldots,n-1\) respectively by
\[
 (-1)^{i+n-1}(1+z)^i(1-z)^{n-1-i}Q(z),
 \qquad (-1)^j(1+z)^j(1-z)^{n-1-j}R(z).
\]
The harmless overall lower sign makes its central-adjacent row exactly \((1+z)^{n-1}Q\). The remaining minority equations, for \(A=(1+z)^n Q\) and \(B=(1-z)^n R\), are
\[
 A_k+B_k=0\quad(k<n),\qquad A_k-B_k=0\quad(k>n),                  \tag{6}
\]
where all \(k\) are in \(0,\ldots,2n\). Put \(Q=Q_++Q_-\), \(R=Q_+(-z)-Q_-(-z)\). This change of variables has absolute determinant \(2^{n+1}\). Each of the \(2n\) equations in (6) is twice the corresponding coefficient of \((1+z)^nQ_\sigma\) in the unique sector \(\sigma\) for which that coefficient must vanish. In sector \(\sigma\) the forbidden set \(J_\sigma\) is the complement of \(K_\sigma\), and multiplication by \((1+z)^n\) defines the \(n\)-by-\((n+1)\) forbidden coefficient matrix \(M_\sigma\) with entries \(\binom n{k-j}\), \(k\in J_\sigma,\ 0\le j\le n\), in increasing orders. The two sector sizes are exactly \(n\) equations apiece. Thus up to this point the factors are \(2^{n(n-1)} 2^{2n}/2^{n+1}=2^{n^2-1}\). The remaining Pfaffian, expanded in the two minority sets, must leave one majority coordinate in each sector and pair just those two. In absolute value this expansion is the skew pairing of the signed maximal-cofactor vectors of \(M_+\) and \(M_-\): deleting coordinate \(j\) has the sign factor \((-1)^j\) up to a common sign on its sector.

Here is the exact normalization of those vectors, so that no unspecified basis-volume factor enters (3). In either sector the polynomial \(A\) is supported on the \(n+1\) exponents \(K_\sigma\) and has a zero of order at least \(n\) at \(-1\). The \(n\) Taylor-jet rows with indices \(0,\ldots,n-1\) at \(-1\), restricted to \(K_\sigma\), have full rank by the Vandermonde formula for \((-1)^{k-q}\binom{k}{q}\). Their signed cofactor vector is, up to an overall sign, exactly the polynomial \(A_\sigma\) displayed above: the minor deleting exponent \(k\) is the Vandermonde of the other exponents divided by \(\prod_{q=0}^{n-1}q!\), up to the signs from the rows and columns. Receiving the cofactor sign gives the stated \((-1)^k\) divided-difference formula. In particular the zero jets imply divisibility by \((1+z)^n\).

To transfer precisely the scale to \(Q_\sigma\), use the integer change of basis
\[
 (c,Q)\longmapsto \sum_{q=0}^{n-1}c_q(1+z)^q+(1+z)^nQ(z)
\]
on polynomials of degree at most \(2n\). Its determinant is \(1\), since the basis polynomials are monic in distinct degrees. The first \(n\) rows of its inverse are the Taylor jets at \(-1\). Restrict those rows and the additional inverse row for the coefficient \(Q_j\) to the allowed columns \(K_\sigma\). Expanding the resulting square determinant on the last row evaluates \(Q_j\) on the jet cofactor vector, up to one overall sign. The complementary-minor identity in this unimodular change of basis identifies it with \((-1)^j\det M_\sigma(\widehat j)\), up to a sign independent of \(j\) (the chosen inverse rows are the first \(n\) and row \(n+j\)). Therefore the displayed \(Q_\sigma=A_\sigma/(1+z)^n\) is exactly the sector cofactor vector, up to an overall sign.

Finally the skew pairing of the two sectors within each half is given by (5) with \(a=n-1\), using arbitrary polynomials \(Q,R\) in place of monomials. In the upper half \(R_\sigma(z)=\sigma Q_\sigma(-z)\), so its cross-sector pairing equals that in the lower half: the opposite sign from the minus sector cancels the change of sign of the odd symbol \(F_{n-1}\) under \(z\mapsto-z\). At the central strip the adjacent lower coefficients are \(p_{\sigma,j}\) and the upper coefficients \(\sigma(-1)^j p_{\sigma,j}\); the skew vertical edge of sign \(r_j\) contributes \(-2r_j(-1)^j p_{+,j}p_{-,j}\) to the cross pairing. Adding both half contributions supplies twice the bracket in (3). Combined with \(2^{n^2-1}\) above this proves the central-hole formula from \(n=1\) onward.