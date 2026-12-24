# Propp Problems 26–27: Gram determinants and the fool's-diamond normalization

We compute the Gram determinant in all three families posed by [James Propp, *Enumeration of Matchings: Problems and Progress*, MSRI 38 (1999), Problems 26–27, printed p. 282](https://faculty.uml.edu/jpropp/matchings.pdf#page=28): convex honeycomb hexagons, Aztec rectangles, and fool's diamonds. In the two rectangular-incidence families the determinant is reduced to the color excess; the fool's diamond has a direct trigonometric product for its **whole spectrum**. That product also proves Seiichi Manyama's 2021 formulas for the numbers in Propp's table and [OEIS A071102](https://oeis.org/A071102): those numbers are the positive **square roots** of the Gram determinants, despite the determinant label in the problem's discussion and OEIS entry. For instance at order two the incidence row has four unit entries, so the determinant is \(4\), while the recorded number is \(2\). The [Left to Solve review of A071102](https://lefttosolve.com/p/oeis-a071102) previously flagged the order-two normalization discrepancy and classified the Lean claim as a refutation of a misstated version, not a refutation of Manyama's numerical-sequence conjecture. Here the corrected formulas are proved for every order.

Use the original unweighted Kasteleyn–Percus convention, with the smaller color class indexing the rows of \(K\). Interchanging the factors would give the same nonzero spectrum but a zero determinant when the classes differ. Unit-modulus row/column gauges do not affect the Gram determinant.

**Source scope.** The [author's later update, PDF p. 38](https://faculty.uml.edu/jpropp/eom.pdf#page=38) still lists the original problems and credits Matt Blum for low-width \(1,2,3\) Aztec rectangles; those are prior. The balanced hexagon and balanced Aztec rectangle are also classical. Krattenthaler's [ordinary holey Aztec rectangle enumeration](https://arxiv.org/abs/math/9712204) gives particular matching minors, not this rectangular Gram determinant in general. Focused searches for all three Gram formulas and for a proof of the correctly normalized A071102 formulas located no direct prior beyond those distinctions.

## 1. Rectangular Gram reduction

Let \(K\) have \(m\) rows and \(m+d\) columns, and split the columns into \(J,I\) with \(A=K_J\) invertible. If \(U\) is a kernel basis with \(U_I=\mathrm{Id}_d\), the exact identity is
\[
 \det(KK^*)=|\det A|^2\det(U^*U).                                \tag{1}
\]
Indeed after column reordering \(K=A(I,X)\) and \(U=(-X,I)^\top\), with \(X=A^{-1}K_I\). Apply \(\det(I+XX^*)=\det(I+X^*X)\). A restriction \(U_I\) having determinant of modulus one is equally good.

## 2. All honeycomb hexagons: Problem 26

Use lattice coordinates \(0\le x\le X,\ 0\le y\le Y,\ r\le x+y\le s\), with \(r\le\min(X,Y)\) and \(\max(X,Y)\le s\le X+Y\), as in the [boundary reduction for Problem 28](../../enumerative-combinatorics/s0873-propp-extra-edge-tiling-counts/propp-honeycomb-hexagon-extra-edges-exact.md). Let \(L=X+Y-s\ge r\) after reversing the hexagon if needed, \(b=s-Y\), \(H=s-r\), \(d=L-r\). The ordinary unsigned \(K\) is incidence from down triangles to up triangles. Use
\[
 M_{i,j}=\binom{H}{b+j-i}\quad (0\le i<r,\ 0\le j<L),
 \qquad P_{(i,j),\ell}=(-1)^{s-1-i-j}\binom{s-1-i-j}{b+\ell-i}\quad(0\le\ell<L)
\]
for each up triangle \(v=(i,j)\) in the box with \(r\le i+j\le s-1\). Put \(M_0=M[:,0:r]\), \(Q=(-M_0^{-1}M_{\rm rest},I_d)^\top\) in vertical block notation, and
\[
 D_r=\prod_{i=0}^{r-1}\frac{i!(H+i)!}{(b+i)!(H-b+i)!}.
\]
The answer for **every excess**, odd or even, is
\[
 \boxed{\displaystyle D_r^2\det\left(Q^\top\left(\sum_{v}P_v^\top P_v\right)Q\right).} \tag{2}
\]
Empty determinants and products are one; for \(r=0\) use \(Q=I_L\). The determinant in (2) is \(d\)-by-\(d\); its entries are explicit binomial sums.

To verify (2), the down-triangle equations are \(p(i,j)+p(i+1,j)+p(i,j+1)=0\). Eliminate all up entries below the top layer by substituting these equations in descending layer order: the diagonal incidence pivots are \(1\). A basis of top entries propagates as the rows \(P_v\) by Pascal's rule. The remaining \(r\) equations on the bottom layer are \(Mq=0\) up to row signs. The consecutive binomial determinant \(|\det M_0|=D_r\) is evaluated by falling powers and Vandermonde in the companion; it supplies the complementary minor of \(K\). The full kernel basis \(U_v=P_vQ\) has identity restriction at the last \(d\) top sites. Now apply (1). In particular for the \(3,4,3,4,3,4\) example choose \((X,Y,r,s)=(7,7,3,10)\). The single top cofactor vector, before dividing by \(D_r\), is \(4116(1,-2,2,-1)\) up to sign. Squaring its propagated values and summing gives \(813189888=2^8\,3^3\,7^6\), Propp's example.

## 3. All Aztec rectangles: first clause of Problem 27

Use \(a\le b\) and \(d=b-a\), with no parity restriction. In the coordinates of the [Problem 29 boundary reduction](../../enumerative-combinatorics/s0873-propp-extra-edge-tiling-counts/PROOF.md), the ordinary graph has an \((a+1)\)-by-\(b\) majority grid and \(a\) rows of \(b+1\) minority centers. Use the real bipartite signing with the upper-left corner at each center negative and the other three positive, omitting missing corners on the sides. All complete bounded original square faces have sign product \(-1\): the two adjacent centers on a horizontal or vertical pair of center positions have opposite relative products on their two common majority vertices. This is a Kasteleyn–Percus signing of the original rectangle.

Let \(h_a(x,y)=\sum_{j=0}^a x^j y^{a-j}\). In this case the answer is the explicit excess-size Toeplitz determinant
\[
 \boxed{\displaystyle
 2^{a(a+1)}
 \det_{0\le r,s<d}\bigl([z^{r-s}]h_a(2+z+z^{-1},\,2-z-z^{-1})\bigr).} \tag{3}
\]
Only even coefficients occur, so one can alternatively take the product of the two even/odd coefficient determinants of sizes \(\lceil d/2\rceil,\lfloor d/2\rfloor\).

Indeed the kernel columns are indexed by \(0\le r<d\), with row polynomials \(z^r(-1)^i(1+z)^i(1-z)^{a-i}\), \(0\le i\le a\), from the strip equation \((1+z)P_i+(1-z)P_{i+1}=0\). Their restriction to the first \(d\) positions in the first row is triangular with unit diagonal. The complementary incidence determinant is \(2^{a(a+1)/2}\) by the successive strip polynomial quotients (Problem 29, §2). For columns \(r,s\), the row inner product is the coefficient of \(z^{r-s}\) in \((2+z+z^{-1})^i(2-z-z^{-1})^{a-i}\), since it pairs a polynomial with its \(z\mapsto z^{-1}\) reversal. Sum over \(i\) and apply (1).

## 4. Fool's diamond: spectrum, determinant, and Manyama's formulas

The graph of order \(n\) is the induced square-grid graph \(|x|+|y|\le n-1\), as in the illustration (rows \(1,3,5,3,1\) at \(n=3\)). Under \(u=x+y,\ v=x-y\), this is \(|u|,|v|\le n-1\) with \(u,v\) of the same parity. The color indexed by the parity of \(n-1\) becomes an \(n\)-by-\(n\) grid; the other is an \((n-1)\)-by-\((n-1)\) grid of the centers of its unit squares. Give each minority center the same corner signing as in §3. Each face is an original unit square with sign product \(-1\).

The diagonal of \(KK^*\) is \(4\). Centers adjacent horizontally or vertically have two shared neighbors and their products cancel. Centers diagonally adjacent have exactly one shared neighbor, with product \(+1\) on like-signed coordinate steps and \(-1\) on opposite-signed steps; all other entries vanish. Thus if \(D_\ell\), \(\ell=n-1\), is the skew path matrix with upper diagonal \(+1\) and lower diagonal \(-1\), then
\[
 KK^*=4I+D_\ell\otimes D_\ell .
\]
Conjugating \(D_\ell\) by the diagonal with successive entries \(1,i,i^2,\ldots\) makes it \(i\) times the symmetric path adjacency. After this same gauge in both factors the Gram operator is four times the identity minus the checkerboard adjacency matrix treated by [Knuth, *Aztec diamonds, checkerboard graphs, and spanning trees* (1995 preprint)](https://arxiv.org/abs/math/9501234). Its checkerboard spectrum is classical; the identification with this Kasteleyn Gram matrix and the normalization of the fool’s-diamond sequence are the application here. For completeness, the sine basis gives eigenvalues \(2i\cos(\pi k/n)\), \(1\le k\le n-1\). The eigenvalues of the Gram matrix are therefore \(4(1-\cos(\pi k/n)\cos(\pi l/n))>0\), for \(1\le k,l\le n-1\), and
\[
 \boxed{\displaystyle
 \det(KK^*)=4^{(n-1)^2}\!\prod_{k,l=1}^{n-1}
               \bigl(1-\cos(\pi k/n)\cos(\pi l/n)\bigr).}          \tag{4}
\]
In particular let \(A(n)\) be its positive square root. For \(n=2m+1\), the cosines come in opposite pairs, giving
\[
 A(2m+1)=4^{2m^2}\prod_{k,l=1}^{m}
 \bigl(1-\cos^2(\pi k/(2m+1))\cos^2(\pi l/(2m+1))\bigr).
\]
For \(n=2m\) the nonzero cosines pair in the same way, and the central zero contributes only to the power of \(4\):
\[
 A(2m)=2\,4^{2m(m-1)}\prod_{k,l=1}^{m-1}
 \bigl(1-\cos^2(\pi k/(2m))\cos^2(\pi l/(2m))\bigr).
\]
These are exactly Manyama's expressions for the **recorded sequence**, with data \(1,2,15,384,32625,9085440,8238791743,24233379889152\). Their squares, not those values themselves, equal the determinant in Problem 27. The conclusion does not rely on the disproved unnormalized formalization.