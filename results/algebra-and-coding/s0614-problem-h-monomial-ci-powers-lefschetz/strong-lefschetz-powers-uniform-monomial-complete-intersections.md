# Strong Lefschetz classification for powers of equigenerated monomial complete intersections

Research proof, 19 December 2026.

Let \(S=K[x_1,\ldots,x_n]\), \(n,d,k\ge1\), and \(T=T_{n,d,k}=S/(x_1^d,\ldots,x_n^d)^k\). The strong Lefschetz property (SLP) means there is an \(L\in T_1\) for which \(L^{j-i}:T_i\to T_j\) has rank \(\min(\dim T_i,\dim T_j)\) for every \(0\le i<j\). The weak Lefschetz property (WLP) requires this only for \(j=i+1\).

**Theorem.** In characteristic zero, \(T_{n,d,k}\) has the SLP if and only if at least one of the following holds:
\[
 n\le2,\qquad d=1,\qquad k=1,\qquad (d,k)=(2,2),\qquad
 (n,d,k)\in\{(3,2,3),(3,3,2)\}.
\]
In each positive case one can take \(L=x_1+\cdots+x_n\). Every case outside the list in fact fails the SLP in all characteristics.

This answers the characteristic-zero SLP half of [Fröberg, Lundqvist, Oneto and Shapiro, Problem H, §2.3, printed p.148 (2018)](https://amj.math.stonybrook.edu/pdf-Springer-final/018-0088.pdf#page=12), which asks when both properties hold for this same family. It does not answer the remaining WLP cases. In [Boij–Fröberg–Lundqvist, §§3.1–3.2 (2018)](https://arxiv.org/pdf/1612.00411#page=8), Theorem 16 already implies some of the negative SLP cases via WLP failure for \(k\ge d^{\,n-2}\), \(n\ge3\), \((n,d)\ne(3,2)\); Theorem 22 proves WLP for \((d,k)=(2,2)\) in odd dimension, and Conjecture 3 concerns WLP, not SLP. The same paper's positive WLP cases do not imply the three nontrivial SLP cases in the theorem. [Gasanova–Lundqvist–Nicklasson, end of §2 (2022)](https://arxiv.org/pdf/2006.14453#page=4) explicitly leave SLP for the square of a quadratic monomial complete intersection open. Searches on Problem H, powers of monomial complete intersections, this quadratic-square family, and the two small ternary ideals did not find a later classification or the two sporadic strong-property computations.

## 1. A top-degree interpolation test

Write \(D=n(d-1)\) and \(N=D+d(k-1)\). A monomial with exponent vector \(b\in\mathbb Z_{\ge0}^n\) survives exactly when \(\sum_i\lfloor b_i/d\rfloor\le k-1\); \(N\) is the highest surviving degree. By diagonal rescaling all linear forms with nonzero coefficients have the same ranks as \(L=\sum_i x_i\). Over the infinite characteristic-zero field, any nonempty maximal-rank locus for a fixed degree pair intersects this open torus: the minor which is nonzero at some form stays nonzero as a polynomial, and can be evaluated off all coordinate hyperplanes. It therefore suffices to find one failed degree pair for \(L\).

For \(0\le r<d\), put \(J=N-r\) and take a source degree \(0\le s<\min(dk,J)\), so \(T_s=S_s\). In degree \(J\), the floor sum is necessarily \(k-1\), since the top degree of the earlier layers is at most \(N-d\). The exponent vectors in this degree are precisely the distinct vectors
\[
 b=(d-1){\bf1}+dq-\beta,\qquad
 q,\beta\in\mathbb Z_{\ge0}^n,\quad |q|=k-1,\quad |\beta|=r.
 \tag{1}
\]
Indeed \(d-1-\beta_i\in[0,d-1]\) are the residues. The row \(b\), column \(\alpha\), \(|\alpha|=s\), of the matrix of \(L^{J-s}\) is \((J-s)!/\prod_i(b_i-\alpha_i)!\), interpreted as zero if a difference is negative. Scaling row \(b\) by \(\prod_i b_i!/(J-s)!\) turns the column into evaluation of \(\prod_i(b_i)_{\underline{\alpha_i}}\), the product of falling factorials.

On the affine hyperplane \(\sum_i b_i=J\), those columns with total index \(s\) span all polynomial functions of degree at most \(s\). In fact if \(F_\gamma(b)=\prod_i (b_i)_{\underline{\gamma_i}}\), then
\[
   (J-|\gamma|)F_\gamma=\sum_\ell F_{\gamma+e_\ell};
\]
since \(J>s\), all lower products belong to the span by descending induction, and the unrestricted lower products span the polynomials of degree at most \(s\). There are \(\binom{n+s-1}{n-1}\) columns, the dimension of this polynomial space on the hyperplane, so there is no kernel in the change of column basis. Translating by \((d-1){\bf1}\), we have the exact rank identification
\[
 \operatorname{rank}(L^{J-s}:T_s\to T_J)=
 \operatorname{rank}\bigl(\operatorname{ev}_{P}:
 K[\textstyle\sum_i y_i=d(k-1)-r]_{\le s}\to K^P\bigr),
 \qquad P=\{dq-\beta:\ |q|=k-1,\ |\beta|=r\}.
 \tag{2}
\]
Here the notation on the left of the evaluation arrow denotes polynomial functions on the displayed hyperplane, with degree filtration.

On the line in that hyperplane supported on any fixed pair of coordinates, there are exactly \(k(r+1)\) points of \(P\). Outside the chosen pair the equation \(dq_i=\beta_i\) forces both to be zero since \(r<d\). Within the pair the first coordinate takes the distinct values \(da-b\) for \(0\le a\le k-1,\ 0\le b\le r\). Thus if \(s+1<k(r+1)\), evaluation is not surjective. A nonzero polynomial of degree at most \(s\) vanishing on all of \(P\) proves noninjectivity independently.

For \(n=3\) we also use the following strengthened row obstruction. When \(k(r+1)=s+2>2\), each of the three coordinate-pair lines supplies a row relation with every coefficient nonzero on that line: univariate polynomial evaluation in any \(s+1\) of its points is invertible. Every line has a point outside the two other lines, since every meeting of distinct lines consists of at most one point. The three relations, extended by zero to the other rows, are therefore independent.

## 2. All the exclusions

Suppose \(n\ge4,\ k=2,\ d\ge3\). Take \(r=2,\ s=4\). Every point of \(P\) has at most three nonzero coordinates by \(|q|=1,\ |\beta|=2\); \(y_1y_2y_3y_4\) vanishes there but not identically on the hyperplane. Each pair line has six points. Thus both injectivity and surjectivity fail.

Suppose \(n\ge4,\ k\ge3,\ d\ge2\). Take \(r=1,\ s=2k-2\). Each pair line has \(2k>s+1\) points. For noninjectivity choose four positive integers \(t_1,\ldots,t_4\) of sum \(k+1\), such as \(k-2,1,1,1\), and use
\[
  \prod_{i=1}^{4}\left(
   \prod_{a=0}^{t_i-1}(y_i-da)\ \prod_{a=0}^{t_i-2}(y_i-da+1)\right).
 \tag{3}
\]
Its degree is \(2k-2\); it is not the zero polynomial on the hyperplane because no individual variable is constant there. If (3) were nonzero at \(dq-\beta\), then \(q_i\ge t_i\) in each of these coordinates with \(\beta_i=0\), and \(q_i\ge t_i-1\) in the at most one with \(\beta_i=1\). This forces \(|q|\ge k\), impossible. In both of these \(n\ge4\) cases, \(r<d\) and \(s<dk,J\), already at the minimal allowed \(n,d\) for each \(k\).

For \(n=3\), the source dimension is \(u=\binom{s+2}{2}\), and the number of target points is \(v=\binom{k+1}{2}\binom{r+2}{2}\). The following choices exhaust the remaining negative cases. All rows have \(r<d,\ s<dk,\ s<J=3(d-1)+d(k-1)-r\), as seen by substituting the smallest \(d\) in that row.
 
| \(d,k\) | \(r,s\) | Rank obstruction |
|---|---:|---|
| \(d\ge4,\ k=2\) | \(3,6\) | \(u=28,v=30\); three independent line relations give rank at most \(27\) |
| \(d\ge3,\ k=3\) | \(2,7\) | \(u=v=36\); nine collinear points give a relation |
| \(d\ge2,\ k=4\) | \(1,6\) | \(u=28,v=30\); three independent line relations give rank at most \(27\) |
| \(d\ge2,\ k\ge5\) | \(1,2k-2\) | \(u=\binom{2k}{2}\ge3\binom{k+1}{2}=v\); the line of \(2k\) points prevents surjectivity |

Finally the matrices for \(L=\sum_i x_i\) in the actual monomial bases have integral entries, and any deficient-rank characteristic-zero matrix remains deficient after reduction modulo any prime. Even over a finite field, existence of a form with maximal rank would imply existence over its algebraic closure, where the open-torus argument applies. Thus the exclusions are valid in every characteristic.

## 3. All the positive cases

For \(n=1\) the quotient is \(K[x]/(x^{dk})\); for \(d=1\) it is a polynomial ring truncated at degree \(k\). Both have SLP over any field by direct multiplication. For \(n=2\), this follows from [Harima–Migliore–Nagel–Watanabe (2003), Proposition 4.4](https://arxiv.org/pdf/math/0208201#page=22) for every Artinian quotient in two variables in characteristic zero. For \(k=1\) the classical Stanley–Watanabe monomial complete intersection theorem applies; see [the 2018 Problem H source, §2.3](https://amj.math.stonybrook.edu/pdf-Springer-final/018-0088.pdf#page=11) for this attribution. For \((d,k)=(2,2)\), the accompanying [Boolean-layer proof](strong-lefschetz-squares-of-quadratic-monomial-complete-intersections.md), §§1–3, proves the characteristic-zero assertion for every \(n\) (and separately classifies the positive characteristics in this square case).

The two sporadic cases have the finite exact certificate [sporadic replay](strong-lefschetz-powers-uniform-monomial-ci-sporadic-replay.js). It makes the monomial list by \(0\le b_i<dk,\ \sum_i\lfloor b_i/d\rfloor<k\), takes every pair of nonzero components in positive degree difference, and performs ordinary Gaussian elimination modulo \(101\) on the true multinomial matrices. This gives
\[
\begin{array}{c|c|c}
(n,d,k)&(\dim T_0,\dim T_1,\ldots)&\text{number of maximal-rank maps}\\ \hline
(3,2,3)&(1,3,6,10,15,21,18,6)&28\\
(3,3,2)&(1,3,6,10,15,21,22,18,9,3)&45.
\end{array}
\]
Every coefficient is an integer and the factorial arguments are less than \(101\); modular full rank proves full rank over every field of characteristic zero. Maps with a vanishing component have automatic maximal rank. This covers the entire positive list.
