# AIM 2006 spectral sparsity Question 0.41: surjective coefficient-like maps exist in exactly the dimensions n ≥ 3

Checked preparation, 19 December 2026. This answers the polynomial-map relaxation in the AIM workshop report, not the irreducible 2n conjecture.

## 1. Exact question and dimension three

The AIM workshop [*Spectra of Families of Matrices Described by Graphs, Digraphs, and Sign Patterns*](https://aimath.org/pastworkshops/matrixspectrum.html) took place on 23–27 October 2006. Its [final report, Proposition 0.39 and Question 0.41, pp. 11–12](https://aimath.org/pastworkshops/matrixspectrumrep.pdf#page=12), asks whether a surjection \(F=(p_1,\ldots,p_n):\mathbb R^n\to\mathbb R^n\) can have the following five properties:

- all \(p_i(0)=0\);
- \(\deg p_i\le i\);
- the zero fiber is infinite;
- any \(1\le k<n\) coordinates together use at least \(k+1\) indeterminates;
- each coordinate is a signed sum of distinct monomials, with coefficients in \(\{-1,0,1\}\).

The revised report renumbers these as [Proposition 2.4 and Question 2.6, §2.1](https://www.academia.edu/27433399/AIM_Workshop_Spectra_of_Families_of_Matrices_described_by_Graphs_Digraphs_and_Sign_Patterns_Final_Report_Mathematical_Results_revised_).

**Theorem.** Such a map exists exactly for \(n\ge3\). In dimension three one can also require \(p_i\) to be homogeneous of degree \(i\), multi-affine, and have pairwise disjoint monomial supports.

Indeed, set
\[
 F(x,y,z)=\bigl(x+y+z,\;x(y-z),\;xyz\bigr).
\]
Every coordinate uses all three indeterminates; the degrees, coefficients and monomial claims are immediate. The entire line \((0,t,-t)\) lies in the zero fiber.

For a target \((a,b,c)\) with \(b\ne0\), let \(x>0\) and prescribe \(y+z=a-x\), \(y-z=b/x\). These uniquely define real \(y,z\) and
\[
 4xyz=x(a-x)^2-\frac{b^2}{x}.
\]
The right side is continuous on \((0,\infty)\) and tends to \(-\infty\) at zero and to \(+\infty\) at infinity. Thus it attains \(4c\). If \(b=0\), take \(y=z=(a-x)/2\) with arbitrary real \(x\); the resulting \(4xyz=x(a-x)^2\) is a monic cubic and hence attains \(4c\).

## 2. All dimensions and sharp lower endpoint

For \(n\ge3\), use coordinates \((x,y,z,w_4,\ldots,w_n)\) and put
\[
 p_1=x+y+z+\sum_{j=4}^n w_j,\qquad p_2=x(y-z),\qquad
 p_3=xyz,\qquad p_j=w_j-x\quad(4\le j\le n).
\]
The zero fiber contains \((0,t,-t,0,\ldots,0)\). The degree, monomial and vanishing assertions hold. A proper coordinate subcollection containing \(p_1\) uses all \(n\) variables. Otherwise, a subcollection of only tail coordinates uses its \(k\) private variables plus \(x\). If it also contains one or both of \(p_2,p_3\), it uses all three core variables plus one private variable per tail coordinate. This proves the support condition.

Given target \((a,b,c,d_4,\ldots,d_n)\), put \(w_j=d_j+x\). The first equation becomes \(\kappa x+y+z=A\) with \(\kappa=n-2>0\), \(A=a-\sum d_j\). The preceding proof now uses \(x(A-\kappa x)^2-b^2/x\) for \(b\ne0\), and the real cubic \(x(A-\kappa x)^2\) for \(b=0\). Both arguments work since the cubic leading coefficient is \(\kappa^2>0\).

For \(n=1\), a surjective polynomial of degree at most one has a singleton zero fiber. For \(n=2\), surjectivity forces \(p_1\) to be a nonzero linear form (its constant is zero). On the line \(p_1=0\), an infinite common zero set makes the univariate restriction of \(p_2\) identically zero. But then \((0,1)\) is not in the image. Thus dimension three is minimal even before imposing the support or coefficient restrictions.

## 3. Relation to actual characteristic coefficients and priority

The three-variable witness cannot be the characteristic-coefficient map of an irreducible normalized \(3\times3\) pattern with \(2n-1=5\) nonzeros. Its first component contains all three variables, so each unreduced variable would need to be a diagonal loop. The remaining two entries forming the normalization tree would be the only off-diagonal entries and cannot give strong connectivity on three vertices. There is also a polynomial inconsistency: three independent diagonal variables force all three pair products into the second characteristic coefficient, because none of those variables occurs off the diagonal; here the \(yz\) product is absent. Finally, the original question here is about \(\mathbb R^n\), not \((\mathbb R\setminus\{0\})^n\) or a positive orthant, and the cubic witness cannot give third coordinate zero on the smaller nonzero-coordinate domain.

[Deaett–Garnett (2021), *Algebraic conditions and the sparsity of spectrally arbitrary patterns*, §§4–5](https://doi.org/10.1515/spma-2020-0136) studies genuine normalized determinant coefficient maps, including nonzero-variable domains and exact sign or support information. That does not follow from, nor is answered by, this relaxed example. Focused searches for the two exact question numbers and their Proposition phrases, for real surjective multilinear maps in the spectral-pattern literature, and for the three-coordinate formula did not locate an earlier solution to this literal auxiliary question. No claim is made about the full spectral sparsity conjecture or about solving Question 0.40 (classification of genuine coefficient maps).
