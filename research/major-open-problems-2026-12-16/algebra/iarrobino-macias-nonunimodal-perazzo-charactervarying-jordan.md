# A quartic family with local Jordan type beyond the contiguous bound in its first rank

[Iarrobino–Macias Marques, 2021, Question 3.21](https://arxiv.org/html/2112.14664v1#S3.SS4) asks for a local Artinian Gorenstein algebra \(A\) whose generic Jordan type differs from that of \(A^*=\operatorname{gr}_{\mathfrak m}A\), certified using the contiguous-partition bound \(P_{A^*}\preceq P_c(H(A))\). It specifically points toward nonunimodality in the top symmetric row. We give an explicit quartic family over every characteristic with \(A^*\) itself Gorenstein and nonunimodal, and with the first multiplication rank already *larger* than that of \(P_c(H)\). The partitions \(P_A\) and \(P_c(H)\) are incomparable, so this is not a solution to Question 3.22 about strict partition dominance.

## Construction and the unchanged associated graded algebra

Fix \(m\ge6\), put \(u=\binom{m+1}{2}\), \(r=m+\binom{m+2}{3}\), and use base dual variables \(U_1,\ldots,U_m\) and one transverse dual variable \(X_\alpha\) for each monomial multi-index \(|\alpha|=3\). All powers below are divided powers; \(U^{[\alpha]}=\prod_i U_i^{[\alpha_i]}\). Write
\[
 f=\sum_{|\alpha|=3}X_\alpha U^{[\alpha]},\qquad
 g=U_1\sum_{\alpha_1=0,\ |\alpha|=3}X_\alpha^{[2]},\qquad A=R/\operatorname{Ann}(f+g).
\]
Here \(R\) is the local power series ring in the corresponding lower-case variables. The homogeneous quartic f is the standard full-cubic Perazzo (Stanley idealization) construction. Its nonunimodal Hilbert function is \(H=(1,r,2u,r,1)\): first derivatives in the transverse variables give all base cubics, first derivatives in the base directions are independent and mixed, and order-two derivatives give all pure-base quadrics plus an independent u-dimensional mixed space. Independence of the pure-base orders acting on f follows from duality with the full space of cubics (a nonzero order ≤3 operator acts nontrivially on some cubic). Conciseness gives the r independent linear third derivatives by apolar duality.

Every cubic correction, not just g, preserves this Hilbert function. The third derivatives still span all r linear heads, and constants are already supplied by order four. The second derivatives add exactly the original \(2u\) independent quadratic heads, since their correction terms are linear and hence already in the third-derivative span. The first derivatives then add exactly the original r independent cubic heads, and the dual generator adds one more dimension. The initial annihilator of f+g is contained in the homogeneous annihilator of f, since the lowest-order term of any annihilator must kill the top quartic. Equal colengths give \(A^*=R/\operatorname{Ann}f\). In particular the top symmetric row is all of H. The inequality \(r>2u\) holds already for \(m\ge3\), since \(r-2u=m(m-1)(m-2)/6\).

## Exact ranks and the contiguous comparison

Use \(\ell=u_1+x_{3e_1}\), which is linear in the displayed local coordinates. Its first contraction with f+g is
\[
 \sum_{\alpha_1>0} X_\alpha U^{[\alpha-e_1]}+U_1^{[3]}
       +\sum_{\alpha_1=0}X_\alpha^{[2]}.
\]
Let \(v=\binom{m+1}{3}=r-m-u\). The cubic part is concise on its \(m+u\) variables: its u transverse derivatives give the pure-base quadrics and its m base derivatives are independent mixed quadrics. By apolar duality its order-two derivatives span the \(m+u\) corresponding linear heads (and constants appear in order three). The displayed added quadratic part contributes precisely v independent new linear derivatives in disjoint variables. Thus the rank of the first power, which is the dimension of the full contraction span of this derivative of f+g, is \(r+2+m+u\).

The second contraction is \(\sum_{i=1}^{m} X_{2e_1+e_i}U_i+2U_1^{[2]}\), with first-derivative rank \(2m\) by its identity mixed block, even in characteristic two. Its apolar length is \(2m+2\). The third contraction is a nonzero linear form with coefficient 1 at \(X_{3e_1}\), hence length 2. The fourth contraction is 4, so has length 1 except in characteristic two where it is zero. The higher ranks vanish. Including power zero, the rank sequence for this element is therefore
\[
  (\,2+2r+2u,\quad r+2+m+u,\quad 2m+2,\quad 2,\quad
          {\bf1}_{\operatorname{char} k\ne2},\quad0,\ldots\,).
\tag{1}
\]
These are also the generic ranks, even when \(\ell\) may have higher terms. Indeed, generically its linear base component is nonzero and can be changed to \(u_1\) by a base-variable change and the dual change on the full transverse cubic space preserving f. For power one apply the universal upper bound of the apolar-rectangle formula in the companion (delete rows of order <1 and columns of order <2 from the full scalar pairing for \(\ell\circ(f+g)\)). This loses at most \(r+2\); the remaining rectangle depends only on the cubic leading contraction of f and has rank \(m+u\) by the same pure/mixed argument for any transverse component of \(\ell\). For power two delete rows and columns both of order zero, losing at most 2. Its remaining rectangle is the quadratic mixed form of rank \(2m\), independent of the pure-base quadratic part. Higher-order terms in \(\ell\) cannot affect either of the two rectangles. For powers three and four the stated maxima follow from their degrees and, in characteristic two for power four, from Frobenius: every fourth power of a variable annihilates f. A dense open bound is the global rank bound, and (1) attains it.

The contiguous partition is \((5,3^{2u-1},1^{2(r-2u)})\). Its first power rank is \(2+4u\), so the strict first-rank excess in (1) equals
\[
r+m-3u=\frac{m(m-1)(m-5)}{6}>0.
\]
For \(m=6\) the Hilbert function is \((1,62,42,62,1)\) with first rank 91 versus 86. Since any homogeneous degree-one map on \(A^*\) has rank at most the sum of the adjacent minima, namely \(2+4u\), this certifies the strict difference asked for in Question 3.21 by exactly the contiguous-bound method. Its second power rank is however \(2+2u>2+2m\), so no dominance over \(P_c(H)\) follows (and this family's generic type does not dominate it). In characteristic two the final rank deficit is additional but the strict first-rank separation still holds.

For clarity, the conclusion \(P_A\neq P_{A^*}\) also holds when the generic multiplier of the graded algebra is allowed to be nonhomogeneous. Its generic first contraction has the same cubic head as above, and a quadratic correction from higher terms of the multiplier applied to f. That quadratic correction is at most linear in the transverse variables. The transverse derivatives indexed by \(\alpha_1=0\), which kill the cubic head, can consequently add only base-linear terms already spanned by the second derivatives of the cubic head. It follows that the graded algebra's generic first rank is \(2+2(m+u)\), attained by a linear multiplier, rather than \(r+2+m+u\). For powers \(q\ge2\), the upper bounds just proved also apply to \(f\) alone, so the first-power separation gives strict dominance over the generic graded type, not merely inequality of partitions.

**Priority.** The nonunimodal homogeneous construction is Stanley's idealization, not new. [Iarrobino–Macias Marques–McDaniel, *Artinian algebras and Jordan type*, J. Commutative Algebra 14 (2022), Example 3.2, pp. 395–396](https://uniwersalizm.uken.krakow.pl/wp-content/uploads/sites/122/2024/05/Lefschetz-Preparatory-School-Notes-by-Macias-Marques-v2.pdf#page=63) computes the homogeneous \(m=3\) case and discusses the contemplated jump. The new ingredient here is the explicit lower cubic on the missing transverse directions and the resulting strict excess above the contiguous first-rank bound for \(m\ge6\), with the associated graded fixed. The 2021 paper also has examples distinguishing local and graded types by other means; no priority for that broader phenomenon is claimed.
