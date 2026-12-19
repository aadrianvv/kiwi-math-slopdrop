# Arbitrarily large induced Boolean lattices of symmetric Hilbert decompositions

For every \(t\ge1\) and every field, there is one local Artinian Gorenstein Hilbert function \(H\) whose poset \(\mathfrak D(H)\) of realized symmetric decompositions contains an **induced copy of the Boolean lattice on \(t\) elements**, under the usual Iarrobino rank-control order. The examples have embedding dimension \(4t-1\), socle degree \(t+3\), and length \(5t(t+1)-2t+2\). Hence for these \(H\) the cardinality is at least \(2^t\) and the width is at least \(\binom{t}{\lfloor t/2\rfloor}\). In particular **every finite partially ordered set occurs as an induced subposet** of \(\mathfrak D(H)\) for some \(H\): embed it in the Boolean lattice of subsets of its ground set by mapping a point to its principal lower ideal.

This addresses the cardinality and order-structure aspects of [Iarrobino–Macias Marques, 2021, §3.4 Question 3.24(i),(iii)](https://arxiv.org/html/2112.14664v1#S3.SS4). It does not characterize all \(H\) with simply ordered decomposition sets, enumerate all decompositions of the constructed \(H\), bound the number of irreducible components of \(\mathrm{Gor}(H)\), or give a bounded embedding dimension.

## 1. One elementary switch

Use a Frobenius linear functional \(\Lambda:A\to k\) on a local Artinian Gorenstein algebra \(A\), meaning one nonzero on its one-dimensional socle. Define
\[
  N_A(i,b)=\operatorname{rank}\big[(u,v)\mapsto\Lambda(uv)\big]_
                                 {\mathfrak m^i\times\mathfrak m^b}
       =\dim\mathfrak m^i/(\mathfrak m^i\cap(0:\mathfrak m^b)).
\]
The two descriptions agree by perfect duality and the ideal property of \(\mathfrak m^b\). These are precisely the numbers in [the authors' equations (2.3)–(2.5)](https://arxiv.org/html/2112.14664v1#S2.SS2). For socle degree \(j\), a symmetric-row entry \(H(a)_u\) is placed in the cell with coordinates \((u,j-a-u)\). Then \(N_A(i,b)\) is the sum of those cells over \(u\ge i\) and \(j-a-u\ge b\). Comparing all \(N(i,b)\) gives the order.

In divided powers set \(F_\epsilon=X^{[3]}Y+\epsilon Y^{[4]}+ZY^{[2]}\) for \(\epsilon=0,1\), and \(A_\epsilon=k[[x,y,z]]/\operatorname{Ann}(F_\epsilon)\). Both have \(H=(1,3,3,2,1)\). Indeed their contraction spaces in orders at least 4,3,2,1,0 successively add the following independent directions:
\[
  1;\quad X,Y;\quad XY,X^{[2]},\epsilon Y^{[2]}+Z;
  \quad X^{[2]}Y,\,X^{[3]}+\epsilon Y^{[3]}+ZY,\,Y^{[2]};\quad F_\epsilon .
\]
All ranks are valid in every characteristic. The binary quartic head has Hilbert function \(H(0)=(1,2,2+\epsilon,2,1)\): its order-two contractions are \(XY,X^{[2]},\epsilon Y^{[2]}\), and it is concise in two variables. Thus for \(\epsilon=0\) the remaining nonzero row is \(H(1)=(0,1,1,0)\), and for \(\epsilon=1\) it is \(H(2)=(0,1,0)\); nonnegativity and the specified centers force these rows. The cell array for \(A_1\) minus that for \(A_0\) is exactly \(+1\) at \((1,1),(2,2)\) and \(-1\) at \((1,2),(2,1)\). Therefore
\[
                 N_{A_1}(i,b)-N_{A_0}(i,b)=\mathbf1_{\{i=b=2\}} .
\tag{1}
\]
The underlying two quartic decompositions are prior; see [Jelisiejew–Masuti–Rossi, Example 5.2](https://arxiv.org/pdf/2202.04021#page=17) and [Altafi–Iarrobino–Macias Marques, Example 1.9 and §3.1](https://arxiv.org/html/2307.00957v1#Thmexample1.9). The arithmetic realization in the characteristic-dependence companion supplies these particular bases uniformly. The new construction below makes independent switches at separated response coordinates for a single fixed Hilbert function.

## 2. Separate the switches by tensoring with a univariate algebra

Put \(A_{\epsilon,d}=A_\epsilon\otimes_k k[z_d]/(z_d^{d+1})\) for \(d\ge0\), using a new variable (the \(d=0\) factor is just \(k\)). Its Hilbert function is the convolution with \((1,1,\ldots,1)\) of length \(d+1\), independent of \(\epsilon\), and its socle degree is \(4+d\). For the tensor Frobenius functional, the pairing couples \(A_\epsilon z_d^q\) only to \(A_\epsilon z_d^{d-q}\). In that summand the order-\(i\) filtration is \(\mathfrak m_{A_\epsilon}^{(i-q)_+}z_d^q\), by the binomial expansion of powers of the tensor maximal ideal. Hence
\[
 N_{A_{\epsilon,d}}(i,b)
    =\sum_{q=0}^{d} N_{A_\epsilon}\big((i-q)_+,(b-d+q)_+\big).
\]
Using (1), the switch from \(\epsilon=0\) to \(1\) increases \(N\) by 1 precisely at the \(d+1\) coordinates
\[
                   (i,b)=(2+q,\,2+d-q),\qquad 0\le q\le d .
\tag{2}
\]
The sets (2) for distinct \(d\) are disjoint because they lie on distinct antidiagonals. No change of filtered bases or characteristic assumption enters this computation.

## 3. Keep all switches in one fixed Hilbert-function fiber

For each \(E\subseteq\{0,\ldots,t-1\}\), take the connected sum of the \(t\) algebras \(A_{\mathbf1_{\{d\in E\}},d}\). In detail, write \(A_d=k\oplus\mathfrak m_d\) for the chosen factors. Form the fiber product \(k\oplus\bigoplus_d\mathfrak m_d\), where mixed products in different summands are zero, then identify their socle generators \(s_d\) by quotienting by the span of \(s_d-s_0\). This is a local Artinian Gorenstein algebra: if a maximal-ideal class annihilates each summand, its product with that summand is supported on that one factor and cannot be a nonzero socle difference. The component in that factor lies in its socle, and all socles were identified. The Frobenius functional can be taken to be the sum of normalized functionals on the maximal-ideal summands, each giving \(s_d\) value 1.

For every \(i\ge1\), the \(i\)-th maximal-ideal power is the image of \(\bigoplus_d\mathfrak m_d^i\). Its dimension is the sum of the factors' dimensions minus \(\max(0,\#\{d:4+d\ge i\}-1)\), the dimension of the socle-difference subspace meeting that direct sum. This proves that the total Hilbert function is independent of \(E\), even though the factors have different socle degrees. These Hilbert functions are nonsymmetric: \(h_{j-1}=2\) for \(t=1\) and \(h_{j-1}=3\) for \(t\ge2\), whereas \(h_1=4t-1\). It also gives socle degree \(t+3\), and shows that the tangent dimensions add, giving \(3+4(t-1)=4t-1\). Length is \(\sum_{d=0}^{t-1}10(d+1)-2(t-1)\) as claimed.

For \(i,b\ge1\), the pairing before the socle identifications on the positive powers is block diagonal, so its rectangular rank is the sum of the factors' ranks. Quotienting by the socle differences does not change it, since those differences are orthogonal to all positive powers. When either index is zero the rank is just the dimension of the other power, already independent of \(E\). Thus (2) gives the complete difference of the rank-control arrays between choices. On antidiagonal \(d+4\), the switch at \(d\) is the unique contribution to that difference. Consequently the decomposition for \(E\) is at most that for \(E'\) exactly when \(E\subseteq E'\), proving the induced Boolean copy and all stated consequences.
