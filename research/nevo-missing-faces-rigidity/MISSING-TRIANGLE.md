# A missing triangle whose added stress has the wrong sign

Research draft. Proposed counterexample, pending external review.

[Novik–Zheng, Conjecture 4.6](https://arxiv.org/pdf/2106.09284#page=9) asks the following for a simplicial $d$-polytope, $d\ge 2k-1$. Adjoin a missing $(k-1)$-face $G$ to the boundary. For each $(k-1)$-element $F\subset G$, is there an affine $k$-stress positive on $G$ and nonpositive on all original $(k-1)$-faces extending $F$?

**No.** Take $d=5$, $k=3$. On the nine-vertex polytope below, add $G=025$ and take $F=25$, writing strings for sets of labels. The augmented stress space is one-dimensional, and every stress on it satisfies
$$
 1308\,\lambda_{256}=13\,\lambda_{025}.
$$
The triple $256$ was already a face. This refutes the proposed **extension** condition, not the weaker Conjectures 4.4, 4.2 or 1.1 of that paper.

## The polytope

Use the following nine vectors $g_v$, in order $0,\ldots,8$, as rows of a Gale matrix $A$:
$$
 A=\begin{pmatrix}
 2&2&1\\1&-2&2\\1&0&2\\-2&1&0\\-2&-1&-2\\
 1&0&-2\\0&-1&-2\\-1&2&1\\0&-1&0
 \end{pmatrix}.
$$
They sum to zero and have rank three. Take a basis of $\ker A^{\mathsf T}$ starting with the all-ones vector. Use the six basis vectors as the rows of a matrix with columns $(1,p_v)$, and set $P=\operatorname{conv}\{p_v\}$. Its dimension is five. A label set is the full zero set of a nonnegative affine function on the configuration exactly when the complement supports a strictly positive dependence of the $g_v$: this follows directly by taking the vector of function values in $\ker A^{\mathsf T}$.

The only singular triple of rows is $128$, with $g_1=g_2+2g_8$, and no pair is dependent. Thus no set of at most three rows supports a positive dependence. A minimal positive support has size at most four, by Carathéodory applied to the origin. The full list of minimal positive supports is
```
0124 0134 0135 0136 0147 0167 0236 0245 0246 0248
0348 0358 0368 0478 0578 0678 1235 1267 1357 1457
1567 1578 2345 2356 2358 2367 2457 2467 2578 2678
```
This is checked by taking each increasing quadruple and testing whether its four row-deletion determinants with alternating signs are all strictly of the same sign. Their complements are the facet label sets, all of size five, and so each facet is a simplex. Every label occurs and every pair occurs. Reading the triples not contained in any of these facets gives, in order,
$$
 M=(012,025,027,037,056,057,128,237,347,456).
$$
In particular these are all missing triangles.

## The cubic identity

Write $g_v$ also for the linear form in three variables with the given coefficients, and $g_{ijk}=g_i g_j g_k$. In the polynomial ring modulo the six augmented coordinate forms $\sum X_i$ and $\sum(p_i)_j X_i$, the vertex variables $X_v$ identify with $g_v$, by the choice of the row basis above. An affine $3$-stress is equivalently a linear functional on the cubic part of this quotient vanishing on the nonface cubics. Indeed pair a polynomial with a stress by using its monomials as differential operators, evaluated at zero. The coordinate forms impose the affine-stress differential equations, and the face ideal imposes the support condition. On a squarefree triple the functional gives exactly its stress coefficient. See also [Novik–Zheng, §3](https://arxiv.org/pdf/2106.09284#page=4).

In the augmented complex the nonface cubics are just the nine members of $M$ other than $025$, since there are no missing edges. Direct expansion gives
$$
 1308\,g_{256}=\sum_{j=1}^{10}c_j g_{M_j},\quad
 c=(-13,13,20,392,-1078,-28,-156,776,784,-1848).
$$
In variables $x,y,z$ both sides equal
$$
 -1308x^2 y-2616x^2 z+5232yz^2+10464z^3 .
$$
Applying a stress gives the claimed relation. For completeness, the coefficient rows $g_{M_j}$ in descending lexicographic monomial order have determinant $-22602240$. Thus the nine vanishing requirements are independent and the tenth value $\lambda_{025}$ may indeed be normalized to one.

All lists, determinants and the identity can be replayed with [this exact integer script](check_missing_triangle.py).