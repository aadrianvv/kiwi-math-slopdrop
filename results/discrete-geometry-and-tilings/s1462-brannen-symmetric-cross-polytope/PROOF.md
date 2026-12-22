# Brannen's centrally symmetric projection-volume comparison fails already in dimension four

In [*Volumes of projection bodies*, Mathematika 43 (1996), 255–264](https://doi.org/10.1112/S002557930001175X), Brannen's abstract explicitly conjectures that the largest centrally symmetric subset of a simplex gives a sharp upper bound for the affine-invariant projection-body volume on all centrally symmetric convex bodies. [Saroglou 2015, introduction, PDF p. 3](https://arxiv.org/pdf/1409.4347#page=3) repeats this as the symmetric counterpart of the separate nonsymmetric simplex conjecture. The two comparisons have different comparators. For the centrally symmetric comparison, a regular cross-polytope in dimension four gives \(R=20>1472/75\), and the conjectured comparator is also beaten in dimension five and every dimension at least nine. No claim is made for dimensions six through eight, for the actual maximizers, or about the nonsymmetric conjecture.

**Priority and scope.** Brannen already disproved Schneider's previous upper bound \(R\le 2^d\) for symmetric bodies. Saroglou's [2011 paper](https://doi.org/10.1112/S0025579311001860) treats three-dimensional zonoids, cones and double cones. [Henk 2025](https://doi.org/10.1007/s10473-025-0107-9) explicitly gives the symmetric lower bound \(2^d(9/8)^{\lfloor d/3\rfloor}\); this already implies eventual failure of Brannen's symmetric comparison when combined with the below cube-slice formula and even the elementary bound \(|Y_d|\le 2^d\sqrt{d+1}\) from graph parametrization. The new comparison here is explicit in the small dimensions and the whole stated range; I found no matching exact small-dimensional comparison in the accessible sources, but Henk's full paper was not available. [Feng–Hu–Liu–Xu 2026](https://arxiv.org/abs/2610.13953) and the [September 2026 product proof, Section 2](https://github.com/openai/math/blob/main/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/paper.pdf) refute the different nonsymmetric simplex comparison. The latter already gives the Cartesian product identity used below; it is included here for completeness.

## 1. Exact comparator

For a \(d\)-body set \(R_d(K)=|\Pi K|_d/|K|_d^{d-1}\) and \(L_d(K)=2^{-d}R_d(K)\), with \(h_{\Pi K}(u)=|P_{u^\perp}K|_{d-1}\) at unit \(u\). This is affine invariant: Cauchy's projection formula and transformation of oriented facet areas give \(\Pi(TK)=|\det T|T^{-t}\Pi K\) for a nonsingular linear map \(T\), and translations leave \(\Pi K\) unchanged. All bodies evaluated below are polytopes.

Let \(m=d+1\) and use the simplex \(\Delta=\{x\in\mathbb R^m:\sum x_i=1,\ x_i\ge0\}\). A centrally symmetric subbody centered at \(c\) lies in \(Q(c)=\Delta\cap(2c-\Delta)\); \(Q(c)-c=\{z:\sum z_i=0,\ |z_i|\le c_i\}\). These centered sets are concave by Minkowski addition, so their \(d\)-volumes to the power \(1/d\) are concave by Brunn–Minkowski. Averaging over coordinate permutations puts a maximum at \(b=(1/m,\ldots,1/m)\). If another \(c\) had the same positive maximum, Brunn–Minkowski equality along the segment from \(c\) to \(b\) would make the two centered sets translates of equal homothets, hence identical. Each coordinate has maximum \(1/m\) in \(Q(b)-b\), so this forces \(c_i\ge1/m\) for all \(i\), i.e. \(c=b\). Thus the unique largest centrally symmetric subset is affinely equivalent to
\[
Y_d=[-1,1]^m\cap \mathbf 1^\perp .
\]

For \(d\ge2\), the \(2m\) facets of \(Y_d\) have antipodal normals \(\pm n_i=\pm P_{\mathbf 1^\perp}e_i/\sqrt{d/m}\), support height \(\sqrt{m/d}\), and a common area \(A=dV\sqrt{d/m}/(2m)\), where \(V=|Y_d|_d\). This is the volume sum of the \(2m\) pyramids from the origin. Cauchy's formula gives \(\Pi Y_d=\sum_{i=1}^m[-A n_i,A n_i]\). For each \(d\)-subfamily of these normals the Gram matrix has diagonal 1 and off-diagonal \(-1/d\), so its determinant is \(m^{d-1}/d^d\). The zonotope volume formula then yields
\[
L_d(Y_d)=2^{-d}V\sqrt m(d/m)^d,\qquad
V=\frac{\sqrt m}{d!}\sum_{j=0}^{\lfloor m/2\rfloor}(-1)^j\binom mj(m-2j)^d. \tag{1}
\]
For the second identity let \(U_i\) be independent uniform variables on \([-1,1]\). The coarea formula on the cube gives \(V=2^m\sqrt m\, f_{\sum U_i}(0)\). For \(W_i=(U_i+1)/2\), the CDF of \(\sum W_i\) is \(m!^{-1}\sum_{j=0}^m(-1)^j\binom mj(t-j)_+^m\) by inclusion-exclusion on the positive-coordinate simplex; differentiate at \(t=m/2\) and change scale back. In particular
\[
L_4(Y_4)=92/75,\quad L_5(Y_5)=6875/5184,\quad
L_9(Y_9)=74705192811/44800000000.
\]

## 2. Cross-polytope comparison

Let \(O_d=\{x:\sum_i|x_i|\le1\}\). It has volume \(2^d/d!\), and its facets have areas \(\sqrt d/(d-1)!\) with normals \(\varepsilon/\sqrt d\) for \(\varepsilon\in\{\pm1\}^d\). Thus Cauchy's formula gives one generator \(\varepsilon/(d-1)!\) from each antipodal pair. The zonotope determinant sum can be taken over ordered choices with replacement, divided by \(d!\): repeated directions give zero. Signs of the representatives do not affect absolute determinants. Therefore for a matrix \(M_d\) with independent uniform signs,
\[
L_d(O_d)=\frac{d^d}{(d!)^2}\,\mathbb E|\det M_d| . \tag{2}
\]
Multiplying rows and columns by signs to make the first row and column all \(+1\), and subtracting the first row from all other rows, gives \(|\det M_d|\) with the same law as \(2^{d-1}|\det B_{d-1}|\), for a matrix \(B_{d-1}\) of independent uniform 0/1 entries. Conditional on the original first row and column, the untouched entries remain independent uniform signs, proving the law.

For \(B_3\) discard zero and repeated rows. Among unordered triples of the seven nonzero binary rows, the determinant magnitudes 0, 1, 2 occur 6, 28, 1 times. Indeed, 15 triples contain the all-ones row; among these only the three complementary pairs give zero, and all other determinants have modulus 1 (the projections of the six rows modulo the all-ones row are the projections of the three coordinate vectors and their negatives). Among the other triples there are three unit rows or three complements of units (one of each, determinants 1 and 2). Two units and one complement give 3 zero determinants and 6 unit determinants by projecting on the third coordinate. One unit and two complements gives 9 unit determinants: modulo that unit the three complements are \((0,1),(1,0),(1,1)\). Hence \(\mathbb E|\det M_4|=8\cdot 6(28+2)/2^9=45/16\). Equation (2) gives
\[
L_4(O_4)=5/4>92/75=L_4(Y_4).
\]

For \(B_4\), the unordered distinct nonzero row counts by determinant magnitude \(0,1,2,3\) are \(425,835,100,5\). For completeness the following integer pseudocode is a finite certificate, with just \(\binom{15}{4}=1365\) terms. The rows are given from the least significant bit, an irrelevant common column convention.
```
H = [0,0,0,0]
for 1 <= b1 < b2 < b3 < b4 <= 15:
    a(i,j) = floor(b_i / 2^(j-1)) mod 2    # i,j = 1..4
    s = 0
    for permutation p of (1,2,3,4):
        s += (-1)^(number of inversions of p) * product_i a(i,p_i)
    H[abs(s)] += 1
assert H == [425,835,100,5]
```
Consequently \(\mathbb E|\det M_5|=16\cdot24(835+2\cdot100+3\cdot5)/2^{16}\) and \(L_5(O_5)=21875/16384>6875/5184=L_5(Y_5)\).

## 3. Products give every dimension at least nine

For polytopes of dimensions \(r,s\), the facets of \(K\times H\) are the products of a facet in one factor with the other factor, with normal in the corresponding coordinate summand. Cauchy's formula gives
\[
\Pi(K\times H)=(|H|\Pi K)\times(|K|\Pi H),\quad
L_{r+s}(K\times H)=L_r(K)L_s(H).
\]
Cubes have normalized value 1 (also for intervals with the convention that the 0-volume of a point is 1). In dimension nine, \(O_4\times O_5\) has normalized value \(109375/65536>74705192811/44800000000\); the difference of cross products is \(4120483938304>0\).

For dimensions 10 to 19 the table lists product factors and exact integer bounds on the two normalized values from (1). The bound for \(Y_d\) is a ceiling of \(1000L_d(Y_d)\); the bound for the product is a floor of \(1000L_d\) of the stated body. In the last five rows \(C_j=[-1,1]^j\), with a zero-dimensional cube factor omitted.

| Dimension | Product | Upper bound on \(1000L_d(Y_d)\) | Lower bound on \(1000L_d\) of product |
|---:|:---|---:|---:|
| 10 | \(Y_5\times Y_5\) | 1743 | 1758 |
| 11 | \(Y_5\times Y_6\) | 1816 | 1881 |
| 12 | \(Y_6\times Y_6\) | 1885 | 2012 |
| 13 | \(Y_6\times Y_7\) | 1952 | 2136 |
| 14 | \(Y_7\times Y_7\) | 2017 | 2267 |
| 15 | \(Y_5^3\times C_0\) | 2080 | 2332 |
| 16 | \(Y_5^3\times C_1\) | 2141 | 2332 |
| 17 | \(Y_5^3\times C_2\) | 2201 | 2332 |
| 18 | \(Y_5^3\times C_3\) | 2259 | 2332 |
| 19 | \(Y_5^3\times C_4\) | 2315 | 2332 |

For \(d\ge20\), [Ball's cube slicing theorem](https://doi.org/10.1090/S0002-9939-1986-0840631-0) gives \(L_d(Y_d)\le B(d):=\sqrt{2(d+1)}(d/(d+1))^d\). The function \((d/(d+1))^d\) decreases, since \(d\log(1+1/d)\) increases. For \(20\le d\le24\), \(B(d)\le\sqrt{50}(20/21)^{20}<2\sqrt2\); already the first four terms of the binomial expansion of \((1+1/20)^{20}\) sum to \(2.6175>5/2\). But \(L_5(Y_5)>13/10\) and \((13/10)^4>2\sqrt2\). For \(d\ge20\),
\[
\frac{B(d+5)}{B(d)}\le \sqrt{\frac{d+6}{d+1}}<13/10 .
\]
Thus induction from these five base dimensions proves that products of \(\lfloor d/5\rfloor\) copies of \(Y_5\) and a cube of the residual dimension strictly beat \(Y_d\).
