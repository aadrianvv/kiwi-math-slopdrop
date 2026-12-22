# Finite isometric \(\ell_1\) embedding can require within a constant of Carathéodory's bound

**Theorem.** For every \(n\ge1010\) there is an explicit integer-valued \(n\)-point \(\ell_1\)-metric whose minimum isometric \(\ell_1\) dimension is \(\binom n2-36\). Thus
\[
             \binom n2-36\ \le\ m_1(n)\ \le\ \binom n2-1 .
\]
This strengthens the companion counterexample to [Ball's 1990 proposed equality, §4, printed p.310](https://www.sciencedirect.com/science/article/pii/S019566981380131X), which gave \(\binom n2-n-2\). The upper bound is Fichet's as recorded in [Deza–Laurent, Proposition 11.2.3](https://ndl.ethernet.edu.et/bitstream/123456789/24408/1/Michel%20Deza.pdf). The gap from the universal upper bound is now an absolute constant, not linear in \(n\). This does not claim the exact universal \(m_1(n)\).

## 1. A fixed gate with an affinely spanning antichain

Use nine binary variables \(y\) and set \(g(y)=a\cdot y\), where
\[
                 a=(-21,13,11,-8,-24,-4,2,14,-29).
\]
The nonempty masks \(Y=\{y\ne0:g(y)=0\text{ or }1\}\) are, in least-significant-bit-first order,
\[
\begin{gathered}
011010000,\ 010101000,\ 111001100,\ 001101100,\ 001010010,\\
101001010,\ 110100110,\ 010011110,\ 011100011,\ 010000111 .
\end{gathered}
\]
They form an inclusion antichain, have sizes between three and five, and the ten-by-ten matrices \([1,y]\) and \([y_2y_3,y]\) on these ten rows have determinants \(1\) and \(-1\), respectively. In particular every affine linear form on nine bits vanishing on \(Y\) is identically zero, and evaluation on \(Y\) has rank ten already for multilinear polynomials of degree at most two with zero constant. A finite exact certificate is given at the end.

## 2. A cut face requiring an independent coordinate for each term

Put \(T=n-10\ge1000\), \(M=\lfloor T/3\rfloor\), \(K=T-M\), \(C=\lfloor31T/60\rfloor\). Besides the nine gate vertices and one outside vertex \(o\), take two ordinary groups of \(M,K\) vertices. Write \(s,t\) for the selected counts in those groups when the cut shore is oriented to exclude \(o\); write \(h=|y|\). The integer quadratic
\[
 q=g(y)(g(y)-1)+F(F-1),\qquad F=2s+3t-Ch
 \tag{1}
\]
is nonnegative at every Boolean input (each integer \(u\) satisfies \(u(u-1)\ge0\)) and has zero constant after reducing squares. Via \(z_v=\delta_{ov}\), \(z_vz_w=(\delta_{ov}+\delta_{ow}-\delta_{vw})/2\) for non-outside bit labels, this defines a nonnegative linear functional on the cut cone. Its nonempty zero cuts have \(y\in Y\), since if \(y=0\) then \(2s+3t\in\{0,1\}\) forces \(s=t=0\). For each \(y\in Y\) they have exactly the count pairs
\[
                  2s+3t=Ch\quad\text{or}\quad Ch+1 .
\tag{2}
\]
All such pairs are used whenever \(0\le s\le M,0\le t\le K\).

Each line in (2) has at least three distinct integer pairs with \(2\le s\le M-2\) and \(2\le t\le K-2\). Indeed for right side \(D\) put \(r=D/(2M+3K)\). Since \(2M+3K\in[8T/3,8T/3+1]\), \(3\le h\le5\), and \(T\ge1000\), one has \(.57\le r\le .97\). Choose the integer \(s_0\equiv2D\bmod 3\) nearest \(rM\), set \(t_0=(D-2s_0)/3\), and use \((s_0,t_0),(s_0-3,t_0+2),(s_0+3,t_0-2)\). The coordinate errors from \((rM,rK)\) are at most \(4.5,3\) and the displayed margins follow.

Every nonempty zero cut selects at least \((2s+3t)/3\ge C>T/2\) ordinary vertices. Hence any two such shores intersect, and both complements contain \(o\). Different gate patterns are incomparable; for the same gate pattern a strict inclusion would increase \(2s+3t\) by at least two, impossible by (2). Thus every two distinct nonempty zero cuts are incompatible under either orientation. As in Ball's original argument, one real coordinate decomposes across its successive gaps into nested cuts with nonnegative coefficients. For a metric in this exposed face every cut term lies in the face, so each coordinate can use at most one nonzero cut. The minimum embedding dimension there equals the minimum number of cut terms.

## 3. Exact rank \(\binom n2-36\)

The cut-coordinate change above is an invertible linear identification with evaluations of the multilinear monomials of degree one and two in all \(n-1\) non-outside bits. We show that the space of polynomials in those monomials vanishing on the zero cuts has dimension 36.

Write \(x_i,z_j\) for the ordinary bits. At any fixed gate and interior pair \((s,t)\) from (2), double swaps of two occupied ordinary positions within a group, with two distinct unoccupied positions, give the pairing equalities \(d_{ij}+d_{kl}=d_{ik}+d_{jl}\) for its mixed degree-two coefficients. Indeed one fixes the remaining \(s-2\) (or \(t-2\)) selected positions outside the four and adds/subtracts the four corresponding evaluations. Therefore within the two groups the coefficients are of the form \(d^x_{ij}=a_i'+a_j'\) and \(d^z_{ij}=b_i'+b_j'\): solve the three equations on a fixed triple, then use the pairing equalities for edges to the triple and between other indices. A cross double swap replacing one bit in each ordinary group gives the rectangular identity \(d^{xz}_{ij}-d^{xz}_{i'j}-d^{xz}_{ij'}+d^{xz}_{i'j'}=0\), so \(d^{xz}_{ij}=p_i+r_j\).

On that fixed \((y,s,t)\) slice the polynomial therefore reduces to a gate-only value plus one effective linear coefficient for each \(x_i,z_j\). Explicitly these coefficients are
\[
 \alpha_i+\eta_i\cdot y+(s-1)a_i'+t p_i,\qquad
 \beta_j+\zeta_j\cdot y+(t-1)b_j'+s r_j .
\]
Comparing two ordinary subsets related by a single swap shows that the coefficients within each group agree there. For each fixed \(y\), the interior count pairs from both lines affinely span the \((s,t)\)-plane. Thus differences of \(a_i'\) and of \(p_i\) vanish, and likewise for \(b_j'\) and \(r_j\). What remains in the coefficient differences is affine linear in \(y\) and vanishes on \(Y\); §1 then gives equality of the remaining coefficient vectors. Thus every vanishing polynomial is symmetric within each ordinary group, and is expressible, on Boolean inputs, as a polynomial of degree at most two in \(s,t,y\).

For each \(y\in Y\) that count polynomial vanishes at three distinct points on each of the two lines (2). Its restriction to each line is a quadratic in one variable, hence zero identically; it is a scalar multiple of \(F(F-1)\) as a polynomial of \((s,t)\). The scalar is the same at every \(y\), since the coefficient of \(s^2\) is fixed and is four times that scalar. Subtract the common multiple of \(F(F-1)\). The remaining polynomial has the form \(P_0(y)+sL_1(y)+tL_2(y)\), where the \(L_i\) are affine and \(P_0\) is quadratic with zero constant. The same count-line comparisons give \(L_1=L_2=0\) on \(Y\), hence identically by affine spanning. Thus the vanishing space is exactly the direct sum of the one-dimensional span of \(F(F-1)\) and the pure gate polynomials of degree one or two vanishing on \(Y\). The latter have dimension \(9+\binom92-10=35\). This proves the claimed rank.

## 4. An explicit integer metric

Enumerate all nonempty zero cuts of (1) in lexicographic bit order, as \(\delta_0,\delta_1,\ldots\). Let \(B=(\binom n2)!+2\) and take \(d=\sum_i B^i\delta_i\). It separates every pair of vertices: the gate bits vary individually and distinguish each other by affine spanning, and the interior count pairs allow any prescribed ordinary bit to vary or two ordinary bits to differ holding the gate fixed. Every non-outside vertex is selected somewhere. No sum of fewer than \(R=\binom n2-36\) face cuts can represent \(d\). In fact from any smaller proposed spanning set, choose independent columns and one additional independent face column. The determinant of a nonzero square row minor of these columns, with the last column varied, gives an integer linear functional vanishing on the proposed span. Its values on cut columns have absolute value at most \((\binom n2)!\), and at least one such value is nonzero. Its evaluation on \(d\) is nonzero by leading base-\(B\) digit dominance, a contradiction. Conic Carathéodory in the \(R\)-dimensional face span gives \(R\) terms as an upper bound for this metric, and §2 equates term count and coordinate count.

## Gate certificate (Python, exact arithmetic)

```python
from fractions import Fraction

a = (-21, 13, 11, -8, -24, -4, 2, 14, -29)
Y = []
for m in range(1, 512):
    y = tuple((m >> j) & 1 for j in range(9))
    if sum(u*v for u,v in zip(a,y)) in (0,1):
        Y.append(y)
assert [''.join(map(str,y)) for y in Y] == [
    '011010000','010101000','111001100','001101100','001010010',
    '101001010','110100110','010011110','011100011','010000111']
assert all(3 <= sum(u) <= 5 for u in Y)
assert all(any(x > y for x,y in zip(u,v)) for u in Y for v in Y if u != v)

def det(rows):
    A = [list(map(Fraction,row)) for row in rows]
    d = Fraction(1)
    for i in range(len(A)):
        k = next((k for k in range(i,len(A)) if A[k][i]), None)
        if k is None:
            return 0
        if k != i:
            A[k],A[i] = A[i],A[k]
            d = -d
        d *= A[i][i]
        for j in range(i+1,len(A)):
            c = A[j][i]/A[i][i]
            A[j] = [v-c*w for v,w in zip(A[j],A[i])]
    return d

assert det([(1,)+y for y in Y]) == 1
assert det([(y[1]*y[2],)+y for y in Y]) == -1
```
