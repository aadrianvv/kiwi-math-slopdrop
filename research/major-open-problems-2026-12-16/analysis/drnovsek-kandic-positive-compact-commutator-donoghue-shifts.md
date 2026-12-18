# A positive compact-factor commutator for every Hilbert–Schmidt weighted backward shift

Drnovšek and Kandić, [*Positive operators as commutators of positive operators*, Example 4.3 and Question 4.4](https://arxiv.org/html/1707.00882#S4) (2017 preprint, [published paper](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/245/2/105174/positive-operators-as-commutators-of-positive-operators)), ask whether a compact backward shift with decreasing nonsummable positive weights can be written as \(AB-BA\), with both factors lattice-positive and at least one compact. They show that no diagonal factor works, and that no quasinilpotent factor works under the compact-factor requirement. The broader question was posed for general positive compact quasinilpotent operators in [OPSO Problem 17](https://arxiv.org/html/2410.00416v2#S4).

We prove this for every square-summable weight sequence, including all positive decreasing nonsummable square-summable sequences, such as \(w_i=1/i\). In fact a slightly more flexible adjacent-product hypothesis works. The square-summability boundary is necessary **for the specific two-coordinate block-diagonal construction**, not proved necessary for general positive commutators. Positivity throughout means preservation of coordinatewise nonnegativity, not positive semidefiniteness in the Hilbert-space sense.

### 1. Compact construction

Let \(C=(C_{ij})\) with \(C_{i,i+1}=w_i>0\) and all other entries zero. Assume \(w_i\to0\), and assume
\[
 \sum_{j\ge1}w_{2j}(w_{2j-1}+w_{2j+1})<\infty.
 \tag{1}
\]
In particular every \(\ell^2\) sequence satisfies (1) by Cauchy–Schwarz. The argument works on each \(\ell^p\), \(1\le p\le\infty\), and on \(c_0\); the original Question 4.4 uses \(\ell^2\).

Group coordinates into the consecutive pairs \(2j-1,2j\). There is a positive sequence \(y_j\to0\) with \(w_{2j-1}/y_j\to0\) and
\(\sum_j w_{2j}(y_j+y_{j+1})<\infty\). To obtain it, multiply \(w_{2j-1}\) by a sequence \(L_j\to\infty\) sufficiently slowly that the products still tend to zero and the series in (1), rewritten as a sum over odd indices, remains summable with multiplier \(L_j\). Explicitly, choose successive tail cutoffs beyond which the unweighted tail sum is \(<2^{-m}/m^2\) and the odd weights are \(<1/m^2\), then set \(L_j=m\) on the \(m\)-th resulting block. The same slow-multiplier argument applied to \(w_{2j}(y_j+y_{j+1})+2^{-j}\) gives positive \(d_j\) with \(\sum d_j<1/2\) and
\[
 w_{2j}(y_j+y_{j+1})/d_j\longrightarrow0.
 \tag{2}
\]
The bound \(1/2\) is achieved by one common rescaling.

Set \(u_j=2+\sum_{k<j}d_k\) and \(v_j=1-\sum_{k<j}d_k\), and let \(B\) be block diagonal with blocks
\[
 B_j=\begin{pmatrix}u_j&y_j\\0&v_j\end{pmatrix}.
\]
Let \(A\) have diagonal blocks \(A_j=\operatorname{diag}(w_{2j-1}/y_j,0)\), first block superdiagonal \(M_j\) and every other block zero, where
\[
 r_j=\frac{w_{2j}}{u_{j+1}-v_j},\qquad
 M_j=\begin{pmatrix}y_jr_j/d_j&0\\ r_j& y_{j+1}r_j/d_j\end{pmatrix}.
\]
All entries are nonnegative. The \(B_j\) have bounded norms. The norms of \(A_j\) and \(M_j\) tend to zero, since \(u_{j+1}-v_j\ge1\), (2) holds, and \(w_{2j}\to0\). Hence \(A\) is a norm limit of finite block cutoffs: in every indicated sequence space the remainder of each of its two block diagonals has norm bounded by the supremum of the remaining block norms. In particular \(A\) is compact.

The diagonal block \(A_j B_j-B_j A_j\) is \(w_{2j-1} E_{12}\). The cross block \(M_j B_{j+1}-B_j M_j\) is \(w_{2j}E_{21}\): its lower-left entry is \((u_{j+1}-v_j)r_j\), and its two diagonal entries cancel because \(u_{j+1}-u_j=v_j-v_{j+1}=d_j\). Its upper-right entries from the two products agree by the definitions of the diagonal entries of \(M_j\). No other blocks occur in the commutator. Thus \(C=AB-BA\) exactly.

### 2. The gate for two-coordinate block-diagonal \(B\)

We first justify the triangular form for any candidate on \(\ell^2\). If \(C=AB-BA\ge0\) with \(A,B\) positive and one compact, then \(C\) belongs to the radical of their generated Banach algebra by Kandić–Šivic [Corollary 4.6](https://arxiv.org/pdf/1405.4988#page=12) (2014 preprint). If \(A+B\) had a positive entry \((i,j)\) with \(i>j\), then \((A+B)C^{i-j}\) would have a positive diagonal entry at \(i\), since \(C^{i-j}e_i=(w_j\cdots w_{i-1})e_j\). A positive operator with such an entry has spectral radius at least that entry by iterating positivity, while membership in the radical implies quasinilpotence. This contradiction proves that both factors are upper triangular. This reduction uses no quasinilpotence assumption on the factors themselves.

Now suppose \(B\) is block diagonal in the consecutive pairs, with blocks \(B_j\) of the displayed form but arbitrary nonnegative entries. Let \(a_{11}^{(j)},a_{22}^{(j)},a_{12}^{(j)}\) denote the entries of the triangular diagonal block of \(A\), and let \(p_j,r_j,s_j\) denote the upper-left, lower-left, lower-right entries of its \(j,j+1\) block. This does not impose a bandwidth on \(A\). Direct multiplication yields
\[
\begin{split}
 w_{2j-1}&=y_j(a_{11}^{(j)}-a_{22}^{(j)})+(v_j-u_j)a_{12}^{(j)},\\
 w_{2j}&=(u_{j+1}-v_j)r_j,\qquad
 y_j r_j=(u_{j+1}-u_j)p_j,\qquad
 y_{j+1}r_j=(v_j-v_{j+1})s_j .
\end{split}
\]
In particular \(r_j>0,\ u_{j+1}>v_j\). If \(y_j>0\) then the middle equality forces \(u_{j+1}>u_j\); if \(y_j=0\) then the first equality forces \(v_j>u_j\), again implying \(u_{j+1}>u_j\). Thus \(\sum_j(u_{j+1}-u_j)<\infty\).

For \(j\ge2\) with \(y_j>0\), the last equality at \(j-1\) gives \(v_{j-1}>v_j\), while \(u_j>v_{j-1}\). Hence \(u_j>v_j\), so \(w_{2j-1}\le y_j\|A\|\). Also \(r_j\ge w_{2j}/\|B\|\). Multiplying and using the middle equality gives
\[
 w_{2j-1}w_{2j}\le \|A\|^2\|B\|(u_{j+1}-u_j).
\]
For \(y_j=0\), the first equality instead gives \(w_{2j-1}\le\|A\|(v_j-u_j)<\|A\|(u_{j+1}-u_j)\); bounding \(w_{2j}\le\|C\|\) again gives a summable product. Thus \(\sum_jw_{2j-1}w_{2j}<\infty\). For decreasing weights this is equivalent to \(\sum_i w_i^2<\infty\), since the product is between the adjacent squared weights. Consequently the two-coordinate block-diagonal \(B\) method cannot reach decreasing nonsquare-summable examples. This is not a negative result for general \(B\).

The earlier Theorem 4.1 of Drnovšek–Kandić handles very rapidly decaying matrix entries including square-root summable weights by a diagonal factor. Their Theorem 5.3 gives two positive factors for arbitrary positive compact shifts in this space, without requiring one of the factors compact. Targeted searches for their Example 4.3, Question 4.4, and compact-factor positive weighted-shift representations did not locate an exact prior for (1). The general decreasing nonsquare-summable sequence, and the unrestricted OPSO question, remain outside this argument.
