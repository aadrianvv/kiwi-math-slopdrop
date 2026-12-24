# Propp's Problem 27: exact Gram determinants for Aztec rectangles and fool's diamonds

[Propp, Enumeration of Matchings (1999), Problem 27, pp. 282–283](https://faculty.uml.edu/jpropp/matchings.pdf#page=28) asks for \(\det(KK^*)\) for the Kasteleyn–Percus matrix of either an \(m\)-by-\(n\) Aztec rectangle or an order-\(n\) fool's diamond. For an unbalanced graph take \(K\) with the smaller color class as rows. The formulas below evaluate both families for all sizes. They also show that the printed fool's-diamond examples are **positive square roots**, not determinants: at order two the sole row has four unit-magnitude entries, hence the determinant is \(4\), whereas the table lists \(2\).

**Prior scope.** Propp credits Matt Blum's Aztec rectangle formulas for \(m=1,2,3\) and lists the first eight fool's-diamond values; the author's [2015 update pp. 38–39](https://faculty.uml.edu/jpropp/eom.pdf#page=38) gives the same scope. The square-root product is the conjecture credited to Seiichi Manyama (January 2021) in [OEIS A071102](https://oeis.org/A071102), with the even normalization also in [A340166](https://oeis.org/A340166). [Left to Solve's public review](https://github.com/lefttosolve2/open-math-agents/issues/119583) independently spotted the order-two mismatch and checked the eight table terms numerically; it did not establish the square-root interpretation or the product for all orders. We credit [Knuth's 1997 Corollary 1 and Theorem 2](https://arxiv.org/pdf/math/9501234#page=2) for the tensor-product spectrum and checkerboard spanning-tree enumerations, not the Gram reduction that connects them to Propp's two families. The prior [holey Aztec rectangle counts](https://www.mat.univie.ac.at/~kratt/artikel/holeyazt.html) prescribe defects along a line and do not give the present full rectangular Gram determinant. Targeted searches did not locate the Aztec rectangle formulas below or a proof identifying the correctly normalized fool's-diamond sequence.

## 1. Fool's rectangles, and the normalization of Propp's sequence

Let \(D_{p,q}\) be the square-grid graph which in rotated coordinates \(u=x+y,\ v=x-y\) consists of all integer pairs \(0\le u\le 2p,\ 0\le v\le 2q\) with \(u\equiv v\pmod2\). Adjacency in these coordinates is change by \((\pm1,\pm1)\). Translation of the rotated coordinates shows that \(D_{n-1,n-1}\) is exactly the order-\(n\) fool's diamond pictured by Propp: in ordinary coordinates it has \(|x|+|y|\le n-1\). The odd–odd class (rows of \(K\)) has \(pq\) vertices and the even–even class (columns) has \((p+1)(q+1)\).

In the square-grid coordinates, use weight \(1\) on horizontal edges and \(\mathrm{i}\) on vertical edges. Equivalently, on the \((u,v)\)-board use \(1\) for steps with \(\Delta u\,\Delta v>0\), \(\mathrm{i}\) for the other slope. All bounded faces in each of the board graphs used here are elementary quadrilaterals; at a boundary there may also be edges incident to the unbounded face on both sides. The quotient of the alternating products on each elementary quadrilateral is \(-1\), so this is a Kasteleyn–Percus choice. Compared to any such signing with the same magnitudes, the ratio has trivial alternating cycle products, since bounded face cycles generate the plane graph cycle space. A spanning tree, followed by those cycle identities, then gives row and column unit phases producing the ratio. This does not change \(\det(KK^*)\). This is also the gauge invariance discussed by Propp following Problem 6.

Let \(A_s\) be the adjacency matrix of the \(s\)-vertex path. Each row for \(D_{p,q}\) has four unit entries, and any two rows with one equal coordinate and nearest different coordinate on the odd–odd grid have two common neighbors of canceling phases. Any two rows neighboring in both odd–odd coordinates have one common neighbor, with the same phase in the two rows (their opposite steps have the same slope). No other rows have common neighbors. It follows that
\[
KK^*=4I_{pq}+A_p\otimes A_q,\qquad
\det(KK^*)=\prod_{j=1}^p\prod_{k=1}^q
\left(4+4\cos\frac{j\pi}{p+1}\cos\frac{k\pi}{q+1}\right).
\tag{1}
\]
The product follows by using the sine eigenbasis of each path, as in Knuth's tensor-product calculation. Empty matrices and products have determinant or value one.

Pair the positive and negative cosines in each coordinate, and note that any central zero contributes only a factor \(4\). Then
\[
\sqrt{\det(KK^*)}=
2^{pq}\prod_{j=1}^{\lfloor p/2\rfloor}\prod_{k=1}^{\lfloor q/2\rfloor}
\left(1-\cos^2\frac{j\pi}{p+1}\cos^2\frac{k\pi}{q+1}\right).
\tag{2}
\]
This square root is integral: write the right side as the integer power \(2^{pq-4\lfloor p/2\rfloor\lfloor q/2\rfloor}\) times a product of \(16-\alpha_j^2\beta_k^2\), with \(\alpha_j,\beta_k\) the positive path eigenvalues \(2\cos\) in the two factors. The squared nonzero path eigenvalues, without repetitions, are Galois-invariant sets of algebraic integers. The product is therefore a rational algebraic integer.

For \(p=q=n-1\), (2) is exactly Manyama's odd and even products: the prefactor is \(4^{2r^2}\) at \(n=2r+1\), and \(2\cdot4^{2r(r-1)}\) at \(n=2r\). The direct second-order values are \(4\) for (1) and \(2\) for (2). All eight printed examples agree with (2). The correction is to the sequence's description; the numerical product conjecture for the intended square-root sequence is true.

There is an alternative combinatorial expression. The matrix \(A_p\otimes A_q\) splits into Knuth's checkerboard components \(EC_{p,q}\) and \(OC_{p,q}\). Call their characteristic polynomials \(P_E,P_O\). By sign symmetry of their spectra, (1) is \(P_E(4)P_O(4)\); Knuth's identities give \(P_E(4)=4^{pq\bmod2}P_O(4)\) and \(P_O(4)=\tau(EC_{p+2,q+2})\), where \(\tau\) denotes the spanning-tree count. In particular (2) is \(2^{pq\bmod2}\tau(EC_{p+2,q+2})\) when \(p,q\ge1\). This explains why the correctly normalized sequence is integral in graph-theoretic terms as well.

## 2. Aztec rectangles as one explicit Toeplitz determinant

The standard Aztec rectangle is Knuth's odd board component on \([0,2m]\times[0,2n]\), with the same diagonal adjacencies; see also [Ciucu, §4](https://www.mat.univie.ac.at/~kratt/akkomb/ciucfact.pdf#page=9). Assume \(1\le m\le n\), interchanging the board axes if necessary. Rows are indexed \((2a+1,2b)\), \(0\le a<m,\ 0\le b\le n\), and columns are indexed \((2c,2d+1)\), \(0\le c\le m,\ 0\le d<n\). The row and column sizes are \(m(n+1)\) and \(n(m+1)\).

In fact assign edge magnitudes \(s,t\ge0\), not both zero, to positive and negative diagonal slopes respectively. The Kasteleyn matrix uses weights \(s,\mathrm{i}t\). Put \(L=s^2+t^2\), \(\nu=2st/L\), \(h=n-m\), and
\[
w_{m,\nu}(\theta)=
\sum_{j=0}^{\lfloor m/2\rfloor}\binom{m+1}{2j+1}\nu^{2j}\sin^{2j}\theta .
\]
For a real symbol \(w\), let \(D_h(w)=\det([\widehat w(i-j)]_{0\le i,j<h})\), with Fourier coefficient convention \(\widehat w(k)=(2\pi)^{-1}\int_0^{2\pi}w(\theta)e^{-\mathrm{i}k\theta}\,d\theta\). Then
\[
\boxed{\det(KK^*)=L^{m(n+1)}\,D_{n-m}(w_{m,\nu}).}
\tag{3}
\]
In particular at \(m=n\) it gives the square of the old Aztec diamond weighted count. The Toeplitz entries in (3) are explicit finite sums of binomial coefficients times powers; Section 3 reduces the determinant further to two matrices of size \(\lfloor m/2\rfloor\), independent of \(n\).

### 2.1 Coordinate change and incidence chains

Use ordinary coefficient inner products on homogeneous binary polynomials, initially in variables \(z_0,z_1\). Encode a row slice \(b\) by a polynomial \(P_b\) of degree \(m-1\), with coefficient \(a\) multiplying \(z_1^a z_0^{m-1-a}\). Then \(T=K^*\) sends the row slices to the degree-\(m\) column slices
\[
(TP)_d=X P_d+Y P_{d+1}\quad(0\le d<n),\qquad
X=s z_1-\mathrm{i}t z_0,\quad Y=s z_0-\mathrm{i}t z_1.
\tag{4}
\]
For example, the rows with \(b=d\) have \(\Delta v>0\) on these two edges, receiving adjoint weights \(-\mathrm{i}t\) at \(c=a\) and \(s\) at \(c=a+1\), which is precisely multiplication by \(X\).

Let \(M_k\) send coefficients in monomials \(X^aY^{k-a}\) to coefficients in the ordinary \(z\)-monomials. The degree-one determinant is \(L\); the determinant of its degree-\(k\) symmetric power is \(L^{k(k+1)/2}\) (multiply the eigenvalues after triangularizing the two-dimensional map). Thus
\[
T=Q T_0 R,\qquad Q=I_n\otimes M_m,\quad R=I_{n+1}\otimes M_{m-1}^{-1},
\]
where \(T_0\) is (4) in monomial coordinates for \(X,Y\). Its column \((a,b)\) uses row \((a+1,b)\), where \(b<n\), and row \((a,b-1)\), where \(b>0\). Decompose by the invariant \(q=c-d=a+1-b\) on the rows \((c,d)\). This yields adjacent-sum path chains. There are exactly \(h=n-m\) chains with all \(c=0,\ldots,m\) present, namely \(m-n+1\le q\le0\). Their \(m+1\) rows are joined by \(m\) columns, so each has Gram determinant \(m+1\), the determinant of the path tridiagonal matrix with diagonal \(2\) and adjacent entries \(1\). Every other chain is truncated at exactly one end and has a unit endpoint column there, so is square and has determinant of modulus one by successive removal at that end. This also covers \(h=0\). Consequently \(T_0\) has full column rank and
\[
\det(T_0^*T_0)=(m+1)^h.
\]
Let \(V\) have columns \(v_q\) for the full chains, with \((v_q)_{c,d}=(-1)^c\) on its chain and \(0\) elsewhere. They form an orthogonal basis of \(\ker T_0^*\) with \(V^*V=(m+1)I_h\).

An elementary complementary principal-minor identity now gives
\[
\det(T^*T)=|\det Q|^2|\det R|^2
  \det\!\left(V^*(Q^*Q)^{-1}V\right).
\tag{5}
\]
Indeed, choose a unitary basis starting with an orthonormal basis of \({\rm im}\,T_0\) and ending with \(V/\sqrt{m+1}\). The compression of \(Q^*Q\) to \({\rm im}\,T_0\) has determinant \(|\det Q|^2\) times the determinant of the complementary compression of its inverse, by the Schur-complement formula. Multiplication by \(T_0\) contributes \(\det(T_0^*T_0)\), exactly canceling the factors from normalizing \(V\); the right factor \(R\) contributes its squared determinant. The scalar in (5) is \(L^{m(2n-m+1)}\).

### 2.2 The complementary symbol

Put \(B=(M_m^*M_m)^{-1}\). Up to conjugation by the diagonal signs \((-1)^q\) on the \(h\) chains, the compression in (5) is Toeplitz: entry \(q,q'\) is \(\sum_c B_{c,c+q'-q}\), summed over the valid indices \(0,\ldots,m\). To see the absence of endpoint effects, the two full chains have \(d=c-q=c+q'-q-q'\); every valid pair of indices \((c,c+q'-q)\) occurs at a slice \(0\le d<n\) precisely because both chains are full.

With \(u(\theta)=(e^{\mathrm{i}a\theta})_{a=0}^m\) the associated symbol is \(u(\theta)^*B u(\theta)=\|M_m^{-*}u(\theta)\|^2\), with an immaterial sign or transpose of the frequency convention. The conjugate-evaluation vector in \(X,Y\) at \((e^{-\mathrm{i}\theta},1)\) is precisely \(u(\theta)\); transforming evaluation back to \(z\) gives the evaluation vector at
\[
z_0=(sY+\mathrm{i}tX)/L,\qquad z_1=(sX+\mathrm{i}tY)/L.
\]
The squared moduli of these coordinates are \((1\pm\nu\sin\theta)/L\), in one order. Hence the symbol is
\[
L^{-m}\sum_{a=0}^m(1+\nu\sin\theta)^a(1-\nu\sin\theta)^{m-a}
=L^{-m}w_{m,\nu}(\theta).
\]
The last equality follows by subtracting the \((m+1)\)-st powers and expanding (with continuity when \(\nu\sin\theta=0\)). The \(h\) factors \(L^{-m}\) cancel the excess power in (5), proving (3).

## 3. Closed finite formula of width independent of the longer side

The following is optional computationally but shows that the Toeplitz determinant in (3) is a direct analytic evaluation of the old Gram determinant, not just another determinant of comparable size. Assume \(\nu>0\) (for \(\nu=0\), \(w_{m,0}=m+1\)). Let \(r=\lfloor m/2\rfloor\), and, for \(1\le j\le r\), set
\[
u_j=\nu\cot\frac{\pi j}{m+1},\qquad b_j=\sqrt{1+u_j^2},\qquad
\rho_j=\frac{b_j-1}{b_j+1},\qquad
C=(m+1)\prod_{j=1}^r\frac{(b_j+1)^2}{4}.
\]
The \(\rho_j\) are distinct and in \((0,1)\). The roots in \(y\) of
\(\big[(1+y)^{m+1}-(1-y)^{m+1}\big]/(2y)\)
are \(\pm\mathrm{i}\tan(\pi j/(m+1))\), \(1\le j\le r\): take the nontrivial \((m+1)\)-st roots of unity in the ratio \((1+y)/(1-y)\), with the root \(-1\) corresponding to no finite \(y\). Comparing the constant \(m+1\) gives
\[
w_{m,\nu}(\theta)=(m+1)\prod_{j=1}^r(1+u_j^2\sin^2\theta)
=C\prod_{j=1}^r(1-\rho_j e^{2\mathrm{i}\theta})(1-\rho_j e^{-2\mathrm{i}\theta}).
\]
Thus (3) uses only Fourier modes of even order. Put \(\ell=\lfloor h/2\rfloor\), \(\ell'=\lceil h/2\rceil\). Splitting the even and odd Toeplitz indices gives
\[
D_h(w_{m,\nu})=C^h E_\ell E_{\ell'},\qquad
E_b=\frac{\det\left[\dfrac{1-(\rho_i\rho_j)^{b+r}}{1-\rho_i\rho_j}\right]_{i,j=1}^r}
{\prod_{i<j}(\rho_i-\rho_j)^2}.
\tag{6}
\]
For \(r=0\) set \(E_b=1\), and (6) also has \(E_0=1\).

For verification of (6), the size-\(b\) Toeplitz determinant with symbol \(\prod_j(1-\rho_j z)(1-\rho_j z^{-1})\) is the Gram determinant of the band matrix \([(-1)^{k-i}e_{k-i}(\rho)]_{0\le i<b,\ 0\le k<b+r}\), where \(e_j\) is elementary symmetric and zero outside \(0,\ldots,r\). Cauchy–Binet and the dual Jacobi–Trudi formula identify it with \(\sum_{\lambda\subset (b^r)}s_\lambda(\rho)^2\): choosing columns \(k_1<\cdots<k_b\) gives conjugate partition \(\lambda'_i=k_{b+1-i}-(b-i)\) after reversing indices and transposing. Applying the Schur alternant to this sum and applying Cauchy–Binet again gives the numerator in (6), since the distinct alternant exponents are all size-\(r\) subsets of \(\{0,\ldots,b+r-1\}\). The denominator is the squared Vandermonde. This yields a closed finite formula with two small determinants, including all unweighted dimensions.

**Arithmetic cross-check.** The accompanying [standalone replay](propp-aztec-fool-gram-determinants-replay.js) compares exact integer Bareiss determinants obtained directly from the two parity graphs with (3) at 204 rectangles (four weight pairs), and verifies the squares of all eight printed fool's-diamond entries. The proof above does not depend on this check.