# Propp's Problem 26: an imbalance-size formula for every honeycomb hexagon

[Propp, Enumeration of Matchings (1999), Problem 26, p. 282](https://faculty.uml.edu/jpropp/matchings.pdf#page=28) asks for \(\det(KK^*)\) for the \(a,b,c,d,e,f\) honeycomb hexagon. The formula below applies to all positive equiangular lattice hexagons in the problem. It is an explicit factorial prefactor times the determinant of a matrix of order **exactly the color imbalance** \(\delta=|a-d|\), with entries given by finite binomial sums. Thus it reduces the requested fixed imbalance-one family to a scalar finite sum, and specializes to the known squared MacMahon count in the balanced case. It applies also with positive weights in the three honeycomb edge directions.

**Priority.** The monomial labeling of the bipartite graph is the familiar [Cook–Nagel, Signed Lozenge Tilings, §2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i1p9/pdf/#page=4). The unimodular compression of multiplication by \(x+y+z\) to a rectangular Carlitz binomial matrix was established in [Chen–Guo–Jin–Liu, Theorem 1.1(i) and §2](https://arxiv.org/pdf/1008.1426#page=4), extending the balanced Carlitz reduction discussed by Propp and attributed by him to Kuperberg. Smith equivalence itself does **not** preserve the rectangular Gram determinant. The new step tracks the inverse Gram form of the elimination on an explicit \( \delta\)-dimensional complementary kernel; it yields the needed Euclidean determinant rather than Smith data or counts with a prescribed set of boundary defects. The original source and [author's 2015 update](https://faculty.uml.edu/jpropp/eom.pdf#page=38) list the example \(3,4,3,4,3,4\) but not a general evaluation. Targeted searches did not locate the imbalance-size Gram formula.

## 1. Explicit formula

Rotate the cyclic sequence of side lengths, if necessary, so \(a\ge d\). Define
\[
N=a+b+f,\qquad \alpha=N-d,\quad \beta=N-f,\quad \gamma=N-b,\qquad
\delta=e-b=a-d.
\]
Use rows and columns indexed from zero. For \(0\le i<e\), put \(x_i=f+i\), and define the \(e\times e\) matrix
\[
M_{ij}=\sum_{\ell=0}^{\gamma-1}
 \ \sum_{k=\max(0,f-\ell)}^{\min(\alpha-1,N-1-\ell)}
 \binom{\ell}{x_i-k}\binom{\ell}{x_j-k}.
\tag{1}
\]
A binomial is zero outside its usual range. Let \(Z\) be the \(e\times\delta\) matrix with the lower \(\delta\times\delta\) block equal to the identity, and upper block given by
\[
Z_{i,t}=-\frac{\omega_{b+t}}{\omega_i}\,
 \prod_{\substack{0\le k<b\\ k\ne i}}\frac{b+t-k}{i-k}
\quad (0\le i<b,\ 0\le t<\delta),\qquad
\omega_i=\frac{\gamma!}{x_i!(N-1-x_i)!}.
\tag{2}
\]
Then the unweighted answer is
\[
\boxed{\displaystyle
\det(KK^*)=\left[
\prod_{j=0}^{b-1}\frac{(\gamma+j)!\,j!}{(f+j)!\,(\gamma-f+j)!}
\right]^2 \det(Z^T M Z).}
\tag{3}
\]
For \(\delta=0\) the last determinant is one. For \(\delta=1\) it is the explicit finite sum \(Z_{\bullet,0}^T M Z_{\bullet,0}\), with no unevaluated determinant. The matrix is positive definite in all cases with \(\delta>0\).

## 2. Honeycomb coordinates and the row elimination

Represent the triangular lattice in the plane \(x+y+z=N\), with coordinate-line edges and with a step changing two coordinates by \(1\) and \(-1\) given unit length. The region is the section of \([0,\alpha]\times[0,\beta]\times[0,\gamma]\) by this plane. Its successive supporting faces can be taken as \(x=0,z=\gamma,y=0,x=\alpha,z=0,y=\beta\), so the side lengths are
\[
(\beta+\gamma-N,\ N-\gamma,\ \alpha+\gamma-N,\ N-\alpha,\ \alpha+\beta-N,\ N-\beta).
\]
The usual closure equations for an equiangular lattice hexagon are \(a+b+f=c+b+d=e+d+f\), giving exactly the parameters above. Positivity of its six sides gives \(\max(\alpha,\beta,\gamma)<N<\min(\alpha+\beta,\alpha+\gamma,\beta+\gamma)\). Centers of the two triangular cell orientations in this plane have coordinate fractional parts all \(1/3\), or all \(2/3\). Their integer parts have total degree \(N-1\), or \(N-2\), respectively. The coordinate bounds on their integer parts are exactly those of monomials in \(A=\mathbb R[x,y,z]/(x^\alpha,y^\beta,z^\gamma)\). Across a common edge one integer part increases by one from the lower total degree to the higher one. Thus \(K^*\), with the monomial coefficient inner products, is
\[
T:A_{N-2}\longrightarrow A_{N-1},\qquad P\longmapsto(x+y+z)P.
\]
The all-positive signing is the Kasteleyn–Percus choice already specified by Propp: all bounded faces of the simply connected dual graph are hexagons. Below, the difference of the column and row dimensions is seen directly to be \(\delta\), so the chosen orientation really does use the smaller class for the rows of \(K\).

Write \(S=\mathbb R[x,y]/(x^\alpha,y^\beta)\), \(L=x+y\), \(k=N-2\), and \(C=\gamma-1\). The source is expressed by slices \(P_\ell\in S_{k-\ell}\), \(0\le\ell\le C\). The outputs are \(Y_0=LP_0\) and \(Y_\ell=LP_\ell+P_{\ell-1}\) for \(1\le\ell\le C\). Replace the input coordinates by \((Y_1,\ldots,Y_C,P_C)\), a triangular block transformation with identities on the diagonal, because \(P_{\ell-1}\) has the degree of \(Y_\ell\). Then replace the last output slice by
\[
Y_0+\sum_{\ell=1}^C(-1)^\ell L^\ell Y_\ell=(-1)^C L^{C+1}P_C.
\tag{4}
\]
The output transform also has determinant of modulus one. In these input and output coordinates \(T_0\) is the identity on the intermediate slices and \((-1)^C B\) on the final slice. Here \(B:S_{b-1}\to S_{N-1}\) multiplies by \(L^\gamma\). The source has \(b\) monomials with \(x\)-exponent \(0,\ldots,b-1\); the target has \(e\) monomials with \(x\)-exponent \(f,\ldots,f+e-1=\alpha-1\). The rectangular entries of \(B\) are \(\binom{\gamma}{x_i-j}\). In particular \(\dim A_{N-1}-\dim A_{N-2}=e-b=\delta\).

For clarity about the Gram effect, let \(T=Q T_0 R\) be the factorization back to original coordinates, with \(|\det Q|=|\det R|=1\). The complementary principal-minor identity used below is: for any full-column-rank \(T_0\) and any basis \(U\) of \(\ker T_0^T\),
\[
\det(T^T T)
=\det(T_0^TT_0)\frac{\det\!\left(U^T(Q^TQ)^{-1}U\right)}{\det(U^TU)}.
\tag{5}
\]
To see this, choose orthonormal bases for the column space and its orthogonal complement. The determinant of the compression of \(Q^TQ\) to the column space is the determinant of \(Q^TQ\) times the determinant of the inverse compressed to the complement, by the Schur-complement formula. Normalizing the complementary basis gives the displayed denominator. The two unit determinants have canceled.

In (4) the last block row of \(Q^{-1}\) is \(((-1)^\ell L^\ell)_{1\le \ell\le C},I\) on the original output slices. Therefore the last block of \((Q^TQ)^{-1}=Q^{-1}(Q^{-1})^T\) is \(\sum_{\ell=0}^C L^\ell (L^\ell)^T\), acting on \(S_{N-1}\) and using the monomial basis on every lower slice \(S_{N-1-\ell}\). Its entries are exactly (1). In particular, \(M\ge I\).

## 3. Carlitz column space, explicit kernel, and factorial prefactor

Factor
\[
B_{ij}=\omega_i P_j(x_i),\qquad
P_j(x)=(x)_{\underline j}(\gamma+b-1-x)_{\underline{b-1-j}}
\]
with falling factorial convention. For all \(0\le j<b\), this follows by canceling factorials and also covers vanished binomials by zeros in the falling factorials. The \(P_j\) form a basis for degree at most \(b-1\): evaluation at \(x=0,\ldots,b-1\) gives a lower triangular matrix with diagonal \(j!(\gamma+b-1-j)!/\gamma!\). In particular \(B_0\), the first \(b\) rows of \(B\), is invertible. Evaluation of any polynomial of degree \(<b\) at \(x_{b+t}\) by interpolation at \(x_0,\ldots,x_{b-1}\) shows that the matrix (2) is a basis for \(\ker B^T\). If \(B_1\) denotes the other rows, its upper block is equivalently \(-D^T\), where \(D=B_1B_0^{-1}\), and its lower block is \(I_\delta\).

Since the evaluation points \(x_i=f+i\) for \(0\le i<b\) have exactly the same Vandermonde determinant as \(0,\ldots,b-1\), the determinant of \([P_j(x_i)]_{i,j<b}\) is the product of those triangular diagonal entries. Restoring \(\omega_i\) gives the product for \(\det B_0\) in (3). Finally the nonidentity block of \(T_0^TT_0\) is \(B^TB=B_0^T(I+D^TD)B_0\), while \(Z^TZ=I+DD^T\). Their extra determinants are equal by the rectangular determinant identity. Extend \(Z\) by zeros across the intermediate slices to obtain the complement basis in (5). Substitution into (5) cancels the extra determinants and gives (3).

For the weighted variant, assign magnitudes \(s,t,u>0\) to the \(x,y,z\) edge directions. Factor out \(u\) from \(T\), and in the remaining elimination use \(L=(s/u)x+(t/u)y\). Equations (1)–(3) remain valid with the following explicit modifications. Put \(A_1=s/u,\ A_2=t/u\); replace each binomial \(\binom{\ell}{x_i-k}\) in (1) by \(\binom{\ell}{x_i-k}A_1^{x_i-k}A_2^{\ell-x_i+k}\), each \(\omega_i\) in (2) by \(\omega_i A_1^{x_i} A_2^{\gamma-x_i}\), and multiply the product inside square brackets in (3) by \(A_1^{bf}A_2^{b(\gamma-f)}\). These identities follow by row and column scaling of \(B\). Finally multiply the right side by \(u^{2\dim A_{N-2}}\), undoing the global factor. No new elimination or rank hypothesis is required.

**Check.** The accompanying [exact replay](propp-honeycomb-gram-determinants-replay.js) compares direct honeycomb Gram determinants with the compressed formula (using the equivalent finite-difference kernel basis) and with a bordered determinant, across 256 hexagons. The rotation \((4,3,4,3,4,3)\) of Propp's example has \(\alpha=\beta=\gamma=7,N=10\) and determinant \(813189888=2^8 3^3 7^6\), exactly as printed.