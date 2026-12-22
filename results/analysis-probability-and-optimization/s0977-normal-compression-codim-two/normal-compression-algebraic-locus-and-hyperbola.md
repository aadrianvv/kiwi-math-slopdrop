# Algebraic restrictions on normal compressions and an exact hyperbolic codimension-two test

Research draft, 17 December 2026. Targeted internal proof and literature audit completed 22 December 2026; see S0977 in the review ledger for independent overlap and chronology. No external refereeing. In this note an \(n\)-by-\(n\) normal matrix is the source and its \((n-r)\)-dimensional orthogonal compression is the target, also assumed normal. We identify \(\mathbb C\) with \(\mathbb R^2\). Eigenvalue multisets include multiplicities.

**Theorem A (arbitrary codimension).** Delete the source and target copies belonging to their largest common reducing subspace contained in the compression space. All remaining eigenvalues, on both sides, lie on a real plane algebraic curve of degree \(r\) whose homogeneous leading part is a product of \(r\) nonzero real linear forms. At each remaining eigenvalue the curve polynomial vanishes with order at least the maximum of its two remaining spectral multiplicities. In particular, if the target and a simple source have disjoint spectra, and the \(n\) source points are generic, then \(n\le r(r+3)/2\). Thus generic sources cannot have normal compressions of fixed codimension with completely changed spectra for large \(n\).

**Theorem B (full exact criterion on a hyperbola).** Suppose both prescribed spectral multisets lie on a common nondegenerate real affine hyperbola. Take any real invertible affine coordinates in which its equation is \(xy=\gamma\ne0\). For a codimension-two compression, put
\[
P(z)=\prod_{i=1}^n(z-x_i),\qquad Q(z)=\prod_{j=1}^{n-2}(z-s_j),
\]
where \(x_i,s_j\) are the \(x\)-coordinates of the source and target. A normal compression exists if and only if either the target is a submultiset of the source, or
\[
\beta=-P(0)/Q(0)>0,\qquad R(z)=\frac{P(z)+\beta Q(z)}{z}
\tag{1}
\]
has all real roots, weakly interlaced by the roots of \(Q\). Here weak interlacing means \(r_i\le s_i\le r_{i+1}\) in increasing order. In particular, if the source has at least five distinct points on this hyperbola and the two spectra are disjoint, it is not necessary to assume the target lies on it: Theorem A forces that conclusion.

## 1. A common algebraic locus

Write the source as \(X+iY\), where \(X,Y\) are commuting Hermitian matrices. With respect to the compression space \(H\) and its orthogonal complement of dimension \(r\), write
\[
X=\begin{pmatrix}S&C\\ C^*&X_0\end{pmatrix},\qquad
Y=\begin{pmatrix}T&D\\ D^*&Y_0\end{pmatrix}.
\]
Target normality says \([S,T]=0\). The upper-left block of \([X,Y]=0\) then gives \(CD^*=DC^*\). Thus \((C+iD)(C+iD)^*=(C-iD)(C-iD)^*\). Matrices with equal left Grams are related by a unitary on the right (e.g. extend the isometry from the ranges of their adjoints), so \(C+iD=(C-iD)U\) with \(U\) unitary of size \(r\). A basis change in the complement diagonalizes \(U\) with entries \(e^{2i\theta_j}\). By writing out the two sums and absorbing \(e^{i\theta_j}\) in the columns, one obtains
\[
C=VF,\quad D=VG,\qquad
F=\operatorname{diag}(\cos\theta_j),\quad G=\operatorname{diag}(\sin\theta_j).
\]
There is no rank assumption on \(V\). In particular \(C^*=FV^*,D^*=GV^*\). Define the \(r\)-by-\(r\) pencil
\[
M(x,y)=xG-yF+FY_0-GX_0.
\tag{2}
\]
Its determinant has degree exactly \(r\), with real nonzero leading part \(\prod_j(x\sin\theta_j-y\cos\theta_j)\).

The largest common reducing subspace in \(H\) is the sum, over joint eigenspaces of \(S,T\), of all vectors killed by \(C^*,D^*\). Each such vector is also an eigenvector of \(X,Y\) with the same two coordinates. Remove these vectors on both source and target, retaining the same complement; after removal none of these joint eigenvectors is nonzero. If \(Su=xu,Tu=yu\), the upper-right commutator block, multiplied by \(u^*\), gives \(u^*VM(x,y)=0\). The map \(u\mapsto V^*u\) is injective on the joint eigenspace, since its kernel would be killed by \(C^*,D^*\). If \((u,z)\) is a joint eigenvector of \(X,Y\), multiply the lower \(Y\) equation by \(F\), the lower \(X\) equation by \(G\), subtract, and use \(FG=GF\) to get \(M(x,y)z=0\). The map \((u,z)\mapsto z\) is injective on the joint eigenspace, since a vector with \(z=0\) would be an already removed joint eigenvector in \(H\). Both force the claimed zeros. If \(M(x,y)\) has nullity at least \(m\), fixed invertible row operations give \(m\) rows zero at this point; multilinearity shows at least order \(m\) vanishing. Take the real part of the polynomial coefficients of \(\det M\), which preserves all such vanishing and the nonzero leading form.

For the generic consequence, the space of real polynomials of total degree at most \(r\) has dimension \(D=\binom{r+2}{2}\). Evaluation at \(D\) generic points has full rank: the determinant is not the zero polynomial, as seen from the triangular grid \((i,j)\) with integers \(i,j\ge0,\ i+j\le r\). A polynomial vanishing there is successively divisible by \(y,y-1,\dots,y-r\), by restricting to each grid row after the previous factors. Generic source \(n\ge D\) with disjoint spectra is therefore impossible. More generally for a generic simple source at least \(\max(0,n-D+1)\) of its eigenvalues must occur in the reducing part of any codimension-\(r\) normal compression, taking all the finitely many \(D\)-point subsets.

For the last assertion of Theorem B, take \(r=2\), no deletions, and restrict the resulting degree-two polynomial to \((x,\gamma/x)\). Multiplying by \(x^2\) gives a polynomial of degree at most four, which vanishes at the five distinct source coordinates. Thus it is identically zero, and comparing the five Laurent coefficients shows the original polynomial is a nonzero scalar times \(xy-\gamma\). All target points must lie on the same hyperbola. The same restriction to a degree-two irreducible ellipse, or ordinary Bézout over the complexification, shows that five distinct points on an ellipse cannot all lie in the nonreducing part of a codimension-two compression: the leading part of an ellipse equation does not split over \(\mathbb R\).

## 2. Exact hyperbolic spectral test

An invertible real affine change of the two coordinates replaces \(X,Y\) by real linear combinations plus constants of \(X,Y\). It preserves normality, isometric compression, and the joint eigenvalue labels. On \(xy=\gamma\ne0\) we can therefore write \(Y=\gamma X^{-1}\); for the distinguished target, \(T=\gamma S^{-1}\). If \(C=0\), the compression space reduces \(X\) and hence \(Y\); if \(D=0\), it reduces \(Y\) and hence \(X\). This is the submultiset alternative. Otherwise the upper-left block of \(XY=\gamma I\) gives \(CD^*=0\). Since the complement has dimension two, the two nonzero row spaces are one-dimensional and orthogonal. A complement basis puts \(C=[v,0]\), \(D=[0,w]\). The second column of the upper-right block of \(YX=\gamma I\) gives \(w(X_0)_{22}=0\), so \((X_0)_{22}=0\). Write
\[
X=\begin{pmatrix}
S&v&0\\
v^*&a&b\\
0&\bar b&0
\end{pmatrix},\quad
H_1=\begin{pmatrix}S&v\\v^*&a\end{pmatrix}.
\tag{3}
\]
Invertibility forces \(b\ne0\). With \(R=\det(zI-H_1)\), expansion along the last row/column gives \(P=zR-|b|^2Q\). Comparing at zero yields (1); Cauchy interlacing gives the stated order. No simplicity assumption is used.

Conversely, (1) and interlacing give a Hermitian \(H_1\) with upper-left \(S=\operatorname{diag}(s_j)\) and characteristic polynomial \(R\) by the Fan–Pall Hermitian embedding theorem. Add the last row and column in (3) with \(b=\sqrt\beta\), giving characteristic polynomial \(P\). In solving \(X(u,\alpha,\xi)=(f,0,0)\), the last row forces \(\alpha=0\) and the first block gives \(u=S^{-1}f\). Thus the compression of \(Y=\gamma X^{-1}\) is \(\gamma S^{-1}\); the source \(X+iY\) has the prescribed spectrum and the target is normal with the prescribed labels. This works with repeated values and with overlaps. The submultiset alternative is separately realized by diagonal reduction.

This cannot be built by successive codimension-one Fan–Pall compressions: take \(S\) diagonal with any \(k\ge3\) distinct nonzero reals, \(v\) with all coordinates nonzero, \(a=0,\ b=1,\ \gamma=1\). The roots of \(P\) are nonzero, none equals any \(s_j\) (since \(P(s_j)=s_jR(s_j)\ne0\) by the one-row determinant), and all are simple. Indeed an eigenvector at such a root is determined by its coordinate at position \(k+1\) using the first and last block equations. Hence the two spectra are disjoint and all \(2k+2\) points are distinct on \(xy=1\). A first nontrivial codimension-one normal compression can change at most two source eigenvalues, since each line has at most two source points and Fan–Pall places its changed eigenvalues on one line. For a sequence of two such compressions, after the first at least \(n-2\) unchanged source points remain on the hyperbola; the second axiom can change at most two of those source points. At least \(n-4>0\) initial source points would survive, contrary to disjointness. In particular no one-line or two-line block decomposition obtains this case.

## 3. Exact target, scope, and sources

- Ky Fan and Gordon Pall, [*Imbedding conditions for Hermitian and normal matrices*](https://doi.org/10.4153/CJM-1957-036-1), 1957, Theorem 1 (Hermitian any codimension), Theorem 2 (normal codimension one). Theorem A recovers their collinearity necessity after removing common reducing summands, not by pretending real and imaginary interlacing separately is sufficient.
- Audenaert–Kittaneh, [*Problems and conjectures in matrix and operator inequalities*](https://www.impan.pl/shop/publication/transaction/download/product/111309), 2017, §10 Problem 8 explicitly asks for necessary and sufficient spectral conditions for a normal compression of a normal matrix. The corresponding general embedding question goes back to Fan–Pall, as explicitly described in §1 of Queiró–Duarte.
- Queiró–Duarte, [*Imbedding conditions for normal matrices*](https://www.mat.uc.pt/preprints/ps/p0832.pdf), Linear Algebra Appl. 430 (2009), §§4–5: linear-order interlacing is necessary; §5 asks how to complete the general spectral classification and gives a codimension-two sector condition. Their Fan–Pall square example demonstrates that successive codimension-one normal embeddings do not cover codimension two.
- Holbrook–Mudalige–Pereira, [*Normal matrix compressions*](https://files.ele-math.com/articles/oam-07-47.pdf), Operators and Matrices 7 (2013), §§3–5: projected interlacing conditions, scalar compression classes, and counterexamples to sufficiency for general 2-by-2 target in a 4-by-4 source. Theorem B imposes an explicit common-hyperbola hypothesis, not a claim of general codimension-two sufficiency.
- Katsouleas–Maroulas, [*Block imbedding and interlacing results for normal matrices*](https://emis.de/ft/34573), ELA 31 (2016), §2 Theorem 2.4 concerns restricted block embeddings and spectra allocated to interlacing line segments. Different from the algebraic locus and nondegenerate hyperbola criterion here. Their §3 treats angular interlacing and numerical regions for general imbeddings. Malamud, [*Inverse spectral problem for normal matrices and the Gauss–Lucas theorem*](https://arxiv.org/abs/math/0304158), concerns majorization and spectra of all principal deletions, not these low-codimension criteria.

Ikramov–Elsner, [*On normal matrices with normal principal submatrices*](https://www.mathnet.ru/eng/znsl1712), original 1995 and [English translation 1998](https://doi.org/10.1007/BF02355370), §§4–6, contain the key earlier normal-augmentation mechanism. Lemma 2 identifies the off-diagonal blocks up to a unitary, and formulas (4.17), (4.23)–(4.25) yield a quadratic restriction on the active target spectrum for two-dimensional augmentation. We do not claim the equal-Gram reduction or the first determinant obstruction. The additional conclusions here are the shared polynomial locus for both labeled spectra with multiplicities and the exact necessary-and-sufficient spectral hyperbola test. No sufficiency claimed for \(r\ge3\), and no complete classification beyond the stated hyperbola slice in this note.

Katsouleas, [*Spectrum analysis in the imbedding of normal matrices*](https://www.openarchives.gr/aggregator-openarchives/edm/phdtheses/000040-10442_27725/view), doctoral thesis, §3.4, studies compatibility of two real-coordinate Hermitian embeddings, convex-weight necessities, and a 4-to-2 incompatibility example. This is a close spectral predecessor, not an exact characterization by a common affine locus and the hyperbolic or crossed-axis residue conditions.

## Independent overlap and scope (22 December 2026)

Scott Schubr, [An inertia criterion for normal compressions of codimension two](https://research.luminaryoddities.org/normal-compressions-codimension-two-inertia/v/1), DOI [10.5281/zenodo.25463378](https://doi.org/10.5281/zenodo.25463378), publicly released 20 December 2026, independently gives a generic interpolation-weight inertia criterion with cubic arithmetic complexity and an existential weight criterion without general position. The original versions of the three manuscripts in this package were committed on 17 December 2026 (48ec0c5, 8b719ec, 7990aae). We claim no first public priority. The geometric line/hyperbola/coupled-axis classification, real-isometry realization and arbitrary-codimension shared algebraic locus with multiplicities are the distinct contributions here. General higher-codimension sufficiency remains open.
