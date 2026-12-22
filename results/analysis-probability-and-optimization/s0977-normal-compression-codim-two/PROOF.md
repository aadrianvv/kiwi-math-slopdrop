# Complete spectral test for normal compressions of codimension two

Research draft, 17 December 2026. Targeted internal mathematical and literature audit completed 22 December 2026; see S0977 in the review ledger for independent overlap and chronology. No external refereeing. Companion: *Algebraic restrictions on normal compressions and an exact hyperbolic codimension-two test*. We solve the first codimension beyond Fan–Pall for arbitrary finite normal source and target spectra, including repeated and shared values. Audenaert–Kittaneh [2017 §10 Problem 8](https://www.impan.pl/shop/publication/transaction/download/product/111309) asks the spectral conditions for arbitrary codimension; the higher-codimension sufficiency problem is not answered here.

Throughout, multisets include multiplicity and preserving labels means preserving the whole complex number, not merely the two unordered marginal spectra. A Hermitian interlacing test for a source sequence \(a_1\le\cdots\le a_N\) and target \(b_1\le\cdots\le b_K\) with \(r=N-K\ge0\) means \(a_j\le b_j\le a_{j+r}\) for every \(j\).

## 1. Four spectral tests

Let \(L\) and \(M\) be the source and target multisets in \(\mathbb R^2\), of sizes \(n\) and \(n-2\). First one can delete any common submultiset, removing each chosen copy on each side. It costs no change in codimension. If the remaining target is empty, the test succeeds. Otherwise, on the remaining \(L,M\), the following are necessary and sufficient in the sense that one is required to succeed for at least one allowed deletion.

1. **Line blocks.** Allocate every point on each side to at most two affine lines, counting each occurrence once (a point at an intersection may be allocated to either). On each line the reals in any affine coordinate along it pass the Hermitian interlacing test, with its source count at least its target count. This also covers a single line. Lines need not be parallel.
2. **Nondegenerate hyperbola.** In an invertible real affine coordinate system all the points satisfy \(xy=\gamma\ne0\). Write \(P(z)=\prod_{(x,y)\in L}(z-x)\), \(Q(z)=\prod_{(s,t)\in M}(z-s)\). Require \(\beta=-P(0)/Q(0)>0\) and \((P+\beta Q)/z\) real-rooted with roots weakly interlaced by those of \(Q\). (The submultiset alternative of Theorem B in the companion is already supplied by the deletion option.)
3. **Crossed axes, coupled alternative.** In an invertible real affine coordinate system all points satisfy \(xy=0\). The following rational test must pass for at least one orientation of its axes (interchanging \(x,y\) is allowed). Define
\[
 P_X(z)=\prod_{(x,y)\in L}(z-x),\quad Q_X(z)=\prod_{(s,t)\in M}(z-s),
\]
and \(P_Y,Q_Y\) analogously using the second coordinates. There must exist \(\beta>0\) and real \(a,f\) such that the following identities of rational functions hold:
\[
 \frac{P_X(z)+\beta Q_X(z)}{zQ_X(z)}
     =z-a-\sum_s\frac{U_s}{z-s},
 \qquad
 \frac{P_Y(z)}{zQ_Y(z)}
     =z-f-\sum_t\frac{W_t}{z-t}.
\tag{1}
\]
The sums are over the distinct target first and second coordinates, respectively. All \(U_s,W_t\) must be nonnegative. Set a missing index-zero coefficient equal to zero. The remaining conditions are
\[
 W_0=0,\qquad f=\sum_{t\ne0}\frac{W_t}{t},\qquad
 U_0\ge\beta\sum_{t\ne0}\frac{W_t}{t^2},
\tag{2}
\]
with equality in the last condition if \((0,0)\notin M\).

The trivial deleted case is the fourth possibility if counted separately. No unlisted matrix variables are implicit in these tests. For fixed affine coordinates the coupled test is a finite collection of affine equalities and inequalities in \(\beta>0\): the second rational function and its residues are fixed, the first changes only by \(\beta/z\), and any absent/higher-order pole is tested by exact cancellation. Weak Hermitian interlacing in the hyperbola test also has an equivalent arrowhead rational-residue test, just as in (1). The affine systems can be kept as a search over real plane coordinates, or tested by real algebraic feasibility in a number of continuous variables bounded independently of \(n\). For each possible common deletion, fix the diagonal points' multiplicity patterns by a finite scan over equality patterns of transformed coordinates and clear the nonzero denominators in the rational tests. The classification, not generic unitary-matrix quantifier elimination, is the content here.

## 2. Necessity: two complement directions

Use the companion's notation \(X=\left[\begin{smallmatrix}S&C\\C^*&X_0\end{smallmatrix}\right]\), \(Y=\left[\begin{smallmatrix}T&D\\D^*&Y_0\end{smallmatrix}\right]\), with \(X,Y\) and \(S,T\) commuting Hermitian pairs, now with a two-dimensional complement. Remove every joint eigenvector in the compression space whose \(C^*,D^*\) vanish, equivalently the largest common reducing part contained there. These removals use common multiset copies. If the target becomes empty, stop. Otherwise, after choosing the complement basis, the column pairs of \(C,D\) have the form \(C_j=v_j\cos\theta_j,D_j=v_j\sin\theta_j\), as proved from the equal left Grams of \(C\pm iD\).

If the active (nonzero \(v_j\)) directions are parallel, take a real invertible linear transform making \(D=0\). Then \(Y=T\oplus Y_0\). Every \(Y\)-eigenspace decomposes into its intersections with the compression space and the complement. Since \(X\) commutes with \(Y\), on each such eigenspace the compression is ordinary Hermitian. Only the at most two levels arising from \(Y_0\) can have nonzero codimension; all other levels were reducing and removed. This is the line-block test by Fan–Pall.

Otherwise both \(v_j\) are nonzero and the two column directions are linearly independent over \(\mathbb R\). A real invertible linear transformation sends them to the two coordinate axes, absorbing their scales into new vectors \(v,w\). Translate the first coordinate by minus the second diagonal entry of \(X_0\) and the second coordinate by minus the first diagonal entry of \(Y_0\). Then
\[
 C=[v,0],\quad D=[0,w],\quad
 X_0=\begin{pmatrix}a&b\\\bar b&0\end{pmatrix},\quad
 Y_0=\begin{pmatrix}0&e\\\bar e&f\end{pmatrix}.
\tag{3}
\]
The first diagonal component of the lower-right commutator gives \(b\bar e=e\bar b\), as \(C^*D-D^*C\) has zero diagonal. The companion pencil is \(\left[\begin{smallmatrix}-y&e\\-\bar b&x\end{smallmatrix}\right]\), so all the residual spectral points lie on \(xy=e\bar b\), including any shared labels that were not reducing. This follows from the right/left kernel arguments on both sides, not merely separate real and imaginary interlacing. If \(e\bar b\ne0\), apply the exact hyperbola criterion.

If \(b=e=0\), the upper-right commutator gives \(Tv=0,Sw=0\) and the lower-right gives \(v^*w=0\). All nonzero target \(x\)-coordinates lie on the horizontal axis and all nonzero \(y\) on the vertical. The zero-joint-eigenspace projections of \(v,w\) are orthogonal because the two vectors overlap only there. Split that zero space into orthogonal summands, putting these projections on their corresponding axes; any remaining zero vectors are reducing (or can be allocated arbitrarily). Then the joint source pair splits into a horizontal block on the horizontal summand plus the first complement coordinate and a vertical block on the vertical summand plus the second coordinate. Hermitian interlacing on each gives the line-block test, with origin multiplicities correctly allocated.

Otherwise swap coordinates and complement slots if necessary to achieve \(b\ne0,e=0\). A phase in the complement makes \(b=\sqrt{\beta}>0\) with the displayed column supports unchanged. The residual source and target spectra lie on the axes. Concretely
\[
 X=\begin{pmatrix}S&v&0\\v^*&a&b\\0&b&0\end{pmatrix},\qquad
 Y=\begin{pmatrix}T&0&w\\0&0&0\\w^*&0&f\end{pmatrix}.
\tag{4}
\]
Since \(XY=0\) on the source spectrum, (4) gives \(Tv=-bw,\ Sw=0,\ v^*w+bf=0\). Let \(U_s\) be the squared norm of the projection of \(v\) to the \(S=s\) eigenspace, and \(W_t\) analogously for \(w\) and \(T=t\). The identity \(Tv=-bw\) gives \(W_0=0\) and \(v_t=-bw_t/t\) for \(t\ne0\); all these components are in \(S=0\), since \(ST=0\). The first equality also expresses \(v^*w=-b\sum_{t\ne0}W_t/t\), giving the asserted equality for \(f\). The remaining \(S=0\) contribution to \(U_0\) can occur only where \(T=0\), which is the last condition in (2). Finally the leading \(n-1\) block of \(X\) is a Hermitian arrowhead with \(S\) and \(v\); its characteristic polynomial is \((P_X+\beta Q_X)/z\). Deleting the isolated first complement coordinate from \(Y\) gives an arrowhead with \(T,w\) and characteristic polynomial \(P_Y/z\). The Schur determinant identities (valid off the finite poles and hence rationally) give exactly (1), without any assumption of simple eigenvalues.

## 3. Sufficiency, including degeneracies and an exact coupled example

Restore any deleted common copies as a direct summand. The line-block test suffices by taking the orthogonal direct sum of Hermitian Fan–Pall compressions in the selected affine lines. The matrix on any affine line is a scalar multiple and translate of a Hermitian matrix. The nondegenerate hyperbola test suffices by the companion construction \(Y=\gamma X^{-1}\) with \(X\) as in (4).

For the coupled case let \(S,T\) be the diagonal pairs given by the target. Choose \(w_t\) in the joint eigenspace \((0,t)\) with squared norm \(W_t\) for each \(t\ne0\), and no \(t=0\) component. Choose \(v_t=-bw_t/t\) there. For each \(s\ne0\), choose the vector in \((s,0)\) with squared norm \(U_s\), independently. Finally put the nonnegative leftover \(U_0-\beta\sum_{t\ne0}W_t/t^2\) in squared norm at the joint origin; when there is no such eigenspace (2) says the leftover is zero. This realizes all prescribed norms even at repeated coordinate values. With \(X,Y\) from (4), (1) gives their two marginal spectra. Also \(ST=0,\ Tv=-bw,\ Sw=0,\ v^*w=-bf\), so direct block multiplication gives \(XY=0\). Since they are Hermitian also \(YX=0\). Their joint spectrum is now fixed by the two marginal spectra: every nonzero first coordinate has second coordinate zero, every nonzero second coordinate has first coordinate zero, and the multiplicity of the joint origin is the residual dimension. Thus \(X+iY\) is normal with the source multiset, and its compression is the specified normal target. This last step is essential to distinguish the tests from independent Hermitian interlacings.

For a case not covered by line blocks or a nondegenerate hyperbola, take \(S=\operatorname{diag}(1,0)\), \(T=\operatorname{diag}(0,1)\), \(a=0,\ b=1,\ v=(1,1)^T,\ w=(0,-1)^T,\ f=1\). Then \(XY=YX=0\),
\[
 P_X=z(z-2)(z^2+z-1),\qquad P_Y=z^3(z-2).
\]
The source is \(2,(-1+\sqrt5)/2,(-1-\sqrt5)/2,2i\) and the target is \(1,i\), with no common eigenvalues. The four distinct points on the horizontal axis force one of any two covering lines to be that axis, and the remaining two points force the other to be the vertical axis. On the latter the equal one-point counts \(2i\) and \(i\) do not interlace at codimension zero. A real affine nondegenerate hyperbola cannot contain four points of one line. Thus this exact rational matrix instance really needs the new coupled alternative of the classification.

## 4. Prior comparison

Fan–Pall [1957 Theorems 1–2](https://doi.org/10.4153/CJM-1957-036-1) settle arbitrary Hermitian and normal codimension-one embeddings. Ikramov–Elsner, [*On normal matrices with normal principal submatrices*](https://www.mathnet.ru/eng/znsl1712), original 1995 and [English translation 1998](https://doi.org/10.1007/BF02355370), §§4–6, already derive the key unitary off-diagonal reduction (Lemma 2) and a quadratic restriction for the active target (formulas (4.17), (4.23)–(4.25)) in their normal augmentation parametrization. Here the question is spectral for both labeled matrices: the common real affine locus on both sides and the necessary-and-sufficient tests in terms of both multisets, including the coupled-axis residues and repeated eigenvalues, are the additional conclusions. Queiró–Duarte [2009 §§4–5](https://www.mat.uc.pt/preprints/ps/p0832.pdf) derive rotated lexicographic interlacing and a codimension-two geometric sector condition and ask what other conditions characterize the embeddings. They give the Fan–Pall example showing one cannot just iterate the codimension-one theorem. Holbrook–Mudalige–Pereira [2013](https://files.ele-math.com/articles/oam-07-47.pdf) show natural necessary conditions are not sufficient even in the 4-to-2 case, and treat scalar compressions and other subcases. Katsouleas–Maroulas [2016 §2](https://emis.de/ft/34573) define a restricted block-embedding class characterized by interlacing allocated on line segments, so criterion 1 is credited; general normal compression is not confined to that class (the examples here demonstrate as much). No exact complete joint codimension-two spectral criterion emerged from this comparison.

Katsouleas, [*Spectrum analysis in the imbedding of normal matrices*](https://www.openarchives.gr/aggregator-openarchives/edm/phdtheses/000040-10442_27725/view), doctoral thesis, §3.4, studies compatibility of two real-coordinate Hermitian embeddings, convex-weight necessities, and a 4-to-2 incompatibility example. This is a close spectral predecessor, not an exact characterization by a common affine locus and the hyperbolic or crossed-axis residue conditions.

## Independent overlap and scope (22 December 2026)

Scott Schubr, [An inertia criterion for normal compressions of codimension two](https://research.luminaryoddities.org/normal-compressions-codimension-two-inertia/v/1), DOI [10.5281/zenodo.25463378](https://doi.org/10.5281/zenodo.25463378), publicly released 20 December 2026, independently gives a generic interpolation-weight inertia criterion with cubic arithmetic complexity and an existential weight criterion without general position. The original versions of the three manuscripts in this package were committed on 17 December 2026 (48ec0c5, 8b719ec, 7990aae). We claim no first public priority. The geometric line/hyperbola/coupled-axis classification, real-isometry realization and arbitrary-codimension shared algebraic locus with multiplicities are the distinct contributions here. General higher-codimension sufficiency remains open.
