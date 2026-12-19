# Migliore–Zanello: exact codimension for the earliest SI violation, in every socle degree

Let \(h=(1,h_1,\ldots,h_e=1)\) be the Hilbert vector of a standard graded Artinian Gorenstein algebra, and write \(\Delta_i=h_i-h_{i-1}\) in its first half. For a unimodal \(h\) and \(e\ge6\), the earliest possible failure of the Stanley–Iarrobino test is \(\Delta_3>(\Delta_2)^{\langle2\rangle}\), since \(\Delta_2\le\binom{h_1}{2}=(\Delta_1)^{\langle1\rangle}\). Here binomial brackets denote Macaulay's transform and \(0^{\langle2\rangle}=0\).

**Theorem.** For every \(e\ge6\), in characteristic zero or characteristic \(p\ge e\), the least codimension \(r=h_1\) for such a failure at degree \(2\to3\) is \(e+3\). Over an algebraically closed field, at \(r=e+3\) all the vectors with this early failure are precisely
\[
 h_0=h_e=1,\qquad h_j=e+2+a_{j-1}\quad(1\le j<e),
\]
where \(a\) is a ternary Artinian Gorenstein Hilbert vector of socle degree \(e-2\) with \(a_2=6\). Over an arbitrary field, the necessity describes a residual vector over its algebraic closure, and the converse works over any field where the residual vector is realized. The existence half \(r\ge e+3\) has an explicit witness over **every** field. Later-degree SI failures are not excluded in smaller codimension.

More structurally, over an algebraically closed field of the indicated characteristic, a concise degree-\(e\) inverse system in \(r<2e-1\) variables has noninjective generic \(A_1\to A_2\) exactly when \(r\ge e+2\) and, after a linear change, it has the form
\[
 F=\sum_{i=0}^{e-1} X_i^{[1]} u^{[i]}v^{[e-1-i]}+G(u,v,z_1,\ldots,z_{r-e-2}).
 \tag{1}
\]
The word concise means its \(r\) first contractions are independent. Necessity of (1) is only asserted after field extension; Hilbert vectors and generic ranks are unchanged by extension.

**Scope and priority.** [Migliore–Zanello, Question 3.8](https://academicweb.nd.edu/~jmiglior/MZ4.pdf#page=9) asks for all codimension/socle pairs with a unimodal non-SI vector. Their Theorem 3.1 and Corollary 3.2 exhibit the above specific \(2\to3\) failure for all \(e\ge6,r\ge e+4\). Our sharp \(e+3\) result and threshold profile classification are for this precise failure only; their own large-socle codimension-five examples, and our other constructions at later degrees, are not contradicted. For \(e=6\), where there is no later test, see [the companion](migliore-zanello-socle-six-non-si-sharp-codimension.md) with the stronger sharp lower bound in all odd characteristics. The proof generalizes its moving-kernel argument, based on the [main Gorenstein projection proof, R401 §§3–4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). Full binary Perazzo normal forms and their flat Hilbert profile without extra variables are classical; see [Miró-Roig–Pérez Díez, *Perazzo hypersurfaces and the weak Lefschetz property*](https://arxiv.org/abs/2402.09188), Theorem 3.4, equation (3.2), and Corollary 4.7. The new structural claim here is the low-codimension converse for this particular generic map, including arbitrary residual variables as in (1).

## 1. Moving kernel and its degree budget

Use divided powers, so a coordinate operator lowers its corresponding exponent by one, and a linear form \(L^{[D]}\) has degree-\(D\) contraction equal to evaluation at \(L\). Let \(F\) be the dual generator of \(A\), let \(V=A_1\), and work over the algebraic closure. If multiplication by some \(P\in V\) injects \(V\to A_2\), the linear quotient has initial entries \(1,r-1,h_2-r,c_3\) with \(c_3\ge h_3-h_2\); Macaulay excludes the claimed early failure. Thus assume generic \(P\) has nonzero \(W=\ker(P:V\to A_2)\). Set \(s=\dim W\); the \(s\)-dimensional space \(Q=W\circ F\) of divided-power \((e-1)\)-forms generates a level module. Denote by \(d_i\) the dimension of its degree-\(i\) part; thus \(d_{e-1}=s\) and \(d_{e-2}\) counts its first contractions.

For \(a\ge1\) set \(U_a=\ker(P^a:V\to A_{a+1})\) and \(R_a=P^{a-1}U_a\subset A_a\). Locally each vector of \(U_a\) extends to a rational section \(w(P)\) of the generic kernel bundle. Differentiating \(P^aw(P)=0\) in direction \(Y\in V\) shows \(P^a\partial_Y w=-aYP^{a-1}w\). Multiplying by \(P\) puts \(\partial_Yw\) in \(U_{a+1}\); since \(a\) is invertible for \(a\le e-3\), \(VR_a\subset R_{a+1}\) in this range. It follows that \(W A_{a-1}\subset R_a\), of dimension \(d_{e-a}\), for \(1\le a\le e-2\). The dimension identity \(\dim R_a=\dim U_a-\dim U_{a-1}\) (with \(U_0=0\)) gives
\[
 \dim U_{e-2}\ \ge\ s+\sum_{i=2}^{e-2}d_i .
 \tag{2}
\]

For generic \(X\in V\), both \(X^{e-1}W\ne0\) and \(X^{e-2}W\ne0\): all powers of either indicated degree span that symmetric power by polarization, and the level module is nonzero. Let \(B=P^{e-2}:V\to A_{e-1}=V^*\), the symmetric pairing via the socle. Take all Taylor coefficients at \(z=0\) of rational regular local sections \(w(z)\) of \(\ker(P+zX:V\to A_2)\), and let \(L\) be their span in \(V\). For any two sections \(w(z),\widetilde w(y)\), the identity
\[
 (y-z)^{e-2}P^{e-2}=\big(y(P+zX)-z(P+yX)\big)^{e-2}
\]
shows \(B(w(z),\widetilde w(y))=0\), since every term on the right has an operator annihilating the corresponding factor. Consequently \(L\) is totally isotropic. From \(P^a w(z)=(-zX)^a w(z)\), the coefficient \(w_a\) satisfies \(P^aw_a=(-X)^aw_0\) and \(P^{a+1}w_a=0\). For \(a=e-2\) this puts \(X^{e-2}W\ne0\) inside \(P^{e-2}L\cap\ker P\); for \(a=e-1\) it puts \(X^{e-1}W\ne0\) inside \(P(P^{e-2}L)\). So \(\dim B(L)\ge2\), giving \(\operatorname{rank} B\ge4\) by nondegeneracy on its radical quotient. Together with (2) this gives
\[
 r\ge s+\sum_{i=2}^{e-2}d_i+4 .
 \tag{3}
\]

If \(s\ge2\), all the \(d_i\) in (3) are at least 2: a level standard graded Hilbert function that drops to 1 in positive degree can never grow again by Macaulay. If \(s=1\) but \(d_{e-2}\ge2\), the cyclic Gorenstein symmetry gives \(d_1=d_{e-2}\ge2\), and Macaulay again gives \(d_i\ge2\) up to \(e-2\). Hence for either case \(r\ge1+2(e-3)+4=2e-1\). If \(r<2e-1\), necessarily \(s=d_{e-2}=1\).

## 2. Geometry and the level-\(e-2\) residue

With \(s=d_{e-2}=1\), each generic kernel vector contracts \(F\) to a pure divided power \(L_P^{[e-1]}\), since all but one coordinate of that nonzero form may be made inessential. The direction \(L_P\) varies: it is annihilated by \(P\), and no fixed direction is annihilated by all generic \(P\). The closure of its image is an irreducible positive-dimensional projective variety, because the kernel line map and inverse of the divided-power Veronese embedding are rational on a dense open set. If this image is not contained in a projective line, project it onto three independent linear coordinates; the image closure in \(\mathbf P^2\) is a nondegenerate irreducible curve or the whole plane. Its degree-\((e-1)\) evaluation rank is at least \(\binom{e+1}{2}-\binom{e-1}{2}=2e-1\): a plane curve has the principal homogeneous ideal generated by its equation of degree at least 2. This would give at least \(2e-1\) independent contractions of \(F\) in \(A_{e-1}^*\cong V\), impossible. Thus the image closure is a whole line \(\mathbf P(U)\) for a two-dimensional space of linear forms \(U\).

The divided pure powers on that line span all binary \((e-1)\)-forms on \(U\); the corresponding preimage under \(V\hookrightarrow\mathrm{DP}_{e-1}\), \(w\mapsto w\circ F\), is an \(e\)-plane \(W_0\). For independent linear forms \(L,M\in U\), the corresponding preimages satisfy
\[
   M(w_L)M^{[e-2]}=L(w_M)L^{[e-2]},
\]
by commutation of contractions. Independence forces \(M(w_L)=L(w_M)=0\); varying \(M\) shows \(w_L\) annihilates all of \(U\). Thus \(W_0\subset U^\perp\) and \(r\ge e+2\). Choose a basis of \(W_0\) mapping to the binary degree-\((e-1)\) monomials, and extend using coordinates dual to \(u,v\) and the extra \(z_i\). Integrating the prescribed \(W_0\)-contractions yields (1); any term with two \(X\)-operators (including \(X_i\) squared) would contradict those prescriptions. Conversely, in (1), any \(P\) annihilates some nonzero \(L\in\langle u,v\rangle\), and the corresponding \(w_L\in W_0\) is nonzero and killed by \(P\) in \(A\). This proves the claimed structural equivalence.

For \(r=e+2\) the Hilbert vector is \(h_j=e+2\) at every \(1\le j<e\). For \(r=e+3\) there is one \(z\), and putting \(D=z^2\circ G\), the middle ranks are \(h_j=e+2+\dim A(D)_{j-1}\). Here \(D\ne0\) by conciseness: if \(D=0\), then \(z\circ G\) is a binary \((e-1)\)-form, already in the image of \(W_0\). To see the rank formula directly, pair degree \(j\) operators with degree \(e-j\) operators. The binary-only operators pair with suitable operators containing exactly one \(X\) and otherwise binary, with full ranks \(j+1\) and \(e-j+1\) from full binary degree \(e-1\). All other \(X\)-operators are killed or can be replaced by combinations of these selected ones. In row order (selected \(X\), binary-only, \(z\)-containing) and column order (binary-only, selected \(X\), \(z\)-containing), the blocks have form
\[
 \begin{pmatrix} B&0&0\\ *&C&*\\ *&0&H\end{pmatrix},
\]
where \(B,C\) are square invertible, and \(H\) is the degree-\((j-1)\) catalecticant of \(D\), by removing one \(z\) from each side. Eliminating the starred blocks leaves \(H\) unchanged. This works over any field and for every \(1\le j<e\). In the case without \(z\) only the first two blocks occur.

With \(c=\dim A(D)_1\le3\), \(d=\dim A(D)_2\le\binom{c+1}{2}\), we have \(\Delta_2=c-1,\Delta_3=d-c\). For \(c=1,2,3\) this violates Macaulay only at \(c=3,d=6\). Conversely every ternary Gorenstein vector of socle degree \(e-2\) with \(a_2=6\) arises, by choosing its dual form \(D\) and integrating twice in the \(z\)-index to get \(G\). Its Hilbert vector is unimodal by [Stanley's theorem in codimension three; elementary proof by Zanello](https://arxiv.org/abs/math/0411231); it gives the asserted early violation. The block rank argument also proves conciseness in this converse, because \(\dim A(D)_0=1\).

## 3. An explicit witness over any field

For \(E=e-2\ge4\), set \(D=\sum_{L\in\mathcal L}L^{[E]}\), with \(\mathcal L=\{u,v,z,u+v,u+z,v+z\}\), and integrate \(D\) twice in \(z\). The degree-two evaluation columns at these six points are an integral basis: the three coordinate points isolate the pure squares, and the three pairwise sums each add a distinct mixed quadratic coordinate with coefficient 1. Evaluation is also onto in every degree \(k\ge2\), by multiplying each point-separating quadratic by a power of its own nonzero coordinate (equal to 1 there). Thus the catalecticant, a product of the degree-\(k\) and complementary evaluation matrices, has ranks \(1,3,6,\ldots,6,3,1\) for \(D\): both factors have rank six in the middle, and the full-rank factor on the opposite side preserves the ranks at the ends. Therefore (1) gives a unimodal vector with \((\Delta_2,\Delta_3)=(2,3)\), impossible for an O-sequence since \(2^{\langle2\rangle}=2\). Adding a pure degree-\(e\) divided power in a new variable adds one to each interior entry, preserving unimodality and this failure for arbitrary \(r\ge e+3\).