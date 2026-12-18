# Exact large-field Hermitian diameter cliques for all even diameters

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

Fix \(m\) and \(1\le r<m\), write \(s=\lfloor r/2\rfloor\) and \(D=D_{m,r}\) as in the [all-diameter exponent theorem](hermitian-polar-clique-exponents.md). Take \(q\) sufficiently large depending on \(m,r\), without excluding any fixed characteristic.

**Theorem.** If \(r=2s\) is even, every family of generators of \(H(2m-1,q^2)\) with pairwise distance at most \(r\) has size \(O_m(q^{D-1})\), is contained in the full star about an \((m-r)\)-space, or is contained in a radius-\(s\) ball about a generator. Only the types with exponent \(D\) occur as alternatives to the small case. If \(r\) is odd with \(r^2>2ms-s^2+1\), the same statement holds with only the star alternative. The exact maximum and its maximizers are therefore:
* the full star, when \(r^2\) is strictly bigger, or when the two exponents tie in the even case;
* the full radius-\(s\) ball, when the balanced exponent is bigger in the even case.

The respective complete sizes are
\[
 N_r=\prod_{i=1}^{r}(q^{2i-1}+1),\qquad
 \sum_{i=0}^s q^{i^2}{m\brack i}_{q^2}.
\]
The cases \(r=0,m\) are trivial. We leave the other odd diameters out of this statement (the order of growth there is already exact). [Ihringer–Metsch, Theorem 1.3](https://arxiv.org/pdf/1510.01697#page=2) is prior for the substantially smaller all-\(q\) range \(r\le \sqrt{8m/5}-2\) in the indicated order. This theorem classifies *all* even diameters for large \(q\), including outside that range, e.g. \(r=4,\ 6\le m\le22\). Classical diameter-\((m-1)\) EKR in even rank was also known (there this diameter is odd). This is a single Hermitian package, not a claim across all polar types.

## 1. Rigidity of the top-dimensional Hermitian tangents

Use the notation \(E/K=\mathbb F_{q^2}/\mathbb F_q\), \(B\) and the split matrix coordinates of the exponent theorem. For a geometric upper-rank-\(r\) subspace of dimension \(D\), the closure of its \(B\)-orbit contains a \(K\)-rational fixed point of one of the full endpoint patterns there. If the endpoint is the square \(M_r\) support, a nonempty open part of the \(B\)-orbit has projection to its leading \(r\times r\) block an isomorphism. More precisely its inverse image in split \(B\) is a nonempty open defined over \(K\); it contains a \(K(t)\)-point since \(K(t)\) is infinite and \(B\) as a variety is a product of an affine space and a split torus. Work momentarily over \(K(t)\), retaining the quadratic extension \(E(t)\), to take such a congruence.

In these coordinates the subspace is the linear graph
\[
 M(A)=\begin{pmatrix}A&B(A)\\ C(A)&D(A)\end{pmatrix},\qquad A\in M_r.
\]
All statements here are geometric polynomial identities although the graph is invariant under the Hermitian descent. Invertible \(A\) and the rank bound give
\[
 D(A)\det A=C(A)\operatorname{adj}(A)B(A).
 \tag{1}
\]
On the irreducible determinant hypersurface, the adjugate is generically of rank one (for \(r=1\) it is the scalar one even at \(A=0\)). Therefore one of \(C(A)\operatorname{adj}(A)\) or \(\operatorname{adj}(A)B(A)\) vanishes identically there: on the dense rank-\((r-1)\) set it is the union of their zero loci, by writing the adjugate as a nonzero outer product. Conjugate transpose exchanges these alternatives, so both vanish. Divisibility by the irreducible polynomial \(\det A\) then implies \(A^{-1}B(A)=V\) and \(C(A)A^{-1}=U\) are constant matrices: numerator and denominator both have degree \(r\). Equation (1) gives \(D(A)=UAV\). The entire subspace has common kernel of dimension \(m-r\); this dimension descends to the original subspace over \(E\) by linear algebra. The Hermitian subspace of matrices killing that kernel has dimension \(r^2\) and hence is the whole subspace. We call it the star tangent.

Suppose instead the endpoint is the **even balanced** compression \(D_{\rm bot}=0\), with top size \(s\) and bottom size \(z=m-s\ge s+1\). Here we give the local Fano rigidity for completeness. It is consistent with the general full-compression Fano calculations of [Chan–Ilten, §3 Theorem 3.1 and §4](https://arxiv.org/pdf/1312.2577#page=9). Over \(\overline K\), the locus of full \((s,s)\)-compressions
\[
 \{M:M(U)\subset V\},\qquad \dim U=z,\quad \dim V=s,
 \tag{2}
\]
is a closed irreducible subvariety of dimension \(2sz\) in the rank-bounded Grassmannian: it is the image of the product of the two Grassmannians by the kernel morphism for the surjective map \(M\mapsto M|_U\bmod V\). Its parameters are unique. In fact \(U=\{u:\dim W u\le s\}\) and, for any nonzero \(u\in U\), \(Wu=V\); outside \(U\), \(Wu=\overline K^m\). The morphism is thus injective on geometric points and its image has the stated dimension.

To compute the ambient Grassmannian locus tangent at the coordinate member of (2), work on the Grassmann chart of linear graphs of the bottom block \(F(A,B,C)\) over the top and two side blocks. A first-order perturbation \(F=\epsilon f\) with \(\epsilon^2=0\) must make all \((2s+1)\)-minors vanish. Fix any nonzero bottom vectors \(u,v\); impose \(Bu=0\) and \(v^\top C=0\). Generically on this linear parameter set, \(B,C\) have rank \(s\), so \(\begin{psmallmatrix}A&B\\C&0\end{psmallmatrix}\) has rank \(2s\), right kernel including \((0,u)\), and left kernel including \((0,v^\top)\). The derivative equations imply \(v^\top f(A,B,C)u=0\), first generically and then everywhere on that linear set. Indeed, put any rank-\(2s\) base matrix into \(\operatorname{diag}(I_{2s},0)\) by row and column operations: the minors formed from its first \(2s\) rows and columns plus one extra each read exactly the kernel-to-cokernel block of a first variation. The same rule is used in §2.

The condition on linear \(f\) implies \(f=LB+CR\). One direct argument is to take differences between inputs with the same \(Bu,v^\top C\), and use the fibre lemma of §2 of the [rank-five companion](hermitian-polar-ekr-rank-five.md): it gives \(f=D_0+LB+CR+CMB\) in general; linearity eliminates the constant and quadratic terms. The tangent dimension is at most \(2sz\), the dimension of the irreducible locus (2) through that point, so the determinantal Fano scheme is regular at that point and (2) is locally its sole component. The geometric \(B\)-orbit closure of our tangent is irreducible and contains that point, so its intersection with this neighborhood is dense in the closure, and the closure lies in the closed locus (2). Thus our tangent is of form (2). The unique parameter \(U\) and left annihilator \(V^\perp\) are exchanged by coefficient \(q\)-Frobenius, since transpose exchanges them and the Hermitian subspace descends. They are defined over \(E\) by applying Frobenius twice, and a single congruence \(M\mapsto P^\dagger M P\) sending the standard bottom space to \(U\) aligns both. This is the balanced tangent.

## 2. Integrability of either tangent

Take \(Z\) the degree-\(m\) vanishing closure of the large chart part \(S\) of a generator family. It has boundedly many rational pieces as in the exponent theorem. If the family has more than \(O_m(q^{D-1})\) members, some geometrically irreducible \(K\)-piece \(W\subseteq Z\) has dimension \(D\), hence at a smooth rational point \(p\) its tangent is one of the two classified above. Its pairs geometrically satisfy rank at most \(r\) for their difference. Work in rational coordinates with \(p=0\), after translation and congruence (chart isometries).

If the tangent is the star \(M_r\), a generic \(Y\in W\) has rank \(r\): the arc in \(W\) tangent to a full rank element of \(M_r\) exhibits a nonzero \(r\)-minor. For fixed generic \(Y\), differentiate all \((r+1)\)-minors of \(Y-X\) in \(X\) at zero. The derivative rule in §1 implies \(v^\top A u=0\) for every \(A\in M_r\) and all right and left kernel vectors \(u,v\) of \(Y\), taking their top coordinates here. Thus either every right kernel vector or every left kernel vector projects trivially to the top \(r\) coordinates, since otherwise some \(A\) pairs two of their nonzero projected vectors. These alternatives are closed on the rank \(r\) locus, by its kernel bundles. Irreducibility selects one and Hermitian descent exchanges them, so both hold. The kernels, of dimension \(m-r\), must be the full respective bottom spaces. Thus \(W\) is contained in \(M_r\), and equality follows from dimension. In chart geometry this is the affine part of the full star about the isotropic bottom \((m-r)\)-space.

For the even balanced tangent use the same blocks with \(z=m-s\). Let the formal graph of \(W\) at zero be \(D_{\rm bot}=F(A,B,C)\) with no linear or constant terms. The proof of §2 of the rank-five companion applies verbatim after replacing its determinant by all \((2s+1)\)-minors: if \(f\) is the first nonzero homogeneous term, scale two independent inputs \(x,y\) by \(t\), factor \(t^{2s+1}\) out of the difference minors, and take their first variations. For arbitrary nonzero \(u,v\), on the linear fibre \(\Delta B u=v^\top\Delta C=0\) the two rectangular blocks generically have rank \(s\), so the rank-\(2s\) derivative rule gives \(v^\top(f(x)-f(y))u=0\). The elementary fibre lemma then makes \(f=CMB\), necessarily of degree two and with \(M^\dagger=M\) by geometric Frobenius descent. The rational isometry whose graph action is \(X\mapsto X(I+\operatorname{diag}(M,0)X)^{-1}\) cancels this term; the same argument then forbids every higher first term. Completion injectivity and irreducibility show that in the transformed chart the closure is the whole affine bottom-zero compression. Its projective closure is the Schubert ball around
\[
 T_0=\langle e_{s+1},\dots,e_m,f_1,\dots,f_s\rangle
\]
in the two coordinate isotropic summands of a hyperbolic basis. Indeed a graph meets \(T_0\) in dimension at least \(z\) exactly if its entire bottom domain maps into the top \(f\)-summand. The geometric Schubert variety is irreducible of dimension \(zs+sm=D\), by the incidence bundle choosing a \(z\)-space of \(T_0\) and then an \(m\)-space containing it. No Hermitian equations on individual geometric points are imposed in this split Grassmannian.

## 3. The full original family, not just chart points

For every original generator \(T\), all \((m+r+1)\)-minors of the joined matrix of its basis columns and the variable graph columns vanish on the original chart subset \(S\). They are of degree at most \(m\) in the chart variables because at most \(m\) columns vary, and may have coefficients in \(E\). The defining evaluation kernels commute with extension, so the minors vanish on \(Z\), and the pairwise condition extends by closedness to the whole geometric star or ball obtained in §2. Undo the isometries as necessary. In particular \(T\) must have distance at most \(r\) from every finite-field member of that star or ball.

* For a star about an \((m-r)\)-space \(U\), if \(a=\dim(T\cap U)<m-r\), then \(T\cap U^\perp\) has dimension \(r+a\) by nondegenerate pairing with \(U\) and \(T=T^\perp\). Its image in \(U^\perp/U\) is a generator of the rank-\(r\) quotient; choose an opposite generator there and lift it to \(G\supset U\). Then \(\dim(T\cap G)=a\), violating distance at most \(r\).
* If \(T\) is distance \(j>s\) from a ball center \(T_0\), use a common hyperbolic basis with \(T_0=\langle e_1,\dots,e_m\rangle\) and \(T=\langle e_1,\dots,e_{m-j},f_{m-j+1},\dots,f_m\rangle\). Swap the \(e\)'s for \(f\)'s in \(\min(s,m-j)\) of the first \(m-j\) positions of \(T_0\). The resulting member of the radius-\(s\) ball has distance \(j+\min(s,m-j)\ge 2s+1\) from \(T\), because \(2s<m\). Thus \(T\) lies in the ball.

Both sets have diameter at most \(r\), by containment of a fixed subspace or the triangle inequality. In the star quotient there are exactly \(N_r\) generators. A distance-\(i\) ball layer has \(q^{i^2}{m\brack i}_{q^2}\) members: choose its intersection with the center, and then an opposite in the resulting rank-\(i\) quotient. When their exponents tie the star beats the ball for large \(q\), since \(N_r=q^{r^2}(1+q^{-1}+O(q^{-3}))\) while the ball is \(q^{2ms-s^2}(1+O(q^{-2}))\). The result follows.
