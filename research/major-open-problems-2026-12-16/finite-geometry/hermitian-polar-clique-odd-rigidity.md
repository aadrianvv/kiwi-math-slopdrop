# A complete large-field intersection theorem for equal-rank Hermitian polar generators: odd diameters

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** Fix \(m\) and \(r=2s+1<m\), with \(s\ge1\), and let \(q\) be sufficiently large depending on \(m,r\), in arbitrary characteristic. Put \(D=\max\{r^2,2ms-s^2+1\}\). Every generator family in \(H(2m-1,q^2)\) of pairwise distance at most \(r\) is either \(O_m(q^{D-1})\), contained in a full star about an \((m-r)\)-dimensional isotropic space, or contained in the radius-\(s\) neighborhood of the dual-polar line of generators through a fixed \((m-1)\)-dimensional isotropic space. Only types with exponent \(D\) are needed as alternatives to the small case. The exact maximum is the full star if \(r^2>2ms-s^2+1\), and the full line neighborhood otherwise; these are precisely the maximizers in the respective ranges.

Together with the [even/strict-star companion](hermitian-polar-clique-even-rigidity.md) and the trivial cases \(r=0,1,m\), this determines exact maximum, extremizers and leading-scale stability for every fixed rank and diameter at large field size in \(H(2m-1,q^2)\), not all field sizes and not all polar types. The competing natural families, some prior exact ranges, and the all-diameter growth exponent are discussed in the [exponent companion](hermitian-polar-clique-exponents.md). In particular [Ihringer–Metsch 2018, Theorem 1.3 and Example 5.6](https://arxiv.org/pdf/1510.01697) already give the line neighborhood as the exact answer in their odd-diameter range \(r\le\sqrt{8m/5}-2\) at sufficiently large polar order. [Their 2015 Conjecture 10.1, §10 on pp. 28–29 of the preprint](https://arxiv.org/pdf/1510.01697#page=28), proposes exactly these stars, even balls, and odd hyperplane neighborhoods (plus an orthogonal exception irrelevant here). Thus this package proves the conjecture for the entire split Hermitian series in the fixed-rank, sufficiently large field regime. We do not count already solved ranges or the natural examples as new.

We need to rigidify the odd balanced tangent type and then integrate it. The key is a second-order rank test at the *singular* middle coordinate of the tangent, and a divided-difference identity at its nonsingular middle coordinate.

## 1. Block setup and the two rank tests

Keep the finite-field convention \(K=\mathbb F_q,E=\mathbb F_{q^2}\). Matrix identities are geometric, over an algebraic closure, with Hermitian descent \(M\mapsto (M^{[q]})^\top\). Write \(t=m-s-1\ge s+1\) for the tail size and split the three blocks into \(s,1,t\). The coordinate odd pattern is
\[
 X_0(x)=
 \begin{pmatrix}
 A&b&B\\ c&d&0\\ C&0&0
 \end{pmatrix},\quad
 x=(A,b,B,c,d,C).
 \tag{1}
\]
A formal graph over these free coordinates has right cross row \(R\) (middle to tail), left cross column \(L\), and tail block \(J\). After extending scalars, \(B\in M_{s,t}\) and \(C\in M_{t,s}\) and the other top/side coordinates are independent. A geometric rank-\(\le r\) difference constraint means all \((2s+2)\)-minors of \(X(x)-X(y)\) vanish. Write \(\Delta\) for differences. For nonzero tail vectors \(u,v\), impose \(\Delta Bu=0\) and \(v^\top\Delta C=0\). These linear constraints leave \(\Delta B,\Delta C\) generically of rank \(s\), since \(t\ge s+1\). We always first use this dense locus and then extend polynomial identities to the full fibre.

If \(\Delta d\ne0\), the base difference (1) has rank \(2s+1\). Its kernels consist of pure tail vectors in the two specified kernels: \(C\) of full column rank forces the top input to zero, then middle output forces the middle input to zero, and similarly on the left. A first variation that preserves rank therefore satisfies \(v^\top(\Delta J)u=0\) for its induced tail variation. More generally choose complements to the right kernel and the left annihilator and block-eliminate the nonsingular core. Rank at most \(r\) is equivalent to an exactly zero Schur complement on the kernel-to-cokernel block. In particular, if cross variations first occur at order \(a>0\) in a perturbation parameter, and the tail variation is zero before order \(2a\), then at order \(2a\) this condition gives
\[
 v^\top(\Delta J_{2a})u
 =\frac{(v^\top\Delta L_a)(\Delta R_a\,u)}{\Delta d}.
 \tag{2}
\]
Indeed the leading cross variation applied to \(u\) is a multiple of the middle output unit vector; the linear functional on an input giving the leading cross variation seen by \(v\) is a multiple of its middle coordinate. The inverse of the base difference from image to domain modulo kernel takes that middle output unit to a vector with middle coordinate \(1/\Delta d\): choose zero top input and cancel \(\Delta b/\Delta d\) using the tail input and surjectivity of \(\Delta B\). The inverse is defined modulo a pure tail kernel, so that middle coordinate is unambiguous. This gives (2), independent of choices of complements. The same Schur complement shows that tail terms of order below \(2a\), if they are the first nonzero tail terms and no other perturbation occurs outside the indicated blocks, reduce to the first-variation rule.

If \(\Delta d=0\) and the side blocks have full rank, the base difference (1) instead has rank \(2s\); its kernels contain both the pure tail \(u,v\) and kernel vectors \(\tilde u,\tilde v\) of middle coordinate one and top coordinate zero. For instance solve \(\Delta B\tilde u_{\rm tail}=-\Delta b\), and similarly on the left. If the leading perturbation at degree \(a>0\) has zero tail variation, the induced \(2\times2\) block between these selected kernel/cokernel vectors is
\[
 \begin{pmatrix} *&\Delta R_a\,u\\
                    v^\top\Delta L_a&0\end{pmatrix}.
\]
Rank at most \(2s+1\) implies this block has determinant zero. To see the precise order even over a formal ring, put the rank-\(2s\) base into \(\operatorname{diag}(I_{2s},0)\) by constant invertible transformations adapted to these vectors. The selected \((2s+2)\)-minor starts at order at least \(2a\); its coefficient at order \(2a\) is exactly the determinant of this projected first-order block. Every monomial with just one perturbed entry vanishes since the base rank falls short by two. Equivalently use the rank-2 block of the Schur complement after the first \(2s\) coordinates. Thus
\[
 (v^\top\Delta L_a)(\Delta R_a\,u)=0.
 \tag{3}
\]
The total incidence with variable nonzero \(u,v\) and \(\Delta d=0,\Delta Bu=0,v^\top\Delta C=0\) is irreducible: it is a vector bundle in \(x,y\) over the product of the two punctured affine tail spaces, the defining linear equations having constant independent ranks. Hermitian Frobenius descent exchanges the two factors in (3), together with \(u,v\). Hence both factors vanish identically, not just their product. Projecting to the \(u\) equation loses no pair with equal \(Bu,d\), since \(\dim\ker(\Delta C^\top)>0\) and a nonzero \(v\) can always be chosen. Thus
\[
 R_a(x)u\ \text{depends only on } Bu,d,\qquad
 v^\top L_a(x)\ \text{depends only on } v^\top C,d.
 \tag{4}
\]
The row/column fibre lemma in the rank-five companion, applied at each \(d\), makes these a row of the form \(\alpha(d)B+\beta(d)\), and its Hermitian companion. These formulas also apply if the graph functions are linear and the perturbation parameter is external. There is no characteristic-zero differentiation assumption in either rank test.

## 2. Lifting the odd Borel limit back to the original tangent

Let \(W\) have geometric upper rank \(r\) and dimension \(D\), and suppose the rational Borel endpoint in the exponent proof is the full odd pattern (1). We first record why the endpoint can be approached by an actual one-parameter family of congruences over \(K\), rather than an unspecified geometric degeneration. For the group \(B\) in that proof choose its split normal series explicitly: descend through the unipotent superdiagonal filtration and refine each restriction-of-scalars root group by the two \(K\)-coordinate \(\mathbb G_a\)'s, then use the diagonal \(\mathbb G_m\) coordinates. The refinements can be made normal because unipotent commutators move to higher superdiagonal distance, and the split torus acts by a \(K\)-scalar on each entire root group. Each one-dimensional quotient has a one-parameter subgroup lift (one root entry along a fixed \(K\)-basis vector of \(E\), or one diagonal coordinate). Following the proof of the rational fixed-point theorem, take the infinity limits of these factors successively on the fixed loci for earlier factors. Each is the limit of a rational one-parameter subgroup orbit; replace its parameter by the reciprocal so that the limit is zero. The resulting fixed point is thus a finite iterated limit. Combine it to a single rational path as follows. If a Plücker vector \(p(t)\) of the prior path has \(p(0)\ne0\), and the next factor is a rational matrix \(g(u)\) on Plücker coordinates, normalize Laurent coordinates of \(g(u)p(0)\) with their smallest valuation \(b\). If entries of \(g\) have pole order at most \(c\), choosing an integer \(N>b+c\) makes \(g(u)(p(u^N)-p(0))\) have order greater than \(b\). So \(g(u)p(u^N)\) has the desired endpoint and is still a congruence of the initial subspace at the generic parameter. Repeat finitely many times. In particular we can and do use a \(K((\lambda))\)-rational family \(W_\lambda\) congruent to \(W\) over the quadratic extension and specializing to the odd pattern.

The Grassmannian chart at the odd pattern now writes \(W_\lambda\) as a graph of *linear* \(R(\lambda,x),L(\lambda,x),J(\lambda,x)\) with coefficients in \(E[[\lambda]]\), vanishing at \(\lambda=0\), with Hermitian descent on coefficients fixing \(\lambda\). Apply the preceding rank tests to a first possible nonzero order \(a\). In the nonsingular-middle test the first-order \(J_a\) variation satisfies \(v^\top\Delta J_a u=0\) on the full fibre \(\Delta Bu=v^\top\Delta C=0\): we may drop \(\Delta d\ne0\) by density. The same two-sided fibre lemma as in the even companion gives \(J_a=P B+C Q\), since the map is linear, with \(P=Q^\dagger\). A near-identity Hermitian congruence \(X\mapsto G^\dagger X G\), with \(G=I+\lambda^a K_0\) and the only nonzero entry block of \(K_0\) equal to \(-Q\) in the top-to-tail position, removes this \(J_a\). Inspect the order-\(a\) change \(K_0^\dagger X_0+X_0K_0\); a change of the intrinsic free coordinates at order \(a\) does not affect the removed leading term in the zero coordinate blocks.

Now at order \(a\) the tail variation is zero. Apply the singular-middle test (3)–(4); linearity gives \(R_a=\alpha B+d\beta\), with the conjugate-transpose formula for \(L_a\). A second near-identity congruence at order \(a\), with \(K_0\) supported at top-to-middle \(-\alpha^\dagger\) and middle-to-tail \(-\beta\), removes these two crosses and does not reintroduce \(J_a\). Indeed in (1) the tail entries of the middle row/column vanish, so these corrections have zero tail-to-tail first variation. Thus all blocks vanish through order \(a\). Iterate in increasing order; the product of congruence matrices converges in \(\mathrm{GL}_m(E[[\lambda]])\) and sends the entire formal subspace to the coordinate odd pattern.

Consequently the original \(W\) has geometric compression flags \(U_t\subset U_z\), \(V_s\subset V_{s+1}\), with the subscripts denoting dimensions, characterized by
\[
 W=\{M:M(U_t)\subset V_s,\ M(U_z)\subset V_{s+1}\},\qquad z=t+1=m-s.
 \tag{5}
\]
For explicit descent, such compatible flags are defined by a closed incidence on flag varieties over \(E\), with a point over an algebraically closed extension of \(E((\lambda))\) by the formal argument, so they exist already over \(\overline E\). The whole right side of (5) has dimension \(D\), hence contains \(W\) with equality. The flags are intrinsic: for nonzero \(u\), \(\dim W u\) is \(s\) on \(U_t\), \(s+1\) on \(U_z\setminus U_t\), and \(m\) outside \(U_z\); the images on each nonzero stratum give \(V_s,V_{s+1}\). Thus the flags descend to \(E\), and transpose/Frobenius implies that the \(q\)-conjugate right flags are the reversed left annihilator flags \((V_{s+1}^{\perp_{\mathrm{dot}}}\subset V_s^{\perp_{\mathrm{dot}}})\). A single congruence over \(E\) therefore aligns both flags with the coordinate odd pattern. This step did not assert smoothness of the odd Fano locus: its ordinary first-order tangent can indeed be too large.

## 3. Integrating the odd tangent of a bounded-difference variety

Let \(W\) be a geometrically irreducible \(K\)-piece of dimension \(D\) of the degree-\(m\) vanishing closure of a chart family as in the exponent proof. At a rational smooth point, its tangent is a star (treated in the even companion) or the odd balanced type by §2. In the latter case translate and apply the congruence so that the point is zero and its tangent is (1). These are chart isometries. The smooth formal graph has cross and tail functions \(R,L,J\) of order at least two in \(x\), satisfying the pairwise geometric rank constraint.

Scale \(x,y\) by \(\tau\) and divide their full matrix difference by \(\tau\), so a homogeneous term of degree \(k\) in a graph function contributes at order \(k-1\). In the nonsingular-middle test, at order one the degree-two part \(J^{(2)}\) satisfies \(v^\top(\Delta J^{(2)})u=0\) on the whole linear fibre, by density with \(\Delta d\ne0\). The two-sided fibre lemma gives \(J^{(2)}=C M B\), since it is homogeneous of degree two, and \(M=M^\dagger\) by descent. The upper unitary shear, with graph action \(X\mapsto X(I+\operatorname{diag}(M,0,0)X)^{-1}\), cancels precisely this quadratic term in \(J\). It can alter the other graph functions, which we simply now relabel. Its linear part is the identity and it preserves the pair constraints.

If the cross functions \(R,L\) vanish identically, any first remaining homogeneous term of \(J\) (degree at least three) would satisfy the same fibre identity and hence have degree at most two, a contradiction. Otherwise by Hermitian symmetry they have a common first degree \(k\ge2\). No tail term \(J\) has degree below \(2k-1\): any first nonzero term in that range would by the nonsingular-middle Schur calculation see no cross-product contribution before order \(2(k-1)\), satisfy the same fibre identity, and contradict the already removed quadratic term. Thus the degree-\(k\) cross terms satisfy the hypotheses of the singular-middle rank test; equation (4) and homogeneity show that
\[
 R^{(k)}(x)=d^{k-1}P B+d^k Q,\qquad
 L^{(k)}(x)=d^{k-1}C P^\dagger+d^k Q^\dagger .
 \tag{6}
\]
For example, at each \(d\), (4) yields the row-affine lemma, and its coefficients are polynomial in \(d\) by evaluating at \(B=0\) and single-coordinate \(B\)'s; homogeneity forces the displayed powers.

With \(\Delta d\ne0\), equation (2) at order \(2(k-1)\) now constrains \(J^{(2k-1)}\), interpreted as zero if absent. Fix \(u,v\) and hold \(Bu=B'u\) and \(v^\top C=v^\top C'\) fixed at any desired values. Multiplying (2) by \(\Delta d\), its polynomial identity holds also when \(\Delta B=\Delta C=0\), by density on the full linear fibre. Thus we may fix *all* free coordinates except the middle scalar, and let its two values be \(d,e\). We get
\[
 H(d)-H(e)=\frac{(A_1(d)-A_1(e))(A_2(d)-A_2(e))}{d-e},
 \tag{7}
\]
where \(H(d)=v^\top J^{(2k-1)}(x(d))u\) and \(A_1,A_2\) are the scalar quantities from (6) after pairing by \(u,v\). If \(Q\ne0\), choose \(u,v\) so that both \(A_1,A_2\) have degree \(h=k\); if \(Q=0,\ P\ne0\), choose \(Bu,v^\top C\) so that both have degree \(h=k-1\). If \(h\ge2\), this is impossible in any characteristic. Setting \(e=0\) in the polynomially multiplied (7) first determines the leading coefficient of \(H(d)\), of degree \(2h-1\), as the product of those of \(A_1,A_2\). The highest-degree bivariate polynomial then requires
\[
 (d-e)(d^{2h-1}-e^{2h-1})=(d^h-e^h)^2,
\]
which fails at the coefficient of \(d^{2h-1}e\), namely \(-1\) versus zero. Consequently the only possible first cross is \(k=2,\ Q=0,\ R^{(2)}=d P B\).

Use one more upper unitary shear \(X\mapsto X(I+K_1 X)^{-1}\), where the Hermitian \(K_1\) is supported in its middle-to-top block \(P\) and top-to-middle block \(P^\dagger\). Its quadratic change \(-X_0K_1X_0\) removes \(dPB\) and its companion and has zero tail-to-tail quadratic block. Now all the graph functions have order at least three; the same argument rules out any nonzero graph term. Completion injectivity at the smooth point and irreducibility show that after these isometries the geometric projective closure is the closure of the *entire* affine odd compression.

## 4. Projective closure, blocking, and exact comparison

In the hyperbolic coordinates of (1), let \(P_0\) be the isotropic \((m-1)\)-space consisting of the tail domain and the first \(s\) output directions. Its orthogonal complement is the \(z\)-dimensional middle-plus-tail domain plus the first \(s+1\) output directions. In the split geometric Grassmannian the odd affine compression is exactly the chart part of
\[
 \dim(G\cap P_0)\ge t,\qquad
 \dim(G\cap P_0^\perp)\ge t+1.
 \tag{8}
\]
The incidence variety (choose a \(t\)-space in \(P_0\), extend it by one dimension in \(P_0^\perp\), then take an \(m\)-space containing that extension) has irreducible projective image (8) of dimension \(D\). Indeed its dimension is \(ts+(s+1)+sm=D\), and its nonempty chart part already has dimension \(D\). Thus (8) is exactly the requisite geometric projective closure. This uses both conditions; no claim that a single condition would suffice over the algebraic closure.

For a rational isotropic generator \(G\), write \(a=\dim(G\cap P_0)\). Its intersection with \(P_0^\perp\) has dimension \(a+1\): pairing of \(P_0\) with \(G=G^\perp\) has rank \(m-1-a\). The image of \(G\cap P_0^\perp\) in the rank-one quotient \(P_0^\perp/P_0\) selects a unique generator through \(P_0\) meeting \(G\) in dimension \(a+1\); all others meet \(G\) in dimension \(a\). Thus the rational points of (8) are precisely the radius-\(s\) neighborhood of the line of all generators through \(P_0\).

The bounded-diameter constraint on every original generator against this projective closure follows from the joined-minors degree-\(m\) argument in the even companion, not from density of chart points among the given finite family. If an original generator \(T\) is outside this neighborhood, its nearest line member has distance \(j\ge s+1\), and choose one of the farther line members at distance \(j+1\). In a common hyperbolic basis, swap \(e\)'s for \(f\)'s in \(\min(s,m-j-1)\) coordinates where this chosen center agrees with \(T\). The new generator stays within \(s\) of the chosen center and thus in (8), but has distance \(\min(j+1+s,m)\ge2s+2\) from \(T\), contradiction. Conversely (8) has diameter at most \(2s+1\) by the triangle inequality through its line centers. Therefore the full original family is contained in this neighborhood. The star blocking proof in the even companion applies in either parity, and all other algebraic pieces have at most the lower \(O_m(q^{D-1})\) scale by the exponent proof.

For each of the \(q+1\) line members \(G_0\), count generators whose unique nearest line member is \(G_0\) and distance is \(i\le s\). Their intersection of dimension \(m-i\) with \(G_0\) must not lie in \(P_0\); conversely this is sufficient to be nearest to \(G_0\), by the preceding quotient computation. Its choices number \(q^{2i}{m-1\brack i}_{q^2}\), the difference of the two Grassmann counts in \(G_0\) and its hyperplane \(P_0\). After choosing the intersection, there are \(q^{i^2}\) opposites in the rank-\(i\) quotient. Hence the exact neighborhood size is
\[
 (q+1)\sum_{i=0}^{s}q^{i^2+2i}{m-1\brack i}_{q^2}.
\]
Its exponent is \(2ms-s^2+1\). In a tie with the star exponent and \(s\ge1\), this size is \(q^D(1+q^{-1}+q^{-2}+O_m(q^{-3}))\) by the leading Gaussian coefficient, whereas the star size is \(q^D(1+q^{-1}+O_m(q^{-3}))\). Indeed the maximal Gaussian term has \(0<s<m-1\) and second leading relative term \(q^{-2}\), and all lower \(i\)'s have lower exponent by at least \(2m-2s+1\). Therefore the line neighborhood is larger in the odd tie. At \(r=1\), \(s=0\) and the two families are the same line, which needs no separate machinery.