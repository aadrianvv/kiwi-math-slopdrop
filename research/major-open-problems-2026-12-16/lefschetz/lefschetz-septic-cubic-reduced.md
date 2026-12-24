
# Ternary septics: excluding reduced forms with a primitive cubic moving second-Hessian kernel

Research draft, 16 December 2026. Exact conditional exclusion, not the general septic or strong Lefschetz theorem. This note does not claim anything for primitive kernel degrees 4–7, generic corank >1, smaller moving spans, or nonreduced \(F\).

## Statement and exact formulation

Work over an algebraically closed field of characteristic zero (extension of scalars is harmless for the vanishing tests). Let \(F\) be a reduced ternary septic, 2-concise, and suppose a polynomial kernel section \(q(a)\in S_2\) of its second Hessian has full moving span six. If \(q(a)\) is homogeneous of degree at most three in its parameter, this is impossible. In particular the residual full-span rank-five septic case cannot have a primitive cubic moving kernel if \(F\) is reduced.

Write \(q(a)=\sum_{j=1}^6 q_j(a)e_j\), with \(e_j\) the monomial quadratic differential operators. The condition \(H_2(a)q(a)=0\) says \(\partial_a^3\,q(a)(\partial_x)F(x)=0\) as a quadratic polynomial in \(x\), with \(q(a)\) frozen during the \(x\)-differentiations. For \(|\alpha|\le2\), differentiate this in \(x\) by \(\partial^\alpha\) and evaluate at \(x=a\). Euler in the frozen parameter says precisely that
\[
 {\mathcal D}_q(\partial^\alpha F)(a)=0,\qquad
 {\mathcal D}_q=\sum q_j(a)e_j(\partial_a).
\]
The canceled falling factorial from \(\partial_a^3\) is nonzero since the degrees \(5-|\alpha|\) are at least 3. Commuting with one or two constant derivatives gives \(\mathcal D_{\partial^\beta q}F=0\) for \(|\beta|\le2\): for example \([\partial_i,[\partial_j,\mathcal D_q]]F\) is a sum of four derivatives of the just established identities. If \(\deg q\le2\), some such coefficient-derivative is a nonzero constant operator of degree 2 annihilating \(F\), contrary to 2-conciseness. Hence only degree three is considered below.

## 1. A linear matrix and a complete intersection of degrees 2 and 3

Let \(M(a)\) be the six-by-six matrix of linear forms with rows \((\partial^\beta q_j(a))_{j=1}^6\), \(|\beta|=2\). Let \(s(a)=(e_jF(a))_j\), the vector of Hessian quintics. Then \(M(a)s(a)=0\). The gcd of the \(s_j\) is 1: any common irreducible factor would divide all first partials and \(F\) by Euler. If \(F=g h\) with that irreducible \(g\nmid h\) by reducedness, \(g\) would then divide every \(\partial_i g\), absurd by degree in characteristic zero.

Here is the needed rank argument. The six cubic coefficients \(q_j\) are independent by the full-moving-span assumption. Their apolar annihilator in the space of cubics in the dual variables \(y\) is a four-dimensional space \(J_3\). For \(\ell_a=\sum a_i y_i\), multiplication \(S_2\xrightarrow{\ell_a} S_3/J_3\) has rank equal to the rank of \(M(a)\), by the order-three apolar pairing. Its kernel is identified with \(J_3\cap\ell_a S_2\), so the restriction of \(J_3\) to the line \(\ell_a=0\) has rank \(\operatorname{rk} M(a)-2\). If \(M\) had generic rank at most four, the four independent cubics of \(J_3\), viewed as the rational map \(\psi:\mathbb P^2_y\dashrightarrow\mathbb P^3\), would send every general line into a line. This forces a degenerate image. If its generic differential rank is 1, a general such line has nonconstant image (choose a direction not killed by the differential), so is dense in the image curve and makes the latter a line. If its rank is 2, work in affine charts at a general point. The second derivative along any general straight source direction belongs to the fixed tangent plane there because the image of that line is planar-affine-linear of dimension 1. Its normal class is therefore zero for all directions (polynomial identity), and polarization kills every mixed normal second derivative. Accordingly the derivative of the map to linear tangent-direction 2-planes is zero: differentiating the two first derivatives spanning the plane gives only terms in that plane. In characteristic zero the tangent-direction plane must be constant, and projecting the image modulo it is constant as well (all first derivatives vanish); the image lies in an affine 2-plane, hence in a projective 2-plane. Rank zero is constant. In all cases this contradicts nondegeneracy from independence of the four cubics. Thus \(M\) has generic rank exactly five.

The nonzero columns of \(\operatorname{adj}M\) are rational multiples of \(s\). They are quintics, and \(s\) is primitive by the gcd calculation, so each multiplier is a constant. Thus \(\operatorname{adj}M=s c^{\mathsf T}\) for some nonzero constant vector \(c\), and \(c^{\mathsf T}M=0\). This gives a constant quadratic differential relation on the \(q_j\) and hence a nonzero quadratic \(R\) with \(RS_1\subset J_3\). Write \(J_3=RS_1+\langle f\rangle\), with a cubic \(f\notin RS_1\).

In particular the six quintic minors of **any** choice of five linearly independent rows over the function field are the Hessian ideal generators up to common nonzero scalar, not an extra divisor. No basepoint-free smooth case remains: those minors being nowhere zero would give an exact sequence \(0\to\mathcal O(-5)\to\mathcal O^6\to\mathcal O(1)^5\to0\) on the parameter plane, whose degree-two Chern classes conflict. If desired, the hypothetical common zero scheme has codimension two and length 15 by the height bound for maximal minors and Hilbert–Burch; the rest of the proof does not assume transversality or use the length estimate.

If \(R,f\) share a factor, it is linear: write \(R=LM,\ f=L G\) with \(M\nmid G\). A root of \(G|_{M=0}\) exists. For each line through that root other than the two possibly exceptional lines \(L,M\), the restriction of \(G\) is divisible by the restriction of \(M\); hence the restricted cubic space \(L(MS_1+\langle G\rangle)\) has rank at most two. All \(5\times5\) minors therefore vanish on an entire dual line, contradicting the gcd-1 Hessian condition. Thus \(R,f\) are relatively prime.

## 2. The exact adjugate on the finite scheme

Pick \(w\in S_1\) nonvanishing on the support of the complete intersection \(\mathcal Z=\{R=f=0\}\) and dehomogenize by \(w\). Its algebra \(A=(S/(R,f))[w^{-1}]_0\) has dimension 6. Filter it by \(A_{\le i}\), the images of homogeneous degree \(i\) after division by \(w^i\). The associated graded is the binary complete intersection \(S/(R,f,w)\), of degrees 2 and 3, since \(w\) is regular in the homogeneous complete intersection and one quotients each level by \(w\) times the preceding one. It has Hilbert vector \((1,2,2,1)\) and perfect Gorenstein pairing into degree 3. Thus \(S_3/J_3\) identifies with \(A\), the images of quadrics form the dimension-five space \(A_{\le2}\), and any nonzero functional \(\lambda\) annihilating \(A_{\le2}\) gives a nondegenerate pairing \((u,v)\mapsto\lambda(uv)\) on \(A\): pair the initial filtered class of \(u\) with a class of complementary degree in the associated graded socle. In particular \(\lambda\) is nonzero on the socle of each local curvilinear factor; otherwise that local socle annihilates the entire pairing.

Let \(L_a=\ell_a/w\) in \(A\), and \(T_a\) be its six-dimensional multiplication operator. Generically \(L_a\) is invertible (avoid the finitely many support lines). The annihilator of \(L_a A_{\le2}\) is then spanned by \(\lambda\circ T_a^{-1}\). Hence
\[
 v(a)=\lambda\circ\operatorname{adj}(T_a)
\]
in the dual of \(A\) is proportional to the Hessian quintic vector under one fixed linear identification. Both vectors have degree five, the Hessian vector is primitive, so the proportionality is a nonzero constant, as before.

A support point with local tangent-space dimension at least 2 is impossible. For every parameter \(a\) on its dual line, the element \(L_a\) is in the local maximal ideal and the local quotient by this element has dimension at least 2 (at most one tangent direction is killed). Thus \(T_a\) has corank at least two along that whole line. Its adjugate vanishes there, contrary to the gcd-1 conclusion. Therefore each local factor is \(K[t]/t^{m_i}\) at its support point \(p_i\).

On the dual line \(L_i(a)=0\) of \(p_i\), away from other support lines, \(T_a\) is invertible on the other local factors. At factor \(i\), write \(L_a=L_i(a)+t D_i(a)+O(t^2)\). Its local adjugate on \(L_i=0\) is, up to a fixed sign, \(D_i^{m_i-1}\) times the map \(b\mapsto b(0)t^{m_i-1}\): this is the unique possibly nonzero maximal minor of the triangular nilpotent multiplication matrix. The other blocks in the full adjugate vanish there, and the complementary determinants are \(\prod_{j\ne i} L_j(a)^{m_j}\). Since \(\lambda\) is nonzero on the local socle, the ordinary Hessian restricted to this line equals a fixed nonzero symmetric matrix times the binary quintic scalar
\[
 \Theta_i(a)=D_i(a)^{m_i-1}\prod_{j\ne i} L_j(a)^{m_j}\quad (L_i=0),
\]
up to nonzero constant. If \(m_i\ge2\), \(D_i=0\) meets \(L_i=0\) at the parameter representing the tangent line to the local curvilinear scheme; it is a distinct linear condition because the local scheme embeds immersively to first order. The \(m_i=1\) tangent factor is absent. All other zeros into this formula are at the secants from \(p_i\), counted with multiplicity.

**Line integrability.** If one such scalar \(\Theta_i\) has at least two distinct roots on its parameter line, the Hessian could not come from reduced \(F\). Choose coordinates \(X,Y,Z\) where this line is \(Z=0\). The tangential Hessian of the binary \(F|_{Z=0}\) is \(\Theta_i\) times a constant 2×2 symmetric matrix \(B\). Commutation of first derivatives of these entries gives
\(B_{11}\Theta_{i,Y}=B_{12}\Theta_{i,X}\) and
\(B_{12}\Theta_{i,Y}=B_{22}\Theta_{i,X}\).
If \(B\) is invertible the quintic scalar is constant, impossible; if \(B\) has rank 1 the gradient of the scalar is in a fixed line, so the homogeneous scalar is a pure fifth power, again impossible. Thus \(B=0\), \(F|_{Z=0}=0\) by homogeneity, and \(F=ZG\). Now its mixed normal/tangential Hessian entries restrict to the gradient of \(G|_{Z=0}\), also proportional to \(\Theta_i\) with constant vector. If that vector is nonzero, the mixed derivative identity for this binary gradient again says the scalar is a pure fifth power. Thus the gradient is zero and \(G|_{Z=0}=0\), giving \(Z^2\mid F\), contrary to reducedness.

## 3. All support configurations except one curvilinear point

If \(R\) is smooth and there are at least three distinct support points, any one support line has two different secant zeros: three distinct points of a nonsingular conic are noncollinear. If there are precisely two support points, at least one has multiplicity \(\ge2\), so its conic tangent and one secant give distinct zeros. The smooth-conic single-support case is handled below.

If \(R\) consists of two distinct lines, call their crossing the node. When the node is absent and both lines carry their three scheme points counted with multiplicity, take a support point on one line. The scalar zero at the dual point of its own component has multiplicity \(2\): the other local multiplicities on that component total \(3-m_i\), with tangent factor \(m_i-1\). The secant to a support point on the other line gives a second zero. When the node is present and both components have off-node support, take one off-node point; its secant to the node and to an off-node point on the other component gives two distinct zeros. If only one component has off-node support, the order of \(f\) on the no-away component is 3. Curvilinearity at the node (already forced) requires \(f\) to have order 1 on the other component, since otherwise both first differential coefficients vanish. The node has length 4 and tangent along the no-away component: solve the transverse coordinate by the linear term of \(f\). Its scalar therefore vanishes at that tangent parameter as well as at the secant to any off-node point on the opposite component. If no off-node support at all, both orders are 3 and the node has local tangent dimension two, already impossible.

If \(R\) is a doubled line and there are at least two support points, some root of the restricted cubic on the underlying line is simple. At that point the local scheme is length two and tangent transverse to the line, because the tangential derivative of \(f\) is nonzero. Its scalar has the tangent zero and the distinct secant zero given by the underlying line. If there is exactly one support point and its tangent dimension is two, it is already forbidden. The remaining curvilinear double-line single-support case is handled now.

## 4. One support point: two explicit normal forms

If \(R\) is smooth, choose a standard conic parametrization at the single support giving \(L_a(t)=X+Yt+Zt^2\) in \(A=K[t]/(t^6)\) (these are parameter coordinates). If \(R\) is a doubled line, use affine point coordinates \(u,v\) with line \(v=0\). The cubic has restriction of order three at the root; curvilinearity means its transverse first derivative is nonzero. It gives \(v=\alpha u^3+\beta u^4+\gamma u^5\bmod u^6\), with \(\alpha\ne0\), and \(v^2=0\) cuts length six. Rescale to \(\alpha=1\). A projective change
\[
 u'=(u+e v)/(1+b u),\qquad v'=v/(1+b u)
\]
takes the latter two coefficients to \(\beta'= \beta+2b,\ \gamma'=\gamma+3b^2+3b\beta-3e\), as follows by substituting \(u=u'+b u'^2+(b^2-e)u'^3+\cdots\). Choose \(b,e\) making both 0. The normal form is therefore \(A=K[t]/t^6,\ L_a(t)=X+Yt+Zt^3\). These coordinate changes are projective linear in the point coordinates, hence act by linear changes of the parameter coordinates and preserve Hessian integrability.

In either case the Hessian entries span the same subspace \(U\) as the six Taylor coefficient polynomials of \(X^6/L_a(t)\bmod t^6\): multiplication has determinant \(X^6\), and the Frobenius pairing \(\lambda\) identifies \(A\) with its dual by a fixed invertible linear map. In the smooth-conic case a basis \(s_0,\ldots,s_5\) of \(U\) is
\[
 X^5,\quad -X^4Y,\quad X^3Y^2-X^4Z,\quad -X^2Y^3+2X^3YZ,\quad
 XY^4-3X^2Y^2Z+X^3Z^2,\quad -Y^5+4XY^3Z-3X^2YZ^2 .
\]
Give \(X,Y,Z\) weights \(0,1,2\); these basis elements have weights \(0,\ldots,5\). For \(G=F_{ZZ}\in U\), \(\partial_X G\in \partial_Z U\) by integrability. The latter space has the respective weight \(0,1,2,3\) basis
\[
 -X^4,\quad 2X^3Y,\quad -3X^2Y^2+2X^3Z,\quad 4XY^3-6X^2YZ.
\]
Thus components \(s_4,s_5\) of \(G\) vanish because their \(X\)-derivatives are nonzero in weights 4 and 5; components \(s_2,s_3\) vanish because their \(X\)-derivatives are not proportional to those weight 2 and 3 lines. Write \(G=c_0X^5+c_1X^4Y\). Now \(\partial_Z F_{XZ}=\partial_X G\) forces the components of \(F_{XZ}\) in weights 2 and 3 to be \(-5c_0s_2\) and \(2c_1s_3\). Likewise \(\partial_Z^2 F_{XX}=\partial_X^2G\) forces components of \(F_{XX}\) in weights 4 and 5 to be \(10c_0s_4\) and \(-2c_1s_5\). In \(\partial_Z F_{XX}=\partial_X F_{XZ}\), weight 2 coefficients of \(X^2Y^2\) would be \(-30c_0\) versus \(-15c_0\); weight 3 coefficients of \(XY^3\) would be \(-8c_1\) versus \(-4c_1\). Thus \(c_0=c_1=0\), so \(F_{ZZ}=0\), contrary to 2-conciseness.

For the doubled-line normal form the basis is
\[
 X^5,\quad -X^4Y,\quad X^3Y^2,\quad -X^2Y^3-X^4Z,\quad
 XY^4+2X^3YZ,\quad -Y^5-3X^2Y^2Z .
\]
Use weights \(0,1,3\); again the six weights are \(0,\ldots,5\). All are \(Z\)-linear and \(\partial_Z U\) lives in weights \(0,1,2\). As before, \(\partial_X G\in\partial_Z U\) forces \(G=F_{ZZ}\) to have just weights \(0,1,2\), since each higher weight basis element has nonzero \(X\)-derivative. Hence \(G\in\langle X^5,X^4Y,X^3Y^2\rangle\). But \(\partial_X^2G=\partial_Z^2F_{XX}=0\), and this forces \(G=0\). Again contradiction.

This exhausts all conic ranks and support cases and proves the stated reduced cubic-kernel gate. The load-bearing gcd 1 need not hold for nonreduced \(F\); and the line argument explicitly uses reducedness even when gcd 1 happens to hold. No implication for higher primitive degree is claimed here.
