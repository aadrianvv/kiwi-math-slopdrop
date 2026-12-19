# A low-Hessian proof of the known exact quartic Gorenstein minimum

Let \(K\) be any field of characteristic zero. Write \(f(r)\) for the least middle entry in the Hilbert vector \((1,r,h,r,1)\) of a standard graded Artinian Gorenstein \(K\)-algebra of socle degree four. Then \(f(1)=1\). For \(r\ge2\), write uniquely
\[
 r=m+\binom{m+2}{3}+t,\qquad m\ge1,\qquad 0\le t\le \binom{m+2}{2},\qquad C=\binom{m+1}{2}.
\]
For \(t\ge2\) let \(b=\min\{j\ge1:\binom{j+1}{2}\ge t-1\}\). The exact answer is
\[
 f(r)=2C+
 \begin{cases}
 t,&0\le t\le2,\\
 2b-1,&t\ge3,\quad t=\binom b2+2,\\
 2b,&t\ge3,\quad t>\binom b2+2.
 \end{cases}                                                            \tag{1}
\]
Every integer from this minimum through \(\binom{r+1}{2}\) occurs. No higher socle degree is asserted.


**Repository priority.** The exact numerical classification is already in [R401 on main](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md), for a wider range of degrees and fields. This is an independent proof for quartics in characteristic zero and an explicit evaluation of that classification's colex formula, not a new solution to Stanley's question. To see the agreement, set \(q=b_2(M)\), \(a=b_1(M)\) in R401 with \(i=1,j=2,d=4\). Then \(a\) is the smallest integer with \(\binom{a+1}{2}\ge q\), and at fixed feasible \(q\) the largest permissible \(M\) is \(\min\{M(q),r-a\}\), where \(M(q)\) is Macaulay growth. For \(q\le C\) the drop \(a+M(q)-2q\) is nondecreasing: between binomial blocks \(M\) increases by at least two, and on entering a new block the increase of one is paired with an increase of one in \(a\). Thus the least candidate there is \(2C+t\). For \(q=C+j>C\) the feasibility condition forces \(a=m+1\), \(1\le j\le b\), and \(M(q)=\binom{m+2}{3}+\binom{j+1}{2}\). Among complete groups \(j<b\), the best is \(j=b-1\), giving additive offset \(2b-3+t-\binom b2\) if such a group exists. The final partial group \(j=b\) gives offset \(2b\). Together with \(2C+t\) and the cases \(t\le2\), these are exactly (1).

**Original question and priority.** [Stanley, *Hilbert Functions of Graded Algebras* (1978), p. 71](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=15) explicitly asks for this least integer for each positive codimension. The related asymptotic conjecture \(f(r)\sim (6r)^{2/3}\) was already proved by [Migliore–Nagel–Zanello, Theorem 9 (2008)](https://arxiv.org/pdf/math/0609414#page=5). [Zanello, arXiv:0705.0806, Corollary 2.4](https://arxiv.org/pdf/0705.0806#page=7) proved the interval property and explicitly identified determination of all \(f(r)\) as the missing step in the full classification. [Migliore–Zanello, Theorem 3.2](https://academicweb.nd.edu/~jmiglior/MZ3-unimodal.pdf#page=6) classified \(r\le17\); [Bezerra–Gondim–Ilardi–Zappalà (2024), §4.1](https://link.springer.com/article/10.1007/s13398-023-01523-6) give further small cases and bounds, notably \(f(24)=20,f(25)=21,f(40)=30\), and \(41\le f(62)\le42\). Formula (1) agrees with all of these, and gives, for example, \(f(21)=19,f(22)=f(23)=20,f(62)=42\).

[Ilardi's Conjecture 10 in the 2020 Oberwolfach report](https://ems.press/content/serial-article-files/46866#page=52) is the triangular \(t=0\) part; Bezerra et al. Conjecture 2.6 also asks its analogue in higher socle degree. [Capasso arXiv:2502.13276v3, Theorem 5.9](https://arxiv.org/pdf/2502.13276v3#page=21) claims unrestricted full-Perazzo minimality at the full-Perazzo codimensions, not an all-codimension formula; its proof status is discussed in the [separate quartic triangular-codimension theorem and rigidity](ilardi-full-perazzo-quartic-minimality-and-rigidity.md). The earlier [within-two estimate](ilardi-quartic-all-codimensions-within-two.md) leaves a one- or two-integer uncertainty in most blocks. The distinct ingredient of this proof is §3, a low-Hessian dichotomy on the cubic coefficient system of a quartic. It recovers the exact known numerical bound without invoking the general pencil classification.

## 1. Rank bounds and the cubic coefficient system

We may extend scalars to an algebraic closure for the lower bound. Let \(A\) have the indicated Hilbert vector, represented by a homogeneous quartic inverse system \(F\) under ordinary differentiation. Write \(V=A_1\). Conciseness means its first directional derivatives are independent. Choose a general \(e\in V\) with
\[
 k=\operatorname{rank}(e:V\to A_2),\qquad \ell=\operatorname{rank}(e^2:V\to A_3),\qquad W=\ker(e:V\to A_2),\qquad c=\dim(WV).
\]
Here and below rank of a general map is its maximal rank. Products into the socle give perfect pairings. For \(w\in W\) and \(x\in V\), apply the rank bound \(k\) to \(e+zx\), and compare the coefficient of \(z\) in the wedge of its images of \(w\) and \(k\) vectors having independent images under \(e\). This gives \(xw\in eV\). Also \(WV\subset(eV)^\perp\), since \(eW=0\). The restriction of the \(A_2\) form to \(eV\) has rank \(\ell\): pulling it back via \(e:V\to eV\) gives the pairing with \(e^2\). Thus
\[
 c\le \min(k-\ell,h-k).                                                   \tag{2}
\]
Multiplying \(WV\subset eV\) by \(W\) gives zero, so \(W^2V=0\). Since \(V\) generates the algebra, the perfect pairing in degree two gives \(W^2=0\).

Choose dual coordinates so that the \(s=r-k\) directions in \(W\) are the differentiations in \(X_1,\ldots,X_s\), and the rest are the differentiations in the \(k\) variables \(Y\). Because \(W^2=0\), the quartic is
\[
 F=\sum_{i=1}^{s} X_i G_i(Y)+G_0(Y).
\]
The coefficient cubics \(G_i\) are independent; put \(Q=\operatorname{span}(G_i)\). Its first derivative span \(D(Q)\) has dimension \(c\), by the identification of \(A_2\) with the second derivative space of \(F\). Let \(M(j)=j^{\langle2\rangle}\) be the degree-two Macaulay growth: \(M(0)=0\), and \(M(\binom u2+v)=\binom{u+1}3+\binom{v+1}2\) for \(u\ge2\), \(0\le v<u\). In particular \(M(j+1)\ge M(j)+1\). The apolar quotient annihilating the whole cubic space \(Q\) has entries \(c,s\) in degrees two and three, so Macaulay's theorem gives \(s\le M(c)\).

Let \(a\) be the generic Jacobian rank of \(Q\), viewing gradients as covectors in the \(Y\) variables. The ordinary Hessian of \(F\) evaluated at \(e\) up to a nonzero constant represents \(e^2:V\to A_3\) via the perfect pairing; its generic rank is \(\ell\). Its off-diagonal \(X,Y\) block is the Jacobian of \(Q\), while the \(X,X\) block is zero. Consequently \(\ell\ge2a\). More explicitly, for an off-diagonal block \(J\) of rank \(a\), a symmetric matrix with blocks \(0,J; J^T,B\) has rank \(2a+\operatorname{rank}(B|_{\ker J})\). Choose bases for the \(a\) independent rows and columns of \(J\), then eliminate those paired rows and columns; the restriction to \(\ker J\) is unchanged because the bottom-right block of the inverse of \(\bigl(\begin{smallmatrix}0&J_0\\J_0^T&B_0\end{smallmatrix}\bigr)\) is zero.

We use the following elementary characteristic-zero bound:
\[
 \dim Q\le\binom{a+2}{3}.                                                 \tag{3}
\]
If \(Q\ne0\), choose a general point \(y\) whose image under \(q=(G_1,\ldots,G_s)\) is nonzero and where the differential has rank \(a\). Its radial direction has nonzero image by homogeneity. Extend that direction to an \(a\)-dimensional vector subspace through \(y\) on which the differential still has rank \(a\). The closure of the image of its restriction has dimension \(a\), the dimension of the full image closure, by the characteristic-zero Jacobian criterion. Both closures are irreducible, so they coincide. Thus the restrictions of the coefficient cubics to this subspace remain independent; otherwise the full image would be in a proper linear hyperplane. This gives (3); if \(a=0\), all the cubics are zero. The same argument applies to any subspace of homogeneous cubics.

## 2. Numerical rank envelope

Put
\[
 r_m=m+\binom{m+2}{3},\quad k_*=C+m,\quad c_*=\binom m2=C-m,\quad
 N'=\binom{m+1}{3}=M(c_*),\quad \delta=h-2C .
\]
Then \(r_m=k_*+N'\), and \(r=r_m+t\). If \(s\le N'\), then \(k\ge k_*+t\). From (2) and Macaulay, \(r\le k+M(h-k)\); the right-hand side is nonincreasing in integer \(k\). Hence if \(c_*+\delta-t\ge0\),
\[
 r\le k_*+t+M(c_*+\delta-t).
\]
This forces \(\delta\ge t\), by strict increase of \(M\). If \(c_*+\delta-t<0\), the required \(k\) already exceeds \(h\). In particular this case always applies when \(a\le m-1\), by (3).

If \(\ell\ge L\), then instead
\[
 r\le k+M(\min\{k-L,h-k\})\le
 \left\lceil\frac{h+L}{2}\right\rceil+M\!\left(\left\lfloor\frac{h-L}{2}\right\rfloor\right).          \tag{4}
\]
Indeed feasibility requires \(L\le k\le h\). Up to the crossing the expression increases, and after the crossing it is nonincreasing; if \(h-L\) is odd, the right central argument has the same Macaulay term and bigger \(k\) than the left one. With \(L=2m\), this gives
\[
 t\le \lceil\delta/2\rceil+M(c_*+\lfloor\delta/2\rfloor)-M(c_*).
\]
Combined with the \(a\le m-1\) case when \(\ell<2m\), this excludes \(\delta<0\) for every \(t\), and \(\delta<t\) for \(t=0,1,2\). In particular the smallest \(r\) blocks, including \(m=1\), cause no exceptions.

## 3. Low Hessian rank forces the additive cost

We prove that if \(t\ge3\) and \(\ell\le2m+1\), then \(h\ge2C+t\). By (3) and §2 we may assume \(a=m\) and \(s>N'\).

We use polynomial rank-one factoring twice. A nonzero matrix of polynomial columns having rank one over the rational function field is of the form \(g(f_i)_i\), with \(g\) a primitive polynomial column: divide any nonzero column by the gcd of its entries. Every column is a rational multiple of \(g\), and primitivity forces the multiplier to be polynomial, since a prime of its reduced denominator would divide every entry of \(g\). If the matrix is symmetric, applying the same argument to the multiplier vector yields the form \(fgg^T\). For homogeneous columns of fixed degree these factors are homogeneous, allowing zero entries.

**Case I: the coefficient cubics use exactly \(m\) essential variables.** In coordinates \(Y=(u,z)\), with \(u\) the \(m\) essential variables, write \(F=\sum X_iG_i(u)+G(u,z)\). The Jacobian block in \(u\) has full column rank \(m\); the Hessian block formula in §1 gives
\[
 \ell=2m+\operatorname{rank}(G_{zz}).
\]
Thus the polynomial matrix \(G_{zz}\) has rank at most one. If it is zero, all residual \(z\)-derivatives of \(F\) are cubics in \(u\). If \(G_{zz}=fgg^T\ne0\), all entries have degree two, so the primitive vector \(g\) is constant or linear. If it is constant, after a linear change in \(z\) at most one \(z\)-direction is active in the \(z\)-Hessian. In these two cases, there are at least \(s+(k-m)-1=r-m-1\) independent pure \(u\)-cubics from all \(X\)-directions and the inactive \(z\)-directions. Independence follows from conciseness. Since \(r-m-1=\binom{m+2}3+t-1>\binom{m+2}3\), this is impossible.

For linear \(g\), \(f\) is a nonzero constant. Make constant invertible changes of the \(z\) coordinates so that \(g_1,\ldots,g_q\) are independent linear forms and the remaining entries zero; \(q\ge2\) because \(g\) is primitive. Write \(B_{ij}=\partial_{z_j}g_i\). For distinct active \(i,j\), equality of third partial derivatives gives
\[
 2B_{ij}g_i=B_{ii}g_j+B_{ji}g_i.
\]
Thus \(B_{ii}=0\) and \(2B_{ij}=B_{ji}\); reversing the roles gives both off-diagonal entries zero. For inactive \(j\), the same identity gives \(B_{ij}=0\) for active \(i\). Hence \(g\) depends only on \(u\), so \(q\le m\). Changing the \(u\) basis, its active entries are \(u_1,\ldots,u_q\). Integration of the \(z\)-Hessian shows that
\[
 G=\frac f2\left(\sum_{i=1}^q u_i z_i\right)^2
    +\sum_j z_j H_j(u)+H_0(u).
\]
Let \(L\) denote all \(X\) coordinates together with the inactive \(z\) coordinates. The derivatives in \(L\)-directions are \(r-m-q=\binom{m+2}3+t-q\) independent pure \(u\)-cubics. In particular \(q\ge t\). They exceed \(M(C-1)=\binom{m+2}3-m\) in number, so their first derivatives span the full \(C\)-dimensional pure \(u\)-quadratic space.

Now restrict the symmetric middle catalecticant of \(F\) to three sets of order-two operators: \(C\) suitable independent linear combinations of \(L u\) pairing invertibly with all \(C\) operators \(u u\), then the \(u u\) operators, then the \(q^2\) operators \(u_i z_j\) with both indices active. The first block pairs to zero with itself and with the third block, since the quartic terms bearing \(L\) are all linear in \(L\) and otherwise in \(u\) only. The block matrix is \(0,B,0;B^T,D,E;0,E^T,H\) with \(B\) invertible. Eliminating the first two blocks does not change \(H\), by the inverse-block observation in §1. The restricted \(H\) is nonsingular: the only term that can pair two operators of the third type is \(f(\sum u_i z_i)^2/2\), whose mixed second derivative is
\[
 \partial_{u_i}\partial_{z_j}F
 =f\left(u_j z_i+\mathbf1_{i=j}\sum_{\nu=1}^q u_\nu z_\nu\right)
 \quad\text{modulo terms not bearing an active }uz.
\]
This is transposition on off-diagonal matrix units and the identity plus the all-ones matrix on diagonal units (up to \(f\)); none is singular in characteristic zero. Hence \(h\ge2C+q^2\ge2C+t\).

**Case II: more than \(m\) essential variables in \(Q\).** Write \(s=N'+v\) with \(v>0\). The aim is
\[
 c\ge c_*+v,                                                            \tag{5}
\]
because \(h\ge k+c=r-s+c\) by (2).

Choose a general evaluation point \(x\) in the \(Y\) variables and write \(E=\mathrm{span}\{\nabla q(x):q\in Q\}\), an \(m\)-dimensional covector space; put \(U=E\cap x^\perp\). Here \(x^\perp\) denotes covectors zero on \(x\). Some \(q(x)\ne0\), so Euler's formula gives \(\dim U=m-1\). If \(Q_x=\ker(\partial_x:Q\to D(Q))\), then every gradient of any cubic \(q\in Q_x\) is in \(U\). In fact \(q\) is independent of the direction \(x\), hence \(\nabla q(x+\lambda y)=\lambda^2\nabla q(y)\) for any \(y\). Wedge it with the evaluations at \(x+\lambda y\) of \(m\) fixed gradients independent at \(x\); the rank bound forces the wedge identically zero. The coefficient of \(\lambda^2\) gives \(\nabla q(y)\in E\), and \(\partial_x q=0\) puts it in \(U\). This also implies \(q\in\mathrm{Sym}^3 U\).

If \(Q_x\) has generic Jacobian rank at most \(m-2\), then (3) gives \(\dim Q_x\le\binom m3\) and \(c\ge s-\dim Q_x\ge c_*+v\). Otherwise the gradients of \(Q_x\) span \(U\) at a general point. Choose coordinates split as \(U\oplus Z^*\) on the space of linear forms, denoting coordinates in them by \(u,z\). Since the total gradient rank is \(m\), the \(z\)-gradient columns of \(Q\) have generic rank at most one. Rank zero would make every cubic supported in \(U\). Factoring rank one, the columns are \(f_i g\); a constant \(g\) would make every cubic supported in \(U\) and one further linear direction, contrary to the hypothesis. Thus \(g\) is primitive homogeneous of degree one or two. Set \(Q_0=Q\cap\mathrm{Sym}^3 U\), the kernel of the \(z\)-gradient, and \(d_0=\dim(Q/Q_0)=\dim\operatorname{span}\{f_i\}\). Since \(\dim Q_0\le N'\), \(d_0\ge v\).

If \(d_0=1\), then \(v=1\) and \(Q_0=\mathrm{Sym}^3U\), so it already gives all \(c_*\) pure \(U\) quadrics. A cubic outside \(\mathrm{Sym}^3U\) has a derivative outside \(\mathrm{Sym}^2 U\): a monomial bearing a \(z\) has some first derivative still bearing a \(z\), with no cancellation from another monomial for that fixed derivative. Thus (5) holds. This case includes \(\deg g=2\), for then the multipliers are constants.

Assume \(d_0\ge2\). Then \(g\) and the multipliers are linear. Regard \(g=\sum g_i\,dz_i\) as a one-form in the \(z\) variables, with coefficients in the full polynomial ring. Put \(T=\operatorname{span}\{f_i\}\). For every \(f\in T\), \(d_z(fg)=0\), because \(fg\) is the \(z\)-gradient of a cubic. Subtracting these closure identities after multiplication by the other multiplier gives
\[
 (h\,d_z f-f\,d_z h)\wedge g=0\qquad(f,h\in T).                         \tag{6}
\]
If the constant covectors \(d_z T\) span dimension at least three, three choices with independent \(z\)-differentials yield, over the rational function field, two independent covectors on the left of the wedge in (6), both proportional to \(g\), impossible. If \(0<\dim d_z T<d_0\), a nonzero multiplier \(f\) with \(d_z f=0\) forces \(d_zg=0\); then a multiplier with \(d_z h\ne0\) forces \(g\) into a constant direction, also impossible. The only other nonzero possibility is \(\dim d_zT=d_0=2\). Take its two basis multipliers as \(z_1,z_2\), changing the complementary coordinates but not \(U\). By (6), primitivity and linearity, \(g\) is a nonzero constant times \(z_2dz_1-z_1dz_2\). But \(d_z(z_1(z_2dz_1-z_1dz_2))=-3z_1dz_1\wedge dz_2\ne0\). Thus \(d_zT=0\).

Consequently \(T\subset U\), \(d_0\le m-1\), and \(d_zg=0\). A homogeneous linear closed \(z\)-form integrates to a homogeneous quadratic \(P(u,z)\): its \(z,z\) coefficient matrix is symmetric and the \(u,z\) terms integrate linearly in \(z\). Each cubic is of the form \(f(u)P(u,z)+q_0(u)\) with \(f\in T\). Since \(d_0\ge2\), \(m\ge3\), and
\[
 \dim Q_0=N'+v-d_0>N'-(m-1)=M(c_*-1).
\]
Hence \(D(Q_0)=\mathrm{Sym}^2 U\) by Macaulay growth. We find at least \(d_0\) more independent derivatives modulo \(\mathrm{Sym}^2 U\). If \(P\) has a nonzero \(z^2\)-part, differentiate in a \(z\)-direction in which this part has a nonzero derivative \(\lambda(z)\). Modulo pure \(U\) quadrics the derivatives are \(f(u)\lambda(z)\), independent for a basis of \(T\). If \(P\) has no \(z^2\)-part, choose a nonzero coefficient \(\lambda(u)\) of some \(z_i\) in \(P\). Differentiate in a \(u\)-direction \(w\) with \(\lambda(w)\ne0\) and project to that \(z_i\)-coefficient. The resulting linear map is \(f\mapsto \lambda(w)f+f(w)\lambda\), injective: evaluation at \(w\) first gives \(2\lambda(w)f(w)=0\), then \(f=0\). The \(z\)-gradient is nonzero, so there is such an \(i\) in this second case. This gives \(c\ge c_*+d_0\ge c_*+v\), proving (5) and finishing the low-Hessian branch.

## 4. Sharp integer crossover and attaining quartics

Let \(t\ge3\). Then \(2\le b\le m+1\) and \(\binom b2+2\le t\le\binom{b+1}2+1\). In particular \(t\ge2b-1\), with \(t\ge2b\) unless \(t=\binom b2+2\). To disprove an entry below the proposed bound it is therefore enough to assume \(\delta<t\), which by §3 implies \(\ell\ge2m+2\). Equation (4) now gives
\[
 t\le 1+\lceil\delta/2\rceil+M(c_*-1+\lfloor\delta/2\rfloor)-M(c_*).     \tag{7}
\]
The right side increases with \(\delta\) on its feasible range. Evaluate it at \(\delta=2b-2\): using
\(M(c_*+j)-M(c_*)=\binom{j+1}2\) for \(0\le j\le m\), with \(j=b-2\), this gives \(t\le b+\binom{b-1}2=\binom b2+1\), impossible. Evaluation at \(\delta=2b-1\) gives \(t\le b+1+\binom{b-1}2=\binom b2+2\). Thus this latter value is possible only at the first offset in its group, exactly the lower bound in (1). When \(h<2m+2\) the high-rank branch is infeasible; otherwise the displayed Macaulay arguments are nonnegative.

For the upper bounds we use quartics of the form \(\sum X_i q_i(u)\) with independent coefficient cubics spanning all essential \(u\)-directions. The middle rank is exactly \(2\dim D(\operatorname{span}(q_i))\): the \(X u\) operators give the pure derivative space, the two-\(u\) operator image is its transpose under the apolar pairing, and two \(X\)-derivatives vanish. The full cubic monomial basis on \(m\) base variables gives the full Perazzo quartic of codimension \(r_m\) and middle rank \(2C\). Appending any number of independent one-variable quartics increases both codimension and middle rank by that number; this settles \(t\le2\).

For \(t\ge3\), keep all the old cubics and add \(t-1\) cubic monomials bearing a new base variable \(z\), which gives codimension \(r_m+t\). If \(b\le m\), choose these among \(zu_i u_j\) for \(1\le i\le j\le b\): the only extra derivative directions beyond the old quadrics are among \(zu_i\) with \(i\le b\). If \(b=m+1\), choose from all \(\binom{m+2}2\) cubics bearing \(z\); their extra quadratic derivatives lie in the \(m+1\) dimensional space of \(z\) times a base linear form. The full system remains concise, since the original cubics detect all \(u\)-directions and one added monomial detects \(z\). This gives \(h\le2C+2b\). At the first offset \(t=\binom b2+2\), instead take exactly the \(\binom b2\) additional cubics \(zu_i u_j\) for \(1\le i\le j\le b-1\), so the codimension is \(r_m+t-1\) and middle rank \(2C+2(b-1)\); every added \(zu_i\) is present by differentiation of \(zu_i^2\). Append one independent one-variable quartic to reach \(h=2C+2b-1\). All attaining quartics have coefficients in the ground field.

For completeness, the known interval assertion has a short direct argument here. A rank-\(h\) middle catalecticant with \(h<\binom{r+1}2\) has image omitting the square of some linear form \(L\), since such squares span the quadratic dual space. Adding a nonzero multiple of \(L^4\) is a symmetric rank-one update by a vector outside the image, so raises the rank exactly by one (take the vector as one basis element complementary to the old image, after putting the old symmetric pairing into nonsingular-plus-zero block form). Choosing the scalar outside a finite set preserves conciseness by a nonzero first-derivative minor. Iterate over the infinite field \(K\). This proves the claimed classification, with the interval step already credited to Zanello and the exact bottom given by (1).
