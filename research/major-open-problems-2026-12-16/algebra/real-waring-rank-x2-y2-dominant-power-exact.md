# Exact real Waring rank of \(x^2y^2z^B\) for \(B\ge10\)

Research proof, 19 December 2026.

**Theorem.** With signed real coefficients allowed,
\[
\operatorname{rk}_{\mathbb R}(x^2y^2z^B)=4B+4\qquad (B\ge10).
\]
The upper bound \(4B+4\) holds already for \(B\ge3\). The lower proof excludes all competing nonconcurrent apolar quartics, not only decompositions on the four lines used in the upper bound. No claim is made for exact ranks with \(3\le B\le9\), or for rational rank beyond the prior bounds.

The real monomial rank problem is treated in [Carlini–Kummer–Oneto–Ventura, 2017, §3](https://arxiv.org/abs/1602.01151) and surveyed in the [Hitchhiker's Guide, §6.5](https://www.mdpi.com/2227-7390/6/12/314). [Han–Moon, Theorem 1.1 and Remark 3.22](https://arxiv.org/pdf/2101.02911) give \(4B+5\) over both \(\mathbb R\) and \(\mathbb Q\). [Shitov, July 2026](https://www.researchgate.net/publication/408621831_Computing_the_real_Waring_rank_of_xyz2_with_GPT-55) gives exact real rank \(13\) at \(B=2\), using a different cubic argument. The preceding [dominant-exponent analysis](real-waring-ternary-dominant-exponent.md) gives \(4B+3\) as lower bound for \(B\ge10\), and determines the leading coefficient for every fixed ternary exponent pair. The new steps are the exact four-direction upper construction and the real-root obstruction on the full extremal apolar-curve locus. A targeted search for the exact \(x^2y^2z^B\) formula, including later sources and the campaign index, found no matching theorem.

## 1. Four-direction upper construction

Set \(D=B+4\), \(C=2!2!B!/D!\). Choose the four slopes
\[
 t_1=1-\varepsilon,\quad t_2=1+\varepsilon,\quad t_3=2,\quad
 t_4=-(5-\varepsilon^2)/4
\]
for small positive \(\varepsilon\), and set \(p(t)=\prod_i(t-t_i)\), \(S=\sum_i t_i\). Their second elementary symmetric function is zero and \(S>\max_i t_i\). Put
\[
 \beta_i=C\,\frac{t_i-S}{p'(t_i)},\qquad K_i=\frac1{S-t_i}.
\]
The \(t^2\) coefficient of the \(i\)-th Lagrange basis polynomial of degree three is \((t_i-S)/p'(t_i)\); the remainder of \(t^4\) modulo \(p\) has zero \(t^2\) coefficient. Consequently
\[
 \sum_i\beta_i t_i^j=C\,\mathbf 1_{j=2}\quad(0\le j\le4),\qquad
 \sum_i\beta_iK_i t_i^j=0\quad(0\le j\le2).
 \tag{1}
\]
The latter follows by extracting the \(t^3\) coefficient of the degree-three interpolant, since \(\beta_i K_i=-C/p'(t_i)\).

For each \(i\), choose \(B+1\) distinct real \(z_{ij}\), symmetric about zero, including zero exactly when their number is odd. Scale their magnitudes to \(\sum_j z_{ij}^2/2=K_i\). Choose the unique coefficients \(w_{ij}\) with \(\mu_{ik}=\sum_jw_{ij}z_{ij}^k=\beta_i\mathbf 1_{k=B}\) for \(0\le k\le B\). The monic equation with the \(z_{ij}\) as roots starts in degrees \(B+1,B-1,B-3\) with coefficients \(1,-K_i,\sum_{a<b}r_{ia}^2r_{ib}^2\), where \(r_{ia}>0\) are the positive nodes. The resulting recurrence gives
\[
 \mu_{i,B+1}=\mu_{i,B+3}=0,\quad
 \mu_{i,B+2}=K_i\beta_i,\quad
 \mu_{i,B+4}=c_iK_i^2\beta_i,\qquad
 c_i=\frac12+\frac{\sum_jz_{ij}^4}{(\sum_jz_{ij}^2)^2}.
\]
Because \(B+1\ge4\), at least two positive magnitudes can be distinct. Varying the largest squared magnitude relative to the others makes \(c_i\) vary strictly on a small interval (the derivative of \((a^2+T)/(a+R)^2\) is \(2(aR-T)/(a+R)^3>0\) for \(a\) larger than the other squared magnitudes, where \(R,T\) are their sums and squared sums). Thus an open interval of \(c_i\)'s is available, independent of \(K_i\).

Take an interior \(c_0\) and start all \(c_i=c_0\). The partial-fraction identity \(\sum_i((S-t_i)p'(t_i))^{-1}=1/p(S)\) shows that we can enforce
\[
 \sum_i c_i((S-t_i)p'(t_i))^{-1}=0
\]
by changing only \(c_1\) to \(c_0-c_0(S-t_1)p'(t_1)/p(S)\). This change tends to zero as \(\varepsilon\downarrow0\), since \(p'(t_1)\to0\) while \(p(S)\) stays away from zero. The choice remains in the admissible interval. The above equation is exactly \(\sum_i\mu_{i,B+4}=0\). Equations (1) and the moments now give, by coefficient comparison,
\[
 x^2y^2z^B=\sum_{i,j}w_{ij}(x+t_i y+z_{ij}z)^D.
\]

## 2. A shortest hypothetical decomposition lies on an apolar quartic

Use \(u,v,w\) for the dual variables, acting by differentiation, and set \(F=x^2y^2z^B\). If \(Z\) is the distinct projective node set of a real decomposition with nonzero coefficients (combine equal nodes first), its homogeneous ideal \(I\) is contained in \(J=(u^3,v^3,w^{B+1})\). In degree \(D\) the apolar coefficient functional, up to \(2!2!B!\), is \([u^2v^2w^B]\). Put \(O=(0:0:1)\). There is no nonzero form in \(I\) of degree at most three: the only possible cubics are \(a u^3+b v^3\), whose real locus is a single line through \(O\), and such a line is forbidden by \(I_1=0\).

Here are the specialized first-difference bounds used in the preceding analysis. Write \(H(j)=\dim(\mathbb R[u,v,w]/I)_j\), \(h(j)=H(j)-H(j-1)\) with \(H(-1)=0\). Modding out by a linear form nonzero on \(Z\) gives an Artinian quotient in two variables, so \(h(j)=j+1\) before its first drop and thereafter it is nonincreasing. Also, \(h(0),\ldots,h(3)=1,2,3,4\). We recall why \(h(j)\ge4\) for \(3\le j\le B-3\). A zero \(h(j)\) in \(1\le j\le B\) would make evaluation in degree \(j-1\) surjective, with individual separators. If \(O\in Z\), multiply its separator by a linear form vanishing simply at \(O\), giving a forbidden order-one element of \(I_j\). If \(O\notin Z\) and some separator is nonzero at \(O\), multiply it by a linear form zero at its own node but not at \(O\). If all separators vanish at \(O\), subtract their interpolation from a degree-\((j-1)\) form nonzero at \(O\). In either case we get an element of \(I_{\le B}\) nonzero at \(O\). A positive repetition \(h(j)=h(j+1)=e\le3\), with \(j\le B\), has \(j>e\) since \(h(3)=4\). By [Bigatti–Geramita–Migliore, Theorem 3.6](https://doi.org/10.1090/S0002-9947-1994-1272673-7), as formulated in [Migliore, Theorem 5.3](https://arxiv.org/pdf/math/0502145#page=18), the ideal generated through degree \(j\), over \(\mathbb C\), is the reduced union of a degree-\(e\) curve and isolated points off it. The ideal of the points on the curve, generated through degree \(j\), is the ideal of the curve. At \(O\) all these generators lie in the local \((u^3,v^3)\); thus \(O\) is on the curve (neither the unit ideal nor a reduced isolated point ideal is possible), and its reduced equation, real up to scalar, lies in \((u^3,v^3)\) in the affine chart \(w=1\). This forces a binary cubic \(a u^3+b v^3\). But the real points of \(Z\) on this curve are all on one line, contradicting the second BGM conclusion. Starting at any \(3\le j\le B-3\) with \(h(j)\le3\) would force a forbidden repetition or zero by \(j+3\).

For \(B\ge10\) put \(m=\lfloor D/2\rfloor\), \(m'=D-m\). Both are in \([4,B-3]\). Hence \(H(m)\ge4m-2\), \(H(m')\ge4m'-2\). The rectangular apolar catalecticant of these degrees has rank nine, by using the nine \(u^iv^jw^{m-i-j}\), \(0\le i,j\le2\), and their complementary partners. It is the product of the two evaluation matrices and an invertible diagonal coefficient matrix. Sylvester's rank inequality yields
\[
 |Z|\ \ge\ H(m)+H(m')-9\ \ge\ 4B+3.
 \tag{2}
\]
To finish it suffices to exclude equality. If \(|Z|=4B+3\), equality in the Hilbert bounds forces \(h(4)=4\), hence \(\dim I_4=1\). All nodes lie on the nonzero quartic
\[
 Q=A(u,v)w-P(u,v),\qquad A=a_1u^3+a_2v^3,\quad P\in(u^3,v^3)_4.
 \tag{3}
\]
If \(A=0\), the absence of cubic equations forces four distinct real directions through \(O\). For each line, differentiate \(F\) by the product of the other three defining linear forms. Its result is nonzero, since a binary apolar cubic cannot have three distinct real roots; it is a scalar times a binary monomial of degree \(B+1\) with exponents \(1,B\). Its rank is \(B+1\), for instance by [Blekherman–Sinn, Theorem 2.2](https://staff.math.su.se/shapiro/ProblemSolving/BleckSinn.PDF#page=8). Only nodes strictly on that line away from the others can contribute, so \(|Z|\ge4(B+1)\), a contradiction.

When \(A\ne0\), a real scaling and, if necessary, interchange of \(u,v\) (preserving \(F\) up to scalar) puts \(A(1,t)=t^3-1\) or \(t^3\). Write \(A,P\) also for their dehomogenizations, so that \(P=A M+L\) with \(\deg M,\deg L\le1\), since \(P\) has no \(t^2\) term. The only possible common factors in the homogeneous polynomials are:
* the single real linear factor \(u(t-1)\) or \(ut\), when \(\deg\gcd(A,P)=1\);
* the irreducible quadratic factor of \(t^3-1\), whose homogeneous real locus consists only of \(O\). The remaining quadratic in (3) also contains \(O\), so this case would put every node on a quadratic;
* a repeated real linear factor in \(t^3\), or all of \(A\), in which cases replacing the repeated part by its squarefree real linear factor, or the cubic \(A\) by its one real linear factor, puts every real node on a curve of degree at most three.
The latter two possibilities are forbidden. This leaves an irreducible quartic (\(\gcd(A,P)=1\)) or a real line plus an irreducible cubic. The real line case is addressed first.

## 3. The normalization and degree-count interpolation

We use the following elementary normalization calculation in both cases. If \(A_0,P_0\) are coprime homogeneous binary forms of degrees \(c,c+1\), with \(A_0(1,t)\) monic of degree \(c\), the curve \(A_0 w-P_0=0\) is irreducible and parametrized by \([u:v]\mapsto [u A_0:v A_0:P_0]\). Noncentral points correspond bijectively to slopes outside \(A_0=0\), including the possible slope at infinity. Denote by \(S_n\) the homogeneous binary degree-\(n\) polynomials (dehomogenized, polynomials of degree at most \(n\)). The image of degree \(E\) plane forms under this substitution is
\[
 V_E=\sum_{q=0}^E A_0^q P_0^{E-q} S_q\subset S_{(c+1)E}.
 \tag{4}
\]
The substitution kernel is the defining equation, by division in \(w\) over the fraction field followed by coprimality. For \(c-1\le k\le E\), the terms \(q\ge k\) in (4) span all of \(A_0^k S_{(c+1)E-ck}\). Indeed, starting with an element divisible by \(A_0^k\), for \(q=k,\ldots,E-1\) match the remaining quotient modulo \(A_0\) by a term \(P_0^{E-q}p_q\), \(p_q\in S_q\). The inverse of \(P_0\) modulo \(A_0\) exists and \(q\ge c-1\) is enough to represent every residue. Subtract and continue at order \(q+1\); the last quotient belongs to \(S_E\). Divisibility in this dehomogenized argument is equivalent to homogeneous divisibility because \(A_0\) has its full dehomogenized degree. We call reduction modulo \(A_0^k\) the order-\(k\) jet data; its dimension is \(ck\).

Suppose now that \(Q=lQ_3\) with \(l=v-u\) or \(v\), where \(Q_3=A_2 w-P_3\) is the remaining irreducible cubic and \(A_2=A/l\), \(P_3=P/l\). The same coordinate normalization as above gives \(A_2=u^2+uv+v^2\) or \(v^2\). In the first case \(A_2(\partial)(x^2y^2)=2(x+y)^2\), in the second it is \(2x^2\). Since \(lQ_3\) annihilates \(F\), \(Q_3(\partial)F\) is a binary form in \(U=x+y\) or \(U=x\) and \(z\), respectively, necessarily of shape \(2B U^2 z^{B-1}+\gamma U z^B\). It splits into real linear factors and is not a pure power. The Blekherman–Sinn theorem forces rank \(B+1\). Only nodes outside \(Q_3=0\) can contribute, so at least \(B+1\) nodes are on the line alone.

Consequently the decomposition of \(l(\partial)F\) obtained from the nodes off \(l=0\) has at most \(3B+2\) noncentral nodes on the cubic. Its degree is \(E=B+3\). For their distinct slopes let \(\Pi_C\) be the homogeneous product of the corresponding linear factors (including a factor for infinity if needed). It is invertible modulo \(A_2\). The functions \(\Pi_C S_{3E-\deg\Pi_C}\) can prescribe all eight jets modulo \(A_2^4\), since \(3E-\deg\Pi_C\ge7\). Prescribe the jets of the image of \(u^2v w^B\); this form has nonzero \(l(\partial)F\)-functional, since \([u^2v^2 w^B]\,l u^2v w^B=1\). Its image and the prescribed polynomial differ by a multiple of \(A_2^4\) which, by (4) with \(c=2,k=4\), lifts to terms with \(q\ge4\). These have zero \(l(\partial)F\)-functional, which is supported on \(q=3\). Therefore the prescribed polynomial lifts to a form vanishing at all the cubic nodes but with nonzero functional, contradiction.

## 4. Irreducible quartic: the jet equations

Here take \(c=3\), \(E=D\) in (4). The functional \(\tau\) on \(V_D\) is zero on all terms except \(q=4\), where it extracts the \(t^2\) coefficient of the factor \(p_4\in S_4\), since the equation \(Q\) is apolar. In particular it factors through the fifteen jets modulo \(A^5\), by (4) with \(k=5\).

If \(O\in Z\), the product \(\Pi_0\) for the other slopes has degree \(4D-14\), is invertible modulo \(A\), and \(\Pi_0 S_{14}\) can prescribe every jet modulo \(A^5\). Prescribe the image of \(u^2v^2 w^B\); its jets are divisible by \(A\). The interpolant lifts to \(V_D\) and has unchanged nonzero \(\tau\), as its difference from the prescribed image lifts to terms with \(q\ge5\). Its lift also vanishes at \(O\), because reduction modulo \(A\) of (4) is the constant \(w^D\) coefficient times \(P^D\), and the prescribed reduction is zero. This contradicts apolarity. Thus \(O\notin Z\).

Let \(\Pi\) be the homogeneous product for all \(4B+3=4D-13\) slopes. For a rational differential, write \(\operatorname{Res}_A\) for the sum of its residues at all complex roots of \(A\). For any function \(g\) regular at those roots,
\(\operatorname{Res}_A g(t)\,dt/A^k\) extracts the top coefficient of \(g\bmod A^k\) (degree \(3k-1\)), since \(A\) is monic. The subspace of jets corresponding to \(\Pi S_{13}\) is the kernel of
\[
 j\longmapsto\operatorname{Res}_A \frac{j}{\Pi A^5}\,dt.
\]
Indeed \(\Pi\) is invertible modulo \(A\), and \(S_{13}\) is exactly the missing-top-coefficient hyperplane in the fifteen-dimensional jet space. If a jet from \(V_D\) lies in this kernel, its representative in \(\Pi S_{13}\) is again in \(V_D\) by (4) with \(k=5\). This representative vanishes at every node, so \(\tau\) is zero. Thus on \(V_D\) the displayed functional is a nonzero scalar multiple of \(\tau\).

Set \(H=P^{B+1}/\Pi\), initially up to multiplication by a nonzero constant. The equations for \(q=4,3,2\) imply successively
\[
 H/P\equiv 1\pmod A,\qquad H\equiv L\pmod{A^2},\qquad
 H=L+A^3 R
 \tag{5}
\]
for a rational \(R\) regular at the roots of \(A\). To check them, the \(q=4\) equation is the nonzero multiple of \([t^2]p_4\), equal to the residue of \(p_4\,dt/A\) since \(A=t^3-1\) or \(t^3\) and \(\deg p_4\le4\). Nondegeneracy of the top-coefficient pairing in \(\mathbb R[t]/A\) gives the first identity after rescaling. The \(q=3\) equation pairs \(H\bmod A^2\) against all polynomials of degree at most three by the top-coefficient pairing modulo \(A^2\). Its annihilating remainder has degree at most one: if it had degree \(j\ge2\), multiply by \(t^{5-j}\) to detect the leading coefficient. The first equation identifies that linear remainder with \(L\). For \(q=2\), insert \(H=L+A^2 R_2\) in \(\operatorname{Res}_A H P p_2\,dt/A^3=0\). The \(L\) term has numerator degree at most seven and contributes zero, so \(R_2P\) pairs to zero with every residue modulo \(A\). Therefore \(R_2\equiv0\pmod A\).

The two remaining equations \(q=1,0\) similarly become
\[
 R L^2\equiv b_0\pmod A\quad\text{for a constant }b_0,\qquad
 \operatorname{Res}_A\frac{R P^3}{A^2}\,dt=0.
 \tag{6}
\]
For \(q=1\), the baseline term \(LP^2p_1\) has degree at most ten, hence contributes zero modulo \(A^4\); after substituting (5) the remainder \(RL^2\bmod A\) is orthogonal to \(1,t\). For \(q=0\), the baseline numerator \(LP^3\) has degree at most thirteen, leaving the second equation in (6). In all cases \(L\) is invertible modulo \(A\).

## 5. Nonnegative divisor witness

We construct a rational \(f\) with poles only at \(A=0\), finite at infinity, nonnegative on the rest of the real projective line, zero at every projective root of \(P\), and with at most six distinct real zeros. It will satisfy
\[
 \operatorname{Res}_A f\,(H'/H-L'/L)\,dt=0.
 \tag{7}
\]
When \(A=t^3\), (5) says \(H-L=O(t^9)\), so (7) holds for \(f=P^2/t^8\), which has all the required properties.

For \(A=t^3-1\), write \(L=a t+b\) and define
\[
 T(t)=\frac{(b t^2+a)^2}{3},\qquad f=\frac{P^2 T}{A^4},\qquad
 E_0=\frac{T A'-L^2}{A}=L^2+\frac{(b^2t-a^2)A'}3.
 \tag{8}
\]
The last equality follows by writing \(T=tL^2/3+A(b^2t-a^2)/3\). The bounds, nonnegativity and zero assertions follow immediately from (8), using the homogeneous degree-four version of \(T\) at infinity.

Here are the details of (7). Locally at each root of \(A\), the logarithm of \(H/L\), up to a constant, is \(A^3R/L+O(A^6)\). Integrating by parts in residues, the left side in (7) is the negative of
\[
 \operatorname{Res}_A \frac{R}{A^2}
       \left(A\frac{(P^2T)'}{L}-4\frac{P^2TA'}{L}\right)\,dt.
\]
Subtract the term \(-4RP^3/A^2\), whose residue is zero by (6). The resulting numerator in parentheses is divisible by \(A\), because \(P\equiv L\) and \(TA'\equiv L^2\pmod A\). It remains to evaluate the simple-pole residue of \(R D_1/A\), where
\[
 D_1=\frac{(P^2T)'}{L}-4\frac{P^2TA'/L-P^3}{A}.
\]
At a root \(\alpha^3=1\), use \(P=L+AM\), the definition of \(E_0\), and \(T'A'+TA''=2LL'+A'E_0\) there. This gives
\[
 \left.\frac{D_1}{L^2}\right|_{\alpha}
 =\left.\left(\frac{4L'}{A'}+6M-\frac{L A''}{(A')^2}-\frac{3E_0}{L}\right)\right|_{\alpha}.
\]
By (6) the residue sum is \(b_0\sum_{\alpha^3=1}D_1(\alpha)/(L(\alpha)^2 A'(\alpha))\). The first three terms vanish on summing: \(\sum \alpha=\sum\alpha^2=0\), \(A'=3t^2\), \(A''=6t\), and \(M,L\) are linear or constant. Finally
\[
 \sum_{\alpha^3=1}\frac{E_0(\alpha)}{A'(\alpha)L(\alpha)}
 =\sum_{\alpha^3=1}\frac{L(\alpha)}{A'(\alpha)}
  +\frac13\sum_{\alpha^3=1}\frac{b^2\alpha-a^2}{a\alpha+b}=0.
\]
The first term vanishes by degree. If \(a=0\) the second is a multiple of \(\sum\alpha\); otherwise divide the numerator by \(a\alpha+b\) and use \(\sum_{\alpha^3=1}(a\alpha+b)^{-1}=3b^2/(a^3+b^3)\), the logarithmic derivative of \(\prod_{\alpha^3=1}(a\alpha+b)=a^3+b^3\). The denominator is nonzero by coprimality. This proves (7).

Apply now the residue theorem on the projective line to \(f\,d\log(\Pi L/P^{B+1})\). The formal homogeneous degrees of \(\Pi L\) and \(P^{B+1}\) both equal \(4B+4\), so the logarithmic divisor uses the projective roots, including infinity even if \(L\) is constant in \(t\). At the poles of \(f\) the residue sum is zero by (7). Elsewhere \(f\) is regular and the residues are the divisor multiplicities times \(f\) evaluated there. All roots of \(P\) give zero. Hence
\[
 0=\sum_{\xi\in Z} f(t(\xi)) + f(t_L),
\]
where \(t_L\) is the real projective root of the homogeneous linear \(L\). All terms are nonnegative, yet the \(4B+3\) distinct real slopes cannot all lie among at most six real zeros. This contradiction disposes of the irreducible quartic and completes the lower bound.
