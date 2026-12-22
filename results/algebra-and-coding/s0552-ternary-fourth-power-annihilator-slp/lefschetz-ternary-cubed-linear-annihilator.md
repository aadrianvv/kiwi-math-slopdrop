# Strong Lefschetz for ternary Artinian Gorenstein algebras killed by a cube of a linear form

Proof-checked research draft, 17 December 2026. Priority of the broader non-complete-intersection class remains provisional. This is a different initial-degree-three case from apolarity to a reduced \((3,3)\) base.

**Theorem.** Let \(A=K[x,y,z]/I\) be standard graded Artinian Gorenstein in characteristic zero, of any socle degree \(d\). If the cube of a nonzero linear form in the polynomial ring belongs to \(I\), then \(A\) has the strong Lefschetz property. The case of a ternary complete intersection with a cubed linear form as a minimal generator is prior; the extension here removes the complete-intersection hypothesis. If that linear form itself dies, the algebra is binary; if its square dies, the quadratic-annihilator theorem applies. Below assume \(x^3=0\), \(x^2\ne0\) in \(A\).

Use the degree-\(d\) functional \(\Phi\) on \(T[x]/(x^3)\), \(T=K[y,z]\), and its top and middle binary functionals
\[
 \gamma(v)=\Phi(x^2v),\qquad \beta(v)=\Phi(xv)
\]
of degrees \(d-2,d-1\). The functional \(\gamma\ne0\). Write \(J_\gamma=(g,h)\) for its binary apolar complete intersection, with \(p=\deg(g)\le q=\deg(h)\), \(p+q=d\). In all degree formulas below a negative-degree piece is zero.

## 1. Identify the three central simple modules

For \(0\le j\le3\), let \(J_j\subset T\) be the preimage of the image of \((0:_A x^j)\) in \(A/(x)\), with \(J_0\) the kernel of \(T\to A/(x)\) and \(J_3=T\). The central simple modules of \((A,x)\), omitting zero quotients, are \(U_j=J_j/J_{j-1}\) for \(j=1,2,3\) (the order of naming is immaterial). The Harima–Watanabe criterion [Theorem 1.2](https://arxiv.org/abs/math/0612344) says that if these modules have the SLP, then \(A\) does. Also
\[
 \mathrm{Hilb}(A)=\sum_{j=1}^3 \mathrm{Hilb}(U_j)(1+t+\cdots+t^{j-1}).
 \tag{1}
\]
Indeed a homogeneous Jordan generator of length \(j\) for multiplication by \(x\) contributes its image to exactly the quotient \(U_j\), and its string starts in that degree and has \(j\) terms. This can be seen from any graded cyclic decomposition of the finite graded nilpotent \(K[x]\)-module \(A\). The classical binary SLP theorem applies to any shifted cyclic Artinian \(T\)-module.

By testing \(\Phi(x^2 u\,\cdot)\) against pure binary forms, \(J_2=J_\gamma\) and \(U_3=A_\gamma=T/J_\gamma\). More precisely a homogeneous \(u\in T_j\) belongs to \(J_1\) exactly if \(u\in J_\gamma\) and there exists \(v\in T_{j-1}\) with
\[
 \beta(u a)+\gamma(va)=0\quad(a\in T_{d-j-1}).
\]
These are the conditions that \(x(u+xv)\) pair trivially against the \(T\)-part and \(xT\)-part of the complementary piece; the \(x^2T\)-part already vanishes. The image of the binary catalecticant of \(\gamma\) from degree \(j-1\) is precisely the annihilator of \((J_\gamma)_{d-j-1}\). Thus solvability is equivalent to \(\beta(u(J_\gamma))=0\) in complementary degree. All products involving \(h\) and another element of \(J_\gamma\) have degree at least \(p+q=d>d-1\), so do not contribute to \(\beta\). Thus
\[
 J_1=(h)+g\,\operatorname{Ann}_T(\beta\circ g^2),\qquad
 U_2\simeq (T/\operatorname{Ann}_T(\beta\circ g^2))(-p),
 \tag{2}
\]
where \((\beta\circ g^2)(v)=\beta(g^2v)\). To see the module isomorphism, multiplication by \(g\) surjects from \(T\) to \(J_2/J_1\), with the grading shift \(p\); if \(g u\) belongs to \(J_1\), coprimality of \(g,h\) gives \(u\in \operatorname{Ann}(\beta\circ g^2)+(h)=\operatorname{Ann}(\beta\circ g^2)\). For the zero functional the annihilator is all of \(T\) and \(U_2=0\). In either case \(U_2\) has SLP.

The pairing on \(U_1\) is inherited from that on \((0:x)\) in degree sum \(d\), since \(U_1\) is its image in \(A/(x)\). It is perfect: in the Gorenstein pairing multiplication by \(x\) is self-adjoint in complementary degrees, so \((0:x)^\perp=xA\), and the radical of its restricted pairing is exactly \((0:x)\cap xA\). Every element of \(J_1\) is represented for pairing purposes by a homogeneous \(x\)-killed lift.

## 2. A cyclic first module, unless one explicit exceptional pattern occurs

Suppose first \(\beta\circ g^2\ne0\). It has binary socle degree \(d-1-2p\), so its apolar ideal has generators \(g_1,g_2\) with degrees summing to \(d+1-2p\). The three generators of \(J_1\), namely \(h,g g_1,g g_2\), have every distinct-pair degree sum greater than \(d\). Also \(2q>d\) because nonzero \(\beta\circ g^2\) requires \(p<q\). At most one of these three generators can have degree \(\le d/2\). Every other generator pairs trivially with itself and all multiples of each generator, by the degree bound, so it vanishes in the perfect pairing of \(U_1\). Thus \(U_1\) is zero or a shifted cyclic Artinian binary module, and all the central simple modules have SLP.

Suppose instead \(\beta\circ g^2=0\); then \(J_1=J_2=(g,h)\). Choose homogeneous \(x\)-killed lifts \(G,H\in A\) of the two generators. If \(p=q\), \(U_1\) is supported in a single degree, since any higher degree pairs with generators in degree \(p\) or above to degrees greater than \(d\). If \(p<q\), write
\[
 \eta=\Phi(GH),\qquad \Theta(v)=\Phi(G^2v)\quad(v\in T_{q-p}).
\]
The class of \(H\) can pair only with \(G\) itself, and all positive-degree multiples of \(H\) die. If \(\eta=0\), \(H\) dies too and \(U_1\) is cyclic. If \(\eta\ne0\) and \(\Theta\ne0\), the perfect pairing shows that \((U_1)_p\) and \((U_1)_q\) are both one-dimensional; a suitable multiple of \(G\) pairs nontrivially with \(G\), hence spans the top degree \(q\) and generates \(H\) in \(U_1\). Again \(U_1\) is cyclic. In each of these cases Theorem 1.2 applies.

The only remaining pattern is \(p<q,\ \eta\ne0,\ \Theta=0\), when \(U_2=0\) and \(U_1\) has precisely two one-dimensional grades, \(p\) and \(q\), with generators \(G,H\) and no nontrivial positive-degree multiples. This follows directly by testing all pairings with multiples of \(G,H\) and using perfection. Also **\(G^2=0\) in \(A\)**: its product with all binary complementary forms vanishes by \(\Theta=0\), and its products with \(x\)-multiples vanish because \(xG=0\).

## 3. Exact Hessian repair in the exceptional pattern

Formula (1) shows that the Hilbert function of \(A\) agrees with that of \(A_\gamma\otimes_K K[x]/(x^3)\) except at degrees \(p,q\), where it is larger by one. Consider the family of degree-\(d\) functionals \(\Phi_\varepsilon(x^j u)=\varepsilon^{2-j}\Phi(x^j u)\) for \(j=0,1,2\). For \(\varepsilon\ne0\) the algebras are all isomorphic to \(A\) by scaling \(x\) and the functional. At \(\varepsilon=0\) its algebra is the tensor product just named; it has SLP by binary SLP and the classical tensor-product preservation in characteristic zero (equivalently decompose the Lefschetz strings into tensor products of \(\mathfrak{sl}_2\) modules). For every centered stage \(i\ne p\) with \(i\le d/2\), the Hilbert ranks already agree, so a maximal-rank minor at \(\varepsilon=0\) remains nonzero for some \(\varepsilon\ne0\) and proves that stage for \(A\).

We directly prove full rank at \(i=p\). Here \(m=d-2p=q-p>0\), and degree \(p\) has dimension \(3p\): by (1), its top tensor term is \(p+p+(p-1)=3p-1\), plus the grade-\(p\) class of \(U_1\). This equals the dimension of \((T[x]/x^3)_p\), including \(p=1\) where \(T_{p-2}=0\). Choose a complement \(U\) to \(Kg\) in \(T_p\), and use the basis decomposition
\[
 U\ \oplus\ xT_{p-1}\ \oplus\ \big(x^2T_{p-2}\oplus KG\big).
 \tag{3}
\]
Replacing \(g\) by its lift \(G\) preserves the basis because the difference lies in the \(x\)-blocks.

Fix a binary \(L\) that is a nonzerodivisor modulo \(g\) and a strong Lefschetz element of \(A_\gamma\), simultaneous open conditions. For \(\ell=L+t x\) with arbitrary \(t\), the \(xT_{p-1}\) block pairs with itself by the nonsingular centered binary form \(\gamma(vv' L^m)\) in degree \(p-1\). It pairs trivially with the last group of (3), by \(x^3=0\) and \(xG=0\). The last group is also isotropic by \(x^3=0\), \(xG=0\), and \(G^2=0\).

It remains to see that the first and last groups pair perfectly, each of dimension \(p\). Define the functional \(\Psi(u)=\Phi(Gu)\) on \(T_q\). This annihilates all multiples of \(g\), because \(Gg=G^2=0\) in \(A\) (\(G-g\) is an \(x\)-multiple and \(xG=0\)). It does not annihilate \(h\), since \(\Psi(h)=\Phi(GH)=\eta\ne0\). The other \(p-1\) functionals on \((T/g)_q\) are \(\gamma(w\,\cdot)\) for a basis \(w\in T_{p-2}\). They are independent by the binary \(\gamma\)-pairing and \((J_\gamma)_{p-2}=0\), and all annihilate \(h\). Therefore together with \(\Psi\) they form a full basis of the dual of \((T/g)_q\). The pairing of (3)'s first and last groups is precisely their pullback along
\[
 U\simeq(T/g)_p\xrightarrow{\ \times L^{q-p}\ }(T/g)_q,
\]
because \(x^2L^{m}\) and \(G L^{m}\) have no extra \(x\)-terms when multiplied by \(\ell^m\). That map is an isomorphism: it is injective as \(\gcd(L,g)=1\) and both dimensions equal \(p\).

Thus the Hessian has schematic matrix
\[
 \begin{pmatrix}
 * & * & C\\
 * & D & 0\\
 C^{\mathsf T}&0&0
 \end{pmatrix}
\]
with \(C,D\) invertible. Solving its kernel row by row from the bottom shows invertibility. This repairs the exceptional centered stage \(p\), and the other stages were already established via degeneration. Over an infinite field the simultaneous rank conditions again give SLP.

**Prior scope.** [Harima–Watanabe](https://arxiv.org/abs/math/0612344) supply the central-module theorem; in particular their own Example 6.2 in the same paper (also the [2003 finite free extension paper, p. 26 of the PDF](https://www.numdam.org/article/RSMUP_2003__110__119_0.pdf#page=26)) already proves SLP for a ternary complete intersection with one pure-power minimal generator and two arbitrary remaining generators. That entire complete-intersection subcase is explicitly prior. Search also found [Migliore–Nagel on ideals generated by powers of linear forms](https://academicweb.nd.edu/~jmiglior/MN13.pdf), whose hypotheses impose power generators on the ideal, and known SLP for a binomial ternary Macaulay dual generator. The scope beyond those sources is the non-complete-intersection case with a single cubed linear annihilator and no special form of the remaining generators or inverse system. Exact priority for that wider non-CI class has not been certified.