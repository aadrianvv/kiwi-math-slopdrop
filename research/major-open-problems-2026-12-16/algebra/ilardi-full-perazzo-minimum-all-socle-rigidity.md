# Equality in the full-Perazzo minimum in every socle degree

**Research draft, 19 December 2026.** [Bezerra–Gondim–Ilardi–Zappalà, *On minimal Gorenstein Hilbert functions*, Conjecture 2.6](https://arxiv.org/pdf/2206.05572v3#page=6) ask for the numerical minimality of full Perazzo. [R401 on main, equation (1)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) already gives numerical minima at all codimensions via colex and a pencil. The [earlier quartic equality argument](ilardi-full-perazzo-quartic-minimality-and-rigidity.md) gives rigidity in degree four by a different initial estimate. Here we prove that **equality of the second entry alone forces the full Perazzo algebra in every socle degree** at a full-Perazzo codimension with at least three base variables. The new input is saturation of both the all-direction derivative bounds and the numerical cost of the pencil. This proof specializes that pencil to \(A_1\) and is self-contained apart from standard Macaulay and Gotzmann theorems.

**Theorem.** Let \(d\ge4,\ m\ge3\), and write \(D=d-1\) and \(C_j(a)=\binom{a+j-1}{j}\). Let \(k\) have characteristic zero or prime characteristic \(p>d\), and let \(A\) be standard graded Artinian Gorenstein over \(k\) of socle degree \(d\) and embedding dimension \(r=m+C_D(m)\). Then
\[
  \dim A_2\ \ge\ h_*:=C_2(m)+C_{D-1}(m).
\]
If equality holds, the Macaulay dual generator is, up to \(k\)-linear coordinates,
\[
  F=\sum_{|\alpha|=D} X_\alpha\, u^\alpha ,
\]
where the \(u\)'s are \(m\) independent base variables and the \(X_\alpha\)'s are additional independent variables. In particular there is just one equality algebra up to graded \(k\)-isomorphism. The new claim is this geometric classification in degrees \(d\ge5\), not the numerical bound from main. The case \(m=2\) is not asserted.

## 1. The specialized pencil and its exact losses

Extend scalars initially to an algebraic closure and put \(V=A_1\). Fix the identification \(A_d=k\) used by the perfect Gorenstein pairings. For a general \(P\in V\) with all ranks below maximal set \(W=\ker(P:V\to A_2)\), \(q=\dim W\), \(U_a=\ker(P^a:V\to A_{a+1})\) and \(R_a=P^{a-1}U_a\subset A_a\) for \(1\le a\le h=d-2\). Put \(U_0=0\). Then \(R_1=W\) and \(\dim R_a=\dim U_a-\dim U_{a-1}\). Rational local sections of the kernels exist through every element, by solving with a fixed maximal nonzero matrix minor. Differentiating \(P^a u(P)=0\) in the direction \(Y\) gives
\[
  a\,YP^{a-1}u=-P^a\partial_Yu.
\]
Multiplying by \(P\) shows \(\partial_Yu\in U_{a+1}\) and hence \(R_aV\subset R_{a+1}\) for \(a<h\). No multiplier vanishes in the claimed characteristics. In particular, with combined derivative dimensions \(c_l=\dim W A_{D-l}\), we have
\[
 \dim U_h=\sum_{a=1}^h\dim R_a\ \ge\ \sum_{l=2}^D c_l,
 \qquad
 \dim A_2\ \ge\ r-q+c_2.                                             \tag{1}
\]
The second inequality follows because \(PV\subset A_2\) is orthogonal to \(W A_{D-2}\subset A_{d-2}\) (their products contain \(PW=0\)), and these dual degrees have the same dimension. Products of subspaces denote their linear spans.

When \(q>0\), take a general direction \(Y\) and write \(x_l=\dim W Y^{D-l}\), \(0\le l\le D\). In the symmetric \(D\)-linear form model supplied by the top apolar pairing, \(x_0=1\) by polarization in degree \(D\), \(x_D=q\), and \(x_l\le c_l\). The sequence satisfies Macaulay growth. In detail let \(T_l=W Y^{D-l}\), \(T_{-1}=0\), and \(K_l=\ker(Y:T_l\to T_{l-1})\), so \(\dim K_l=x_l-x_{l-1}\). Write a section of \(K_{l+1}\) as \(Y^{D-l-1}w(Y)\) with \(w(Y)\in W\) and \(Y^{D-l}w(Y)=0\). Rank-constant elimination again provides all kernel values. Differentiating the zero identity in any direction \(Z\) puts \(Z Y^{D-l-1}w(Y)\) in \(T_l\), with nonzero divisor \(D-l\), and it is killed by \(Y\); thus \(ZK_{l+1}\subseteq K_l\). The \(K_l\)'s form an inverse system, with Hilbert entries \(x_l-x_{l-1}\). Adjoining one polynomial variable gives the cumulative Hilbert entries \(x_l\), proving Macaulay growth.

For the pairing \((u,v)\mapsto P^h uv\) on \(V\), follow \(W\) along the single pencil \(P+zY\). If \(u(z),v(s)\) are sections of its moving kernel through arbitrary values, \((s-z)P=s(P+zY)-z(P+sY)\) implies \(P^h u(z)v(s)=0\): each term after expansion contains a factor killing one section. Hence the span \(\mathscr T\) of all Taylor coefficients of these sections is totally isotropic. Its image under the pairing map \(P^h:V\to A_{d-1}\) therefore has dimension at most half the rank. On the other hand, if \(u_j\) is the \(z^j\) coefficient of \(u(z)\), the identity \((P+zY)u(z)=0\) gives
\[
      P^j u_j=(-1)^jY^ju_0,\qquad P^{j+1}u_j=0.
\]
Thus the images of \(u_h\) under \(P^h\) span a dimension-\(x_1\) subspace killed by \(P\). The images of \(u_{h+1}\), followed by one further multiplication by \(P\), span \(W Y^D\) of dimension \(x_0\). It follows that \(\dim P^h\mathscr T\ge x_0+x_1\). Together with (1), this gives the stronger, uncompressed cost inequality
\[
    r \ \ge\ \sum_{l=2}^D c_l+2(x_0+x_1)
       \ =\ \sum_{l=0}^D x_l+x_0+x_1+\sum_{l=2}^D(c_l-x_l).            \tag{2}
\]
In particular the final nonnegative loss records combined derivatives, not merely derivatives along \(Y\).

## 2. Exact equality forces a complete coefficient system

Let \(q_*=C_D(m-1)\) and \(b_l^*=C_l(m-1)\). The full Perazzo deficit is \(r-h_*=q_*-b_2^*>0\) by Pascal, so for \(h_2\le h_*\), (1) gives \(q>0\). Write \(b_l(q)\) for the \(l\)-th lower shadow of the first \(q\) degree-\(D\) monomials in colex order with smaller variables first. The inverse Macaulay bound is \(x_l\ge b_l(q)\). The shadow of a colex prefix is itself a prefix; grouping monomials by their first \(l\) factors in decreasing variable order shows that adding one monomial increases its degree-\(l\) shadow size by at most one. These are the colex/Macaulay facts in §2 of R401 (the grouping at adjacent degrees gives the binomial growth blocks). Thus \(q-b_2(q)\) is nondecreasing. At \(q_*\) the prefix has all monomials on \(m-1\) variables; deleting its final pure \(D\)-th power does not change the degree-two shadow, because \(D\ge3,\ m-1\ge2\) and that variable's square still divides its \((D-1)\)-st power times an earlier variable.

If \(q<q_*\), it follows that \(q-c_2\le q-b_2(q)\le q_*-b_2^*-1\), contrary to (1). If \(q>q_*\), the \(x_l\)'s are all at least \(b_l^*\) and \(x_D>b_D^*\); (2) exceeds the available \(r\), since
\[
    \sum_{l=0}^D b_l^*+b_0^*+b_1^*=C_D(m)+m=r .
\]
Therefore \(q=q_*\), every \(x_l=b_l^*\), and equality in (2) gives **every** \(c_l=b_l^*\) for \(2\le l\le D\). These identities hold at each \(P\) on the generic rank locus. They give \(h_2\ge h_*\) by (1).

Identify \(\partial_W F\) with its space of degree-\(D\) forms in its own essential variables. Let \(R\) be the polynomial ring in the corresponding differentiators, \(I\) its simultaneous apolar ideal, and \(J=(I_2)\). The dimension of \((R/J)_2\) is \(c_2=C_2(m-1)\); its dimension in degree three is at least \(c_3=C_3(m-1)\) and at most that by Macaulay, hence is maximal. Gotzmann persistence gives the Hilbert polynomial of a projective \((m-2)\)-plane. The top-dimensional component has geometric degree one and multiplicity one and is therefore a linear plane with prime ideal \(I_P\). The quotient \(I_P/J^{\mathrm{sat}}\) has Hilbert polynomial zero by the two Hilbert polynomials, so it is a finite-length submodule of \(R/J^{\mathrm{sat}}\) and is zero by saturation. Also \((I_P)_2=I_2\) by the dimension of degree two. If a linear form \(z\) lies in \((I_P)_1\), every first derivative of \(z\circ G\) for \(G\in\partial_W F\) vanishes. This forces \(z\circ G=0\), since its degree is \(D-1<p\) in positive characteristic, or by ordinary differentiation in characteristic zero. Thus \((I_P)_1\subseteq I_1=0\) in the essential-variable ring. The coefficient space uses exactly \(m-1\) variables and has their entire degree-\(D\) dimension. In the original dual space, for each generic \(P\) we have obtained a unique \((m-1)\)-plane \(U_P\subset V^*\) such that
\[
       \partial_{W_P}F=\operatorname{Sym}^D U_P,\qquad U_P\subset P^\perp .
                                                                      \tag{3}
\]
The last relation follows from \(P W_P=0\) and the completeness of that system.

## 3. Recovering a fixed base and the original-field algebra

For two generic points \(P,Q\), the image of \(W_P\) under multiplication by \(Q\) is contained in the dimension-\(c_{D-1}\) space \(W_P V\). Hence
\[
    \dim(W_P\cap W_Q)\ge q_*-C_{D-1}(m-1)=C_D(m-2).
\]
First differentiation of the concise \(F\) is injective, and the intersection of \(\operatorname{Sym}^D U_P\) and \(\operatorname{Sym}^D U_Q\) is \(\operatorname{Sym}^D(U_P\cap U_Q)\) (use a basis of \(U_P+U_Q\) adapted to the intersection). Therefore any two distinct \(U_P,U_Q\) meet in dimension \(m-2\). A family of \(a\)-planes with pairwise \((a-1)\)-intersections either all contain a common \((a-1)\)-plane or all lie in a common \((a+1)\)-plane: fix two members with intersection \(I_0\) and sum \(S_0\); a member not containing \(I_0\) has two different hyperplane intersections with them, hence is in \(S_0\). Its existence rules out a member through \(I_0\) but outside \(S_0\), whose intersection with it would have dimension at most \(a-2\). The case that all members are identical is also allowed separately. The identical and common-intersection cases here are impossible by (3), since the dense open of \(P\)'s cannot all annihilate a common nonzero vector, and \(m-2>0\). Thus there is one \(m\)-plane \(U\) containing all the \(U_P\), and \(U_P=U\cap P^\perp\) for generic \(P\).

The degree-\(D\) spaces of these hyperplanes span \(\operatorname{Sym}^D U\). Indeed, \(P\mapsto P|_U\) is surjective, so infinitely many distinct hyperplanes occur even if \(P\) ranges over any nonempty generic open. A linear functional on \(\operatorname{Sym}^D U\) annihilating the span would give a degree-\(D\) polynomial \(\lambda\mapsto \ell(\lambda^D)\) vanishing on all these hyperplanes, hence zero. Pure powers span by polarization in degree \(D\). It follows that \(W'=\operatorname{span}_{P} W_P\) has dimension \(C_D(m)\) and differentiation identifies it with \(\operatorname{Sym}^D U\).

To show \(W'=U^\perp\), under this identification restriction of \(W'\) to \(U\) defines a linear map \(L:\operatorname{Sym}^D U\to U^*\). Commutation of differentiators implies \(\partial_{L(G)}H=\partial_{L(H)}G\) for any two degree-\(D\) forms in \(U\). For independent linear forms \(\lambda,\eta\in U\), apply this to \(G=\lambda^D,\ H=\eta^D\): the two sides are multiples of the independent forms \(\eta^{D-1},\lambda^{D-1}\), respectively. Thus \(\eta(L(\lambda^D))=0\) for every \(\eta\) independent of \(\lambda\), so \(L(\lambda^D)=0\), and pure powers imply \(L=0\). The dimensions now give \(W'=U^\perp\).

This recovered plane descends to \(k\) without demanding \(k\)-rational points of a generic open. Form \(W_{\boldsymbol P}\) over the function field \(k(\boldsymbol P)\) of the universal linear form. A covector annihilating its rational basis has polynomial coefficient conditions after clearing denominators. They are \(k\)-linear in the covector; after scalar extension their common kernel is exactly the annihilator of the span of \(W_P\)'s on the nonempty patch where the chosen basis is regular. The proof above gives the same span \(W'\) on every such patch. Thus \(W'\) and \(U=W'^\perp\) are defined over \(k\). The differentiation map \(W'\to\operatorname{Sym}^D U\) is a \(k\)-isomorphism, since it is one after base change. The equality \(W'=U^\perp\) implies \(\partial_w\partial_{w'}F=0\) for any \(w,w'\in W'\), so \(F\) is linear in coordinates dual to \(W'\). Choose its coefficient basis as all degree-\(D\) base monomials over \(k\). The residual degree-\(d\) base form is a sum of these monomials times base linear forms, and is absorbed by translating the corresponding \(X\)'s by those forms. This proves the claimed normal form over \(k\).

Conversely, that full form is concise. Second derivatives containing one \(X\)-derivative span all pure base forms of degree \(D-1\); the quadratic base differentiators give \(C_2(m)\) independent forms in the one-\(X\) bidegree, because no nonzero quadratic differentiator kills the full space of degree-\(D\) base coefficients. Two \(X\)-derivatives vanish. The exact second entry is \(h_*\). With this normal form the kernel geometry also extends beyond the chosen rank patch: if \(P|_U\ne0\), then \(W_P\) consists exactly of the coefficient-system elements killed by \(P|_U\), hence has derivative space \(\operatorname{Sym}^D(U\cap P^\perp)\). Indeed any candidate kernel vector with nonzero base component would give a nonzero mixed second derivative from the product of two nonzero base differentiators, acting on the full base coefficient system. If \(P\in W'\) the kernel is \(W'\) plus the base directions annihilating the single coefficient form \(\partial_PF\), in the chosen complement.

**Priority and scope.** Main R401 and the older numerical work are credited above. [Capasso, arXiv:2502.13276v3, Theorem 5.9](https://arxiv.org/pdf/2502.13276v3#page=21) already states unrestricted numerical minimality, not this equality classification. Its component argument uses the support restriction of §2.2, which does not hold for the standard locus in Equation (4): e.g. \(\sum_i x_i^d+x_1^{d-1}x_2\) has independent first derivatives in characteristic zero, contradicting Corollary 2.6. No such restriction is used here. The Grassmann and symmetry steps extend the earlier quartic equality proof; the combined-derivative saturation above is the new all-degree step. The result is only at the full-Perazzo codimensions and says nothing about rigidity between them.
