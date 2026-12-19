# Quadratic stabilization of punctual alignability

Research manuscript, 19 December 2026. All algebras and geometric closures in this note are over \(\mathbb C\). A length-\(L\) algebra is **alignable** if it is a flat limit of \(\mathbb C[t]/t^L\) at the same fixed support, not just a limit of distinct points. For a polynomial \(F(Y)\), use \(\operatorname{Ap}(F)=\mathbb C[x]/\operatorname{Ann}(F)\) with ordinary differentiation, equivalently the quotient by the radical of the bilinear pairing \((f,g)\mapsto(fg)(\partial)F(0)\).

**Theorem.** Let \(F=F_d+F_{d-1}+\cdots+F_0\) in \(s\) variables, \(d\ge3\), with compressed homogeneous top: the degree-\(j\) catalecticant of \(F_d\) has rank \(\min\{\binom{s+j-1}{j},\binom{s+d-j-1}{d-j}\}\) for each \(j\). There is \(q_0(s,d)=O_d(s^{d-1})\) such that, for every \(q\ge q_0(s,d)\), the algebra
\[
  \operatorname{Ap}\!\left(F(Y)+\tfrac12\sum_{j=1}^q Z_j^2\right)
  \tag{1}
\]
is alignable. Thus adjoining sufficiently many quadratic variables can make even a nonsmoothable compressed core alignable. In particular every local Gorenstein algebra of Hilbert function \((1,r,s,1)\) is alignable for \(r-s\ge q_0(s,3)=O(s^2)\). In the other direction, for \(r\ge s\ge5\), a general member of that stratum is not alignable whenever \(\binom r2\le\binom{s+2}{3}-s^2\); the gap between these two scales is not settled here. All members with \(s\le4\), including the unstabilized quaternary core, are alignable.

**Prior scope.** [Elias–Rossi, 2010 preprint Theorem 2.4 and Theorem 4.2 / Corollary 4.3](https://arxiv.org/pdf/1005.1677v1#page=6) give the cubic-plus-squares normal form and the ordinary smoothability implication from a smoothable cubic core, in particular when \(s\le4\). Their proof detaches a reduced point and does not give a fixed-support alignment or a positive result starting from a nonsmoothable core. [Iarrobino–Macias Marques, Theorem 2.13](https://arxiv.org/pdf/1812.03586#page=46) give a more general connected-summand structure theorem; (1) is such a sum. [Szafarczyk, Theorem 1](https://arxiv.org/abs/2206.03732) constructs nonsmoothable cubic cores, already in six variables. [Buczyński–Januszkiewicz–Jelisiejew–Michałek, Corollary A.6 and Example A.17](https://arxiv.org/pdf/1511.05707#page=27) give the curvilinear dimension and the unstabilized five-variable obstruction. [Jelisiejew–Keneshlou, Theorem 1.3](https://arxiv.org/pdf/2112.14106#page=4) already prove that every punctual scheme of length at most eleven in \(\mathbb A^3\) is alignable; we make no new claim for the Abdallah–Emsalem–Iarrobino ternary length-seven/eight questions. [Oszer](https://arxiv.org/abs/2601.03179) studies deformations of connected sums of positive-graded Gorenstein algebras, in particular sums of cubics and nonreducedness, not this fixed-support alignment after adding squares.

## 1. Moment families and bounded integer sums

We use the following flatness observation. Over \(R=\mathbb C[u]_{(u)}\) with fraction field \(K\), let \(\Phi_u\) be a linear functional on the truncated polynomial ring \(R[X]/(X)^L\). If its multiplication pairing has rank \(L\) over \(K\) and after reduction modulo \(u\), then its radical is an ideal and its quotient is \(R\)-free of rank \(L\), with both fibres the corresponding pairing quotients. Indeed a unit \(L\times L\) minor clears the corresponding rows and columns over \(R\); the remaining block vanishes over \(K\) and hence over \(R\). Multiplication preserves the radical by associativity. The quotient gives a fixed-support flat family, as the variables generate a nilpotent ideal in every fibre. In particular, if the generic functional is the pullback of a nonzero multiple of \([t^{L-1}]\) by a surjection onto \(K[t]/t^L\), the generic fibre is curvilinear. The family descends to an open neighbourhood of \(0\) on the affine line by clearing denominators nonzero at \(0\).

Put \(h=d-1\). There are positive integers \(a_1,\ldots,a_s\) with maximum \(D=O_d(s^{d-1})\) such that the sums \(A_\gamma=\sum_i\gamma_i a_i\), for \(\gamma\in\mathbb N^s\) and \(|\gamma|\le h\), are distinct; sums of different cardinalities lie in ordered disjoint intervals with a gap at least two. To see this, choose a prime \(p>\max(s,h)\) with \(p\le 2\max(s,h)\) by Bertrand, and put \(b=hp\) and
\[
 a_i= h b^h+2+\sum_{\nu=1}^h b^{\nu-1}(i^\nu\bmod p),
 \qquad 1\le i\le s ,
\]
using residues between \(0\) and \(p-1\). The offset separates cardinalities: all the varying parts in a sum are less than \(h b^h\), while the fixed offset changes by at least \(h b^h+2\). For a fixed cardinality there are no carries in the \(h\) digits. Thus equal sums have equal power sums in \(\mathbb F_p\) through degree \(h\); the first \(|\gamma|\) power sums recover the elementary symmetric functions because \(p>h\). The multiset of indices is therefore the same. In particular \(a_i\ge2\).

## 2. Stabilization in each socle degree

Write \(m=\lfloor d/2\rfloor\), \(N_j=\binom{s+j-1}{j}\) and \(H_j=\sum_{i=0}^j N_i\). Then the length \(\ell\) of \(\operatorname{Ap}(F_d)\) is \(2H_m\) for odd \(d=2m+1\) and \(2H_{m-1}+N_m\) for even \(d=2m\). The same length holds for \(\operatorname{Ap}(F)\). Rank is at least \(\ell\) by scaling the lower coefficients to zero: \(u^d F(Y/u)\) has the same rank for \(u\ne0\) and specialises to \(F_d\). For the reverse inequality, the multiplication pairing in degrees at least \(m+1\) is identically zero on itself. For odd \(d\) this gives rank at most \(2H_m\); for even \(d\) the high-degree rows pair only with degrees at most \(m-1\), giving rank at most \(2H_{m-1}+N_m\). Since applying a degree-\(d\) derivative to \(F\) gives a nonzero constant for a suitable derivative, we can assume \(F_0=0\): subtract that constant by applying a unit of the form \(1-c\partial^\alpha\), \(|\alpha|=d\), to the inverse-system generator. This does not change either (1) or its core.

Take \(q\ge 2hD+3\), set \(L=\ell+q\), \(M=L-1\), \(B=\mathbb C[t]/t^{M+1}\) and \(\lambda=[t^M]\). For each \(i\) use the jets
\[
 w_i(u)=t^{a_i}+\sum_{|\gamma|\le h} c_{i,\gamma} u^{2(h-|\gamma|)} t^{\,M-A_\gamma}.
 \tag{2}
\]
All added exponents exceed \(M/2\), so any product involving two added terms vanishes. Pure leading products of at most \(d\) factors have exponent at most \(dD<M\). For \(1\le|\alpha|\le d\), in \(\lambda(w(u)^\alpha)\) the only possible contributors are single added terms with \(\gamma=\alpha-e_i\), by the uniqueness of the short sums. Choose their coefficients so that
\[
   \lambda(w(u)^\alpha)=u^{2(d-|\alpha|)}\partial^\alpha F(0).
   \tag{3}
\]
This imposes one equation \(\sum_{i:\alpha_i>0}\alpha_i c_{i,\alpha-e_i}=\partial^\alpha F(0)\) on parameters not appearing in any other equation; one can set all but one to zero.

On \(U=\langle t,t^2,\ldots,t^{M-1}\rangle\) the symmetric form \(\lambda(vw)\) is nondegenerate. Let \(P_j(u)\subset U\otimes R\) be the span of positive-degree products \(w(u)^\alpha\) of lengths at most \(j\), with their \(t^M\) coefficients deleted. Through \(j=m\) these form independent families, freely and modulo \(u\), by distinct leading orders \(A_\alpha\). For odd \(d\), \(P_m(0)\) is totally isotropic by (3). For even \(d\), the radical of the restriction to \(P_m(0)\) is \(P_{m-1}(0)\): the sole nonzero block is the middle catalecticant of \(F_d\) on the length-\(m\) products, and it is invertible. Therefore in both cases \(P_m(0)^\perp\) modulo its radical is nondegenerate and has dimension
\[
  (M-1)-2(H_m-1)+
  \begin{cases}0&d=2m+1,\\N_m&d=2m,\end{cases}
  =q.
  \tag{4}
\]
The vector \(t\) belongs to this orthogonal complement and not to \(P_m(0)\). For the latter, all the displayed leading orders exceed one. For the former, at \(u=0\) each possible nonzero top contribution of \(t w(0)^\alpha\) with \(1\le|\alpha|\le m\) would require a \((d-1)\)-term sum to equal one plus a sum of \(|\alpha|-1\) terms, impossible by the separated cardinality intervals. The pure leading product is also below \(M\).

Choose a \(q\)-dimensional space \(Z\) of representatives of the quotient in (4), including \(t\). Its pairing is nondegenerate, so after choosing a basis \(z_j(0)\) we have \(\lambda(z_i(0)z_j(0))=\delta_{ij}\), and at least one basis vector has nonzero \(t\)-coefficient. Lift this basis to \(z_j(u)\in U\otimes R\) orthogonal to \(P_m(u)\). The equations for orthogonality have independent rows modulo \(u\), by independence of \(P_m(0)\) and nondegeneracy of \(U\); a unit minor makes their kernel reduce surjectively, justifying the lift.

Now pull back \(u^{-2d}\lambda\) by \(x_i\mapsto u^2w_i(u)\), \(z_j\mapsto u^dz_j(u)\). All images have zero constant term in \(t\), and one \(z\) has nonzero \(t\)-coefficient generically, so this is a surjection onto \(B\otimes K\) over \(K\). The functional is regular over \(R\): pure \(x\)-monomials through degree \(d\) have exactly the desired moments (3); larger ones have positive overall powers of \(u\). For monomials with one \(z\) and at most \(m\) factors \(x\), all the moments vanish by orthogonality and \(z\in U\). Deleting the \(t^M\) coefficient of the product does not affect that pairing. With one \(z\) and more than \(m\) factors \(x\) the overall exponent is positive. Two \(z\)'s alone give \(\delta_{ij}\) at \(u=0\), and extra factors or at least three \(z\)'s have positive overall exponents. The constant moment is zero. Thus the special functional is precisely the one for (1).

Its radical quotient has length \(\ell+q=L\): its derivative span is generated by \(F+\frac12\sum Z_j^2\), the positive-order derivatives of \(F\), and the \(q\) new independent linear polynomials \(Z_j\); the constant is already a derivative of \(F\). By the moment-family observation, this is a punctual alignment. For \(d=3\) every concise homogeneous cubic is compressed, and Elias–Rossi's normal form now gives the stated result for \((1,r,s,1)\).

## 3. Low cubic core: no padding required up to four

For four variables take \(B=\mathbb C[t]/t^{10}\), \(\lambda=[t^9]\) and
\[
    w_i=t^i+\sum_{j=1}^4 A_{ij}t^{9-j}\qquad(1\le i\le4)
\]
for a skew-symmetric \(4\)-by-\(4\) matrix \(A\). All degree-one and degree-two moments vanish, and \(w_1\) generates \(B\). For the special moment functional use the cubic \(F_A=\lambda((Xw_1+Yw_2+Zw_3+Ww_4)^3)\), up to a common factor \(3!\) as usual with ordinary differentiation. Pull back \(u^{-3}\lambda\) by \(x_i\mapsto u w_i\). Whenever \(F_A\) is concise, the special length is ten, so the moment-family argument gives an alignment.

These cubics and their linear changes are Zariski dense. Here is an explicit differential check. At \(A_{13}=1\) with other upper entries zero,
\[
 F_*=Z^3+6YZW+3XW^2+6X^2Y.
\]
The six parameter directions, up to common nonzero factors, are
\[
 X^3,\quad X^2Y,\quad XY^2+2X^2Z,\quad
 2XY^2-X^2Z,\quad Y^3+2XYZ-X^2W,\quad
 Y^2Z+2XZ^2-2XYW .
\]
The orbit directions are the four variable multiples of each of \(W^2+4XY,\ ZW+X^2,\ Z^2+2YW,\ YZ+XW\). If a linear functional \(D_0\) vanishes on all these directions, the first four parameter directions kill \(X^3,X^2Y,XY^2,X^2Z\). Variable multiples then kill \(XW^2,YW^2,XZW,YZW,Z^2W,Z^3,YZ^2,Y^2W\). The relations
\[
 D_0(ZW^2)=-4D_0(XYZ)=-D_0(X^2W),\qquad
 D_0(X^2W)=-D_0(XYZ)
\]
kill all three. The fifth parameter direction kills \(Y^3\). The remaining values on \(Y^2Z,XZ^2,W^3\) are respectively \(-1,-2,-4\) times the value on \(XYW\); the last parameter relation gives \(-7D_0(XYW)=0\). Thus the differential has full rank twenty. Conciseness is open, and the apolar annihilator varies algebraically on the concise locus by constant rank. Alignability is a closed condition there. Hence every concise quaternary cubic is alignable, and its local Gorenstein algebra is canonically graded by Elias–Rossi. For \(s\le3\), the core result already follows from [Jelisiejew–Keneshlou, Theorem 1.3](https://arxiv.org/pdf/2112.14106#page=4) and removing unused ambient coordinates by the open surjection of the truncated coordinate ring onto the universal quotient if necessary.

Finally, adding a single quadratic connected summand preserves alignability. In an algebraic curve alignment family of length \(\ell\), shrink about the special fibre so that the family is free and the socle is a line subbundle: the kernel of multiplication by the coordinate generators has rank one both at the special Gorenstein fibre and at a generic curvilinear fibre, so some \((\ell-1)\)-minor is a unit. Choose its local generator \(b\). Adjoin one module generator \(z\) with \(z\mathfrak m=0\) and \(z^2=b\), where \(\mathfrak m\) is the family augmentation ideal (all fibres have fixed support). This is an associative free extension, using \(b\mathfrak m=0\), and its special fibre is the quadratic connected sum. Every generic complex fibre of the extension has embedding dimension at most two, because the old fibre is generated by one parameter. It is alignable by [Briançon](https://arxiv.org/pdf/1511.05707#page=24), and the special fibre is therefore alignable by closedness. Here and above an abstract isomorphism of local quotients of the same ambient dimension preserves alignability: extend chosen minimal generators to coordinates and use the resulting invertible formal coordinate change modulo the length-th power of the maximal ideal. Iterating and using Elias–Rossi proves the full \(s\le4\) assertion.

## 4. The lower scale in the cubic case

Put \(n_2=\binom{r+1}{2}\), \(n_3=\binom{s+2}{3}\). For a cubic inverse system with exactly \(s\) essential variables in its top form, choose their \(s\)-plane (dimension \(s(r-s)\)) and its projective concise top (dimension \(n_3-1\)). At fixed, locally normalized top, lower coefficients have dimension \(n_2+r+1\). The required open condition is nondegeneracy of the quadratic on the \(r-s\) directions outside the cubic support: the derivatives of order at least two span the \(s\) core linear coordinates and the constants, so the extra first derivatives contribute exactly the rank of this complementary quadratic. The parameter space is irreducible. It maps onto the \((1,r,s,1)\) stratum by the constant-rank apolar ideal map. For a fixed ideal, lower parts that generate its dual module with the same normalized top form constitute an affine space of dimension \(r+s+1\): the \((\ell-1)\)-dimensional space of elements of degree at most two in the cyclic dual module of length \(\ell=r+s+2\). Thus the stratum dimension is \(s(r-s)+n_3-1+n_2-s\).

The curvilinear closure of length \(\ell\) in \(r\) dimensions is irreducible of dimension \((r-1)(\ell-1)\); the difference of the two dimensions is \(n_3-s^2-\binom r2\). At equality the stratum still cannot be contained in that closure: its own closure satisfies \(\mathfrak m^4=0\), whereas the curvilinear closure contains a dense curvilinear locus of length \(\ell>4\). This proves the claimed generic obstruction. At \(r=s\) this specializes to the known comparison of the unstabilized cubic locus. In particular the smallest ambient dimension in which all cubic cores of size \(s\) align is at least \((1/\sqrt3+o(1))s^{3/2}\) and at most \(O(s^2)\); no sharp transition is asserted.
