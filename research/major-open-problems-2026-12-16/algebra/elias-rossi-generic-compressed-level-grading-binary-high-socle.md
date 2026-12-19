# Generic canonical grading of compressed level algebras: binary and high socle degree

Let \(n\ge2,\ d\ge2,\ 2\le t\le B_d\), where \(B_i=\binom{n+i-1}{n-1}\). Work over any field \(k\) and take a general \(t\)-tuple of divided-power dual generators of degree \(d\) with independent leading forms, in \(n\) variables. Its apolar local algebra is compressed of socle degree \(d\), type \(t\), and embedding dimension \(n\). “General” means a nonempty coefficient Zariski open, with geometric or function-field interpretation over a finite field.

**Exact binary statement.** For \(n=2\), the general algebra is canonically graded exactly when \(2t\ge d\), or \((d,t)\) is one of
\[
 (5,2),\quad (6,2),\quad (7,3),\quad (9,4).
\]
Equivalently, below \(2t=d\) the condition is \(t(d-2t)\le4\).

**Exact high-socle statement.** For every \(n\ge2\) and \(d\ge8\), the general algebra is canonically graded if and only if
\[
 nt\ge B_{d-1},
\]
apart from the positive exception \((n,d,t)=(2,9,4)\). In any socle degree, \(nt\ge B_{d-1}\) is sufficient, and \(t(B_{d-1}-nt)>n(B_2-1)\) proves generic nongrading. The high-socle statement makes no claim to a full higher-embedding-dimension classification below \(d=8\).

**Named source and prior scope.** Elias–Rossi, [*Analytic isomorphisms of compressed local algebras*, Remark 3.6 in the 2012 arXiv version](https://arxiv.org/pdf/1207.6919#page=12) and the closing paragraph of [Proc. AMS 143 (2015), 973–987](https://doi.org/10.1090/S0002-9939-2014-12313-6), suggest that a generic tuple outside their Theorem 3.2 hypotheses gives a noncanonically graded level algebra. That suggestion is false already in the binary positive ranges above with \(d>4\); here is the exact replacement in the stated scopes. In characteristic zero their theorem includes every compressed level algebra for \(d\le3\) (credit to De Stefani for cubics) and every compressed binary level algebra for \(d=4\). Their proof in binary socle degree four already uses the elementary saturated-layer principle below. Their Example 3.5 gives a nongraded special ternary quartic of type two; this does not address the binary ranges. The type-one question is separate: Jelisiejew, Conjecture 3.21 and the companion generic Gorenstein theorem. We use the classical compressed Hilbert bound of Iarrobino and Fröberg–Laksov as context and give its short applicable argument.

## 1. Inverse systems and first-jet criterion, including small characteristic

Write \(S_i=k[x_1,\ldots,x_n]_i\), with divided-power dual \(P_i\). For a tuple \(f=(f_a)_{1\le a\le t}\), let \(F=(F_a)\) be its homogeneous degree-\(d\) tuple and \(I(F)\) the common annihilator. Linear independence of the \(F_a\) means the \(f_a\) minimally generate their inverse module (the top degree cannot come from contraction of positive order); it is a level module of type \(t\). For general homogeneous \(F\), the map \(S_i\to P_{d-i}^t,\ \sigma\mapsto(\sigma\circ F_a)_a\) has rank \(\min(B_i,tB_{d-i})\). Indeed, take \(N=\min(B_i,tB_{d-i})\) points, divided among \(t\) blocks of size at most \(B_{d-i}\), and for each block take \(F_a\) to be the sum of the divided degree-\(d\) point powers of its elements. Point powers are normalized by \(L_v^{[j]}=\sum_{|\alpha|=j}v^\alpha X^{[\alpha]}\). Impose independent degree-\(i\) evaluations on all \(N\) points and independent degree-\((d-i)\) evaluations on each block; these conditions are simultaneous nonempty opens (independent evaluations of \(s\) general points on a polynomial space of dimension at least \(s\) follow by successively picking outside the zero set of a nonzero remaining polynomial). The contraction identity \(\sigma\circ L_v^{[d]}=\sigma(v)L_v^{[d-i]}\) proves the rank. Impose these nonempty coefficient opens simultaneously for all \(i\), also imposing linearly independent \(F_a\).

For every tuple with this top, the homogeneous quotient of the leading tuple receives a surjection from \(\operatorname{gr} A_f\): the lowest-degree initial part of a common annihilator kills every \(F_a\). The length of \(A_f\) is the dimension of the inverse module. Splitting operators of degree less than \(q\) from operators of order at least \(q\) bounds this length by \(t\sum_{j<q}B_j+\sum_{j\le d-q}B_j\). With \(q\) the first index at which \(tB_q\ge B_{d-q}\), this is exactly \(\sum_i\min(B_i,t B_{d-i})\), the length of the homogeneous quotient. Thus the surjection is an isomorphism for all lower terms at a general top.

An isomorphism of local quotients of embedding dimension \(n\) lifts to a formal substitution by lifting tangent generators; two minimal generating tuples of the same inverse module differ by an invertible matrix over the operator ring, by Nakayama's lemma. Therefore an isomorphism to the homogeneous quotient amounts to an action \(f_a(\sigma)=\sum_b F_b(u_{ab}\phi(\sigma))\) on dual functionals, where \(U=(u_{ab})\) is invertible and \(\phi\) an automorphism of the operator ring. The constant matrix and the linear part \(\alpha\) of \(\phi\) already stabilize the fixed top tuple \(F\), so they may be absorbed to make the constant matrix and the linear substitution both identity. Explicitly, if the constant matrix is \(C\), then \(F(\tau)=C F(\alpha\tau)\) on all homogeneous components; replace \(\phi\) by \(\alpha^{-1}\phi\) and \(U\) by \(\alpha^{-1}(U)C^{-1}\).

To correct degree \(m<d\), take generator-matrix changes in degree \(j=d-m\) and variable changes in degree \(j+1\). On \(S_m^t\) the transpose test for surjectivity of the induced \(m\)-part changes is
\[
 T_{m,F}((\sigma_a))=\left(\bigl(\sigma_a\circ F_b\bigr)_{a,b},\ \bigl(\textstyle\sum_a \partial_i\sigma_a\circ F_a\bigr)_{i=1,\ldots,n}\right). \tag{1}
\]
This follows by expanding the normalized action: terms nonlinear in the prescribed changes have total degree at least \(m+2j>d\), and the linear terms see the top tuple only. In particular injectivity for every \(m<d\) suffices, by correcting one degree at a time in descending order. For \(m=d-1\), this exact expansion also shows *necessity* that the first lower tuple lie in the image of the transpose of (1). Thus a noninjective first jet at general tops gives a proper linear condition on first lower terms and generic nongrading (on the nonempty open where the first-jet rank is maximal, the images are a proper vector subbundle).

Let \(m=d-1\). The first array in (1) vanishes exactly when all \(\sigma_a\in I(F)_m\), of general dimension \(u=(B_{d-1}-nt)_+\). On this subspace the derivative array \((Q_i)_i\in P_2^n\) satisfies \(\sum_i x_i\circ Q_i=0\) by Euler, since each \(\sigma_a\circ F_a=0\); no division by \(m\) is needed. The map \(P_2^n\to P_1\) thus used is onto (one summand already suffices by divided-exponent shift), so the remaining target has dimension \(n(B_2-1)\). This proves the claimed obstruction. Conversely, when \(nt\ge B_{d-1}\), \(I(F)_{d-1}=0\) generically. There are then no annihilators in lower degrees either, by multiplying a putative one to degree \(d-1\), so the first array in (1) suffices in every degree. Equivalently, in this case first-order contractions of the original tuple span \(P_{d-1}\) in leading degree, hence positive-order contractions already fill \(P_{\le d-1}\). The inverse module itself is graded. This shows particularly why a generic-negative conjecture cannot persist at arbitrarily large type.

## 2. Positive binary cases below saturation

Here \(B_{d-1}=d\) and the obstruction is \(t u>4\) for \(u=d-2t>0\). For \(t\ge2\) the remaining possibilities are \(u=1,\ 2\le t\le4\), and \(u=2,\ t=2\), exactly the four listed pairs. In them \(3t\ge d-1\), so in degrees \(m\le d-2\) the general common annihilator is zero by §1 (\(t B_{d-m}=t(d-m+1)\ge m+1\)). Only the first jet needs a witness.

Take \(2t\) distinct affine projective points \(v=(1,a_v)\) over an infinite extension, partitioned into \(t\) pairs \(J_b\). For each pair let \(F_b=\sum_{v\in J_b}w_v L_v^{[d]}\) with nonzero weights. Let \(P(x,y)=\prod_v (y-a_vx)\). Since the two degree-one point powers in a pair are independent, the common annihilator in degree \(d-1\) is \(P S_{u-1}\). On \(\sigma_b=P\ell_b\) in (1), the derivative contribution at \(v\in J_b\) is
\[
   w_v\,\ell_b(v)\,P_y(v)\,\bigl(-a_v L_v^{[2]},\,L_v^{[2]}\bigr).
\]
Indeed \(P_y(v)\ne0\) by simple roots, and Euler at a zero yields \(P_x(v)=-a_v P_y(v)\), even when the degree is zero in the field. The vector components are equivalent, by a fixed linear embedding, to \((1,a_v,a_v^2,a_v^3)\); vectors at up to four distinct \(a_v\)'s are independent. If \(u=2,t=2\), evaluation of each \(\ell_b\in S_1\) at its pair is invertible, giving all four independent directions. If \(u=1\), \(\ell_b\) is constant; let the second weight of every pair tend to zero in the matrix of the derivative map on the fixed space \((P S_0)^t\). The \(t\) representative directions are independent, so the same is true with all weights nonzero in a nonempty open. Thus the full first jet is injective at a witness in every characteristic. Its coefficient open intersects the other generic rank opens of §1, proving the positive claims.

## 3. Checking the high-socle range without a computational search

For \(B=B_{d-1}\), the types below saturation are \(2\le t\le T=\lfloor(B-1)/n\rfloor\) (ignore the interval if empty). The function \(t(B-nt)\) is concave, so it suffices to check the endpoints of the larger interval \(1\le t\le T\). If \(B> n^2(B_2-1)+n\), then \(T>n(B_2-1)\), and \(B-n\) and \(T(B-nT)\) are both larger than \(n(B_2-1)\). We show this sufficient inequality in all but some small comparisons for \(n\ge3,d\ge8\).

For any fixed \(d\ge8\), \(B_{d-1}(n)/n^4\) increases for \(n\ge3\), since the ratio of successive \(B_{d-1}\)'s is \(1+(d-1)/n\) and \(4+6/n+4/n^2+1/n^3<7\) there. The bound required on this normalized binomial is
\[
 \frac{n^2(B_2-1)+n}{n^4}<\frac12+\frac1{2n}.
\]
For \(d\ge10,n\ge3\), start at \(B_9(3)=55\), with \(55/81>2/3\). For \(d=9,n\ge4\), start at \(B_8(4)=165\), with \(165/256>5/8\). For \(d=8,n\ge6\), start at \(B_7(6)=792\), with \(792/1296>7/12\). The remaining \((n,d)=(3,9),(3,8),(4,8),(5,8)\) have \((B,T,B-nT)=(45,14,3),(36,11,3),(120,29,4),(330,65,5)\); in each case both endpoint values exceed \(n(B_2-1)\). This proves the exact threshold for \(n\ge3,d\ge8\); the binary classification leaves just the stated \(d=9\) exception in that range.

**Companions.** [The exact classification in socle degrees six and seven](elias-rossi-generic-level-grading-socle-six-seven.md) and [type two in every socle degree](elias-rossi-type-two-generic-canonical-grading-all-characteristics.md).
