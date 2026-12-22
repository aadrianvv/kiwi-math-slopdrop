# In socle degree five, no multivariable Hilbert function forces canonical grading

**Same Hilbert-function forcing question as Masuti–Rossi, now in socle degree five.** Over every field \(k\), every realizable Hilbert function of a local Artinian Gorenstein \(k\)-algebra with residue field \(k\), of socle degree five and embedding dimension \(r\ge2\) has a noncanonically graded realization over \(k\). The only Hilbert function in this socle degree which forces canonical grading is the univariate one, realized by \(k[[x]]/(x^6)\). For a symmetric profile \((1,r,m,m,r,1)\) with \(m<r\), the noncanonically graded algebra can be chosen with any prescribed graded Gorenstein algebra of that Hilbert function as its associated graded algebra.

This is the universal, fixed-Hilbert-function analogue of [Masuti–Rossi, Theorem 4.1](https://arxiv.org/pdf/1701.03180#page=9) beyond their quartic result, and a fixed-socle answer to [Jelisiejew's motivating Problem 2](https://link.springer.com/article/10.1007/s13348-016-0183-1) about which symmetric Hilbert data force canonical grading. It is not the generic algebra question of his Conjecture 3.21. Elias–Rossi, [*Analytic isomorphisms of compressed local algebras*](https://arxiv.org/abs/1207.6919), Example 3.4, and Jelisiejew, Example 3.16, already have a noncanonically graded compressed binary quintic, one special case of the middle-rank construction below. In the constant-middle case \(m=r\), the characteristic-zero existence was already implicit in his Examples 3.2 and 3.7 with Proposition 3.3: the former detects the binary perturbation by \(Z^{[3]}\) below, and the latter detects the perturbation of a Fermat quintic by \(X_1X_2X_3\) for \(r\ge3\). His Remark 3.26 also cites the earlier binary almost-stretched classifications. These prior witnesses do not decide the remaining middle ranks or the uniform all-field statement.

## 1. Keeping the same associated graded algebra

Use the conventions of the quartic companion, in particular \(S_j=k[x_1,\ldots,x_r]_j\) and divided-power space \(P_j\). Write \(f=F+G_4+G_{\le3}\) with top homogeneous quintic \(F\) concise, \(I_2=\operatorname{Ann}(F)_2\), \(m=\operatorname{rank}(S_2\circ F)\). Set \(M_i=\mathfrak m^i\circ f\); the Hilbert function is given by the dimensions of \(M_i/M_{i+1}\) by rank-nullity for the apolar quotient. Then \(M_4=P_{\le1}\) by concision, and \(M_3=W+P_{\le1}\), \(W=S_3\circ F=I_2^\perp\subset P_2\). The top degree-three part of \(M_2/M_3\) has dimension \(m\); its kernel modulo \(M_3\) consists exactly of the classes of \(\sigma\circ G_4\) in \(P_2/W\) for \(\sigma\in I_2\). This follows by reducing any order-at-least-two operator mod \(\mathfrak m^3\); lower terms of the resulting contractions are absorbed by \(M_4\). Consequently the Hilbert function agrees with \(A_F\) precisely if
\[
  \langle I_2 I_2,G_4\rangle=0. \tag{1}
\]
Indeed the other pieces have dimensions \(1,r,m,r,1\) in degrees \(0,1,3,4,5\), respectively. The resulting equal-length graded surjection \(\operatorname{gr}A_f\twoheadrightarrow A_F\) is then an isomorphism. If a local algebra has the symmetric Hilbert function \((1,r,m,m,r,1)\), its top \(F\) is concise because \(h_4=r\) is the rank of the degree-four derivatives of \(F\); then \(h_3=m\) gives the same \(m\) for its graded \(A_F\). If its Hilbert function is nonsymmetric, it cannot already be canonically graded: a graded Gorenstein algebra has a perfect pairing in complementary degrees.

We use two necessary conditions for canonical grading when \(\operatorname{gr}A_f=A_F\). An isomorphism lifts to a formal substitution by lifting tangent generators; composing it with the inverse of its induced graded automorphism of \(A_F\) gives an isomorphism with identity tangent map. Alternatively, as inverse systems, \(f\) must be obtained from \(F\) by a substitution-unit action. As in the quartic companion, absorb the constant and linear parts into \(F\) (which they stabilize) and expand the exact degree-four change. In particular any
\[
 \sigma\in S_4,\qquad \sigma\circ F=0,\quad(\partial_i\sigma)\circ F=0\ \ \forall i \tag{2}
\]
must satisfy \(\langle\sigma,G_4\rangle=0\). This is an exact first-jet condition even in characteristic two.

## 2. All \(m\ge r+1\)

Put \(a=r-1\), \(N_a=\binom{a+1}{2}\) and write the variables as \(X_1,\ldots,X_a,Z\). For \(1\le t\le a\), \(a-t\le b\le N_a-t\), take a set \(J\) consisting of all axes \(e_i\) for \(i>t\), and any additional \(b-(a-t)\) points from \(\{e_i+e_j:i<j\le a\}\). Set
\[
 H_3=\sum_{i\le t} X_i^{[3]},\qquad
 F=\sum_{v\in J}L_v^{[5]}+Z^{[2]}H_3.
\]
As before, the linear operator coefficients on \(x_i,\ i\le t\), are detected in the \(Z^{[2]}\)-part of the order-one contractions. The \(z\)-coefficient is detected in the \(Z^{[1]}\)-part. The remaining coefficients are detected by the included axes, since the quartic point vectors \(L_v^{[4]}\) are independent (a mixed monomial with exactly those two variables isolates each pair point, then pure ones isolate the axes). Thus \(F\) is concise.

For its order-two rank, the operators \(z S'_1\) contribute rank \(t\) in the \(Z^{[1]}\)-part. The operators in \(S'_2\oplus k z^2\) project to a rank-\(t\) \(Z^{[2]}\)-part, with kernel \(K\oplus k z^2\) where \(K\subset S'_2\) is the span of all degree-two monomials except \(x_i^2\) for \(i\le t\). On that kernel the remaining image is the \(b+1\) dimensional span of \(L_v^{[3]}\), \(v\in J\), and \(H_3\): evaluations of \(K\) on \(J\) are surjective (mixed terms detect pairs, then the included square terms detect axes), and those cubic images together with \(H_3\) are independent by testing pair monomials \(x_i^2x_j\) first and then pure cubics. Thus \(m=2t+b+1\), and every member of \(I_2\) has zero \(z^2\) coefficient. The intervals \([a+t+1,N_a+t+1]\), \(1\le t\le a\), cover precisely \([r+1,\binom{r+1}{2}]\). Take \(G_4=Z^{[4]}\); since all members of \(I_2\) have \(z\)-degree at most one, (1) holds. But \(z^3\) annihilates \(F\), so \(\sigma=z^4\) satisfies (2) and \(\langle z^4,G_4\rangle=1\). This is a counterexample in every characteristic.

## 3. The lower middle ranks, including characteristic two

For \(m=r\), the concise choice \(F=X^{[4]}Z+\sum_{j=1}^{r-2}Y_j^{[5]}\) has this middle rank and is annihilated by \(z^2\). In characteristic two take \(G_4=X^{[2]}Z^{[2]}\). The restriction of \(I_2\) to the binary \(x,z\) variables is contained in the span of \(z^2\) (the two other binary quadratics have independent contractions on the binary block). Thus \(I_2I_2\) restricts into \(kz^4\), giving (1); but \(x^2 z^2\) satisfies (2) in characteristic two and has nonzero pairing with \(G_4\).

For \(m<r\) take any prescribed concise quintic \(F\) of that middle rank. Over an algebraic closure, the condition \(\ell^2\circ F=0\) on \(\ell\in S_1\) is at most \(m<r\) homogeneous scalar equations, so there is a nonzero solution by the projective height bound. Work over the algebraic closure for the obstruction; a \(k\)-isomorphism would extend there. We will take \(f=F+G_3\) with \(G_3\) chosen from the \(k\)-space of cubic forms, so (1) is automatic.

In characteristic different from two, this construction works both for \(m<r\) and for the chosen \(m=r\) form (use \(\ell=z\) there). Choose \(G_3\) with \(\langle\ell^3,G_3\rangle\ne0\); some coefficient-basis vector over \(k\) works even if \(\ell\) is only geometric. In a hypothetical isomorphism with identity linear part lift \(\ell\) to \(\ell+q+c+\cdots\), with \(q,c\) homogeneous of degrees two and three. The square must annihilate \(f\). The degree-two part of this contraction is \(2\ell q\circ F\); hence \(\ell q\circ F=0\). Contract the degree-one part,
\[
 \ell^2\circ G_3+(q^2+2\ell c)\circ F=0,
\]
by \(\ell\). The second term vanishes by \(\ell q\circ F=0\) and \(\ell^2\circ F=0\), contradicting \(\langle\ell^3,G_3\rangle\ne0\).

In characteristic two with \(m<r\), consider the linear contraction map to \(P_1\) on the space spanned by the degree-four squares. Its rank is at most \(m\), since the squares of all quadratics in \(I_2\) lie in its kernel and Frobenius preserves their subspace dimension over the algebraic closure. Multiplication by the nonzero \(\ell^2\) on \(S_1\) is injective, so \(\ell^2\circ P_3=P_1\) by transposition. Choose \(G_3\) with \(\ell^2\circ G_3\) outside that rank-\(\le m\) image (one of the coefficient basis vectors over \(k\) works). The degree-one part of the putative relation \((\ell+q+c+\cdots)^2\circ f=0\) is now \(\ell^2\circ G_3+q^2\circ F=0\), a contradiction. This treats all remaining symmetric profiles without any assumption about the numerical list of those that occur.
