# Migliore–Zanello: a codimension-five non-SI Gorenstein vector in socle degree fourteen

**Theorem.** Over every field, there exists a standard graded Artinian Gorenstein algebra of codimension five with a unimodal Hilbert vector that is not a Stanley–Iarrobino sequence in every even socle degree \(e\ge14\) and every odd socle degree \(e\ge17\). At \(e=14\) the vector is
\[
 (1,5,10,16,23,31,37,44,37,31,23,16,10,5,1).
\]
In each example the failing Macaulay inequality is at the last transition in the first half. The same existence ranges hold in every larger codimension by adding pure powers.

This lowers the known upper bound on the least socle degree in codimension five from \(20\) to \(14\) in [Migliore–Zanello, Question 3.8](https://academicweb.nd.edu/~jmiglior/MZ4.pdf#page=9); Theorem 3.4 and Corollary 3.7 of their paper gave every \(e\ge20\). We do not exclude \(8\le e\le13\), nor give a codimension-five example at \(e=15\). Together with the [exact early-violation companion](migliore-zanello-early-macaulay-violation-all-socle-degrees.md), it puts the least socle degree between 8 and 14 in characteristic zero (also \(p\ge7\)). The separate [Bernstein–Iarrobino paper](https://doi.org/10.1080/00927879208824466) establishes nonunimodality in codimension five, not these unimodal profiles. The use of a binary Perazzo pencil is classical. Here the key modification to a level idealization is to retain a nonzero compressed residual pairing on the common annihilator of the two binary coefficient forms. Targeted searches for the exact vector and the codimension-five socle-14 non-SI positive did not find an earlier example.

## 1. An integral compressed residual in any degree

Work with divided-power forms, with contractions lowering exponents and without factorial denominators. Let \((e_i)_{i\ge0}\) be the standard free abelian basis and \(J\) the symmetric adjacency of the half-line path: \(Je_0=e_1\) and \(Je_i=e_{i-1}+e_{i+1}\) for \(i\ge1\). Write \(\mu_t=\langle e_0,J^t e_0\rangle\), an integer. In any desired degree \(E\ge0\), form
\[
 D_E=\sum_{a+b\le E}\mu_a\mu_b\,u^{[a]}v^{[b]}w^{[E-a-b]} .
\]
This is a compressed ternary inverse system over every field. Indeed, for \(j\le\lfloor E/2\rfloor\), pair two degree-\(j\) operators through \(w^{E-2j}\). Index their \(u,v\) powers by \((a,b)\) with \(a+b\le j\). The resulting matrix entry at \((a,b),(a',b')\) is \(\mu_{a+a'}\mu_{b+b'}\), the integral Gram matrix of
\[
  J^a e_0\otimes J^b e_0 \qquad(a+b\le j).
\]
Those vectors form a unit triangular basis in the coordinate vectors \(e_a\otimes e_b\), ordered by total \(a+b\) and any tie-break: the top coefficient is 1, all other indices are coordinatewise smaller or equal and at least one is strictly smaller. Hence the determinant is 1. The factor \(w^{E-2j}\) selects actual complementary columns of the catalecticant: multiplication by this monomial takes distinct degree-\(j\) monomials to distinct degree-\((E-j)\) monomials, and a nonzero polynomial remains nonzero in the polynomial operator ring. This proves full row rank \(\binom{j+2}{2}\) in the first half, and symmetry gives the second half. Equivalently, it suffices to check this at the middle degree \(m'=\lfloor E/2\rfloor\): a nonzero annihilating operator of degree \(j<m'\) would produce a nonzero annihilating operator of degree \(m'\) on multiplication by \(w^{m'-j}\). The construction even has the strong Lefschetz property with \(w\) as Lefschetz element; only compression is needed below.

## 2. A partially completed binary pencil

Put \(m=\lfloor e/2\rfloor\), \(b=\lceil(\lceil e/2\rceil+1)/2\rceil\), \(a=e-1-b\) and take the two distinct binary forms
\[
  f_1=u^{[a]}v^{[b]},\qquad f_2=u^{[b]}v^{[a]} .
\]
Let \(B\) be the binary level quotient annihilating both. Let \(G\) be obtained from \(D_{e-2}\) by increasing its \(w\)-exponent by two in each monomial. In particular every term of \(G\) has \(w\)-exponent at least two and \(w^2\circ G=D_{e-2}\). The five-variable dual form is
\[
  F=X^{[1]} f_1+Y^{[1]} f_2+G.
\]

For \(1\le j\le m\), the Hilbert rank of \(F\) equals
\[
                    h_j=\binom{j+2}{2}+\dim B_{e-j}.                 \tag{1}
\]
To prove this carefully, let \(T=k[u,v,w]\) denote the polynomial ring of the three base operators, and \(I\subset T\) the common annihilator of \(f_1,f_2\). Write the degree-\(j\) and degree-\((e-j)\) operator spaces as base-only and containing exactly one \(X\) or \(Y\), since all terms with two such operators annihilate \(F\). Off-diagonal catalecticant blocks pair a base-only operator of degree \(q\) with the opposite one-\(X/Y\) operators, by the pair of contractions into \((f_1,f_2)\). They have ranks \(B_j,B_{e-j}\) on the two sides; the kernels on the base-only sides are respectively \(I_j,I_{e-j}\). The one-\(X/Y\) against one-\(X/Y\) block is zero. Splitting off perfect pairings between base complements and suitable one-\(X/Y\) coordinates leaves exactly the \(G\)-pairing on \(I_j\times I_{e-j}\). Explicitly, with rows (selected one-\(X/Y\), base complement, \(I_j\)) and columns (base complement, selected one-\(X/Y\), \(I_{e-j}\)), the block form is
\[
 \begin{pmatrix}P&0&0\\ *&Q&*\\ *&0&R\end{pmatrix},
\]
with \(P,Q\) invertible square. All other one-\(X/Y\) rows or columns are linear combinations or zero. Eliminating the starred blocks does not change \(R\).

In the stated ranges \(a\ge m\) and \(2b+1\ge m\). Hence for \(j\le m\), every degree-\(j\) binary monomial divides at least one \(f_i\): the two admissible \(u\)-exponent intervals cover \([0,j]\). Thus \(B_j=j+1\) and \(I_j=wT_{j-1}\). Within \(I_{e-j}\), only the \(wT_{e-j-1}\) part can pair with \(I_j\) on \(G\), because the \(w\)-exponent of each term of \(G\) is at least two. On these two parts, removing \(w\) on each side gives the catalecticant of \(D_{e-2}\) at \(j-1\). Its row rank is \(\binom{j+1}{2}\) by §1. Adding the two off-diagonal ranks yields (1). In particular \(h_1=3+2=5\), so \(F\) is concise.

## 3. Unimodality and the strict last failure

For \(1\le j\le m\), count degree-\((e-j)\) monomial divisors of the two binary monomials:
\[
 B_{e-j}=2\min(j,b+1)-\max(0,\,2b-e+j+1).
\]
Indeed each interval has length \(\min(j,b+1)\); the common exponents, when they exist, range from \(e-j-b\) to \(b\). As \(j\) increases, this number decreases by at most 1 per step. Thus (1) is increasing through the first half, and the Gorenstein symmetry gives unimodality. In the stated ranges \(m-2\ge b+1\) and \(e-m+2\le2b+1\). For all three indices \(j=m-2,m-1,m\) the formula is \(B_{e-j}=e-j+1\); the last two first differences of \(h\) are therefore \(m-1\) and \(m\). Since \((m-1)^{\langle m-1\rangle}=m-1\), this violates Macaulay.

For \(e=14\), the binary tail \(B_{14-j}\) at \(j=1,\ldots,7\) is \(2,4,6,8,10,9,8\), giving the displayed vector. As a secondary check, direct modular monomial contraction matrices reproduce the stated formulas at \(e=14,16,17\) in characteristics \(2,3,101\); the triangular determinant and block proof establish every case without that calculation.
