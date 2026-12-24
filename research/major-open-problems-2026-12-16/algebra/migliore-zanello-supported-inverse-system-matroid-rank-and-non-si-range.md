# Exact Hilbert vectors for supported inverse systems, and new non-SI Gorenstein ranges

We determine the generic Hilbert function of inverse systems whose generators are linear combinations of powers at a **fixed** finite set of points, even when the allowed support differs between generators. The formula is a matroid intersection rank. For generic points on prescribed projective hypersurfaces it becomes an explicit finite minimum in their degrees and point counts. These statements concern Hilbert functions, not the general inverse-system classification.

An application to [Migliore–Zanello, Question 3.8](https://academicweb.nd.edu/~jmiglior/MZ4.pdf#page=9) gives unimodal non-SI standard graded Artinian Gorenstein Hilbert vectors in the following added ranges:
\[
\begin{array}{c|l}
 \text{codimension }r&\text{socle degrees }e\\ \hline
 6 & 12,\ \text{and every }e\ge14\\
 7,8 & \text{every }e\ge10\\
 9 & \text{every }e\ge8 .
\end{array}
\]
The assertions hold over any infinite field, in all characteristics. The ranges can be padded upward in codimension; comparison should be made to the original paper's existing \(r\ge e+4\) and \(e\ge20,\ r\ge5\) ranges. This does not decide the least possible \(r\) at \(e=6\), the least possible \(e\) at \(r=5\), or the unrestricted SI or characteristic-independence questions.

**Prior scope.** [Iarrobino's compressed-algebra construction](https://doi.org/10.1090/S0002-9947-1984-0748843-4) and the [later generic sums of powers construction, e.g. Zanello's presentation of Iarrobino Proposition 4.7 / Theorem 4.8A](https://arxiv.org/pdf/0705.0806#page=8) treat generic unrestricted support and general additions. [Migliore–Zanello, Theorems 3.1 and 3.4](https://doi.org/10.1080/00927872.2017.1372457) use trivial extension and, for their type-two family, precisely a line plus ordinary general points, analyzing its evaluation matrix on a chosen range. We credit that support design and the earlier non-SI constructions. The additional claims here are the exact fixed-support rank and its grouped closed form, and the resulting improved ranges in Question 3.8. The determinantal linear algebra uses the usual Cauchy–Binet expansion and classical [Rado](https://doi.org/10.1093/qmath/os-13.1.83) and [Edmonds intersection/union](https://doi.org/10.1016/S0167-5060(08)70817-3) results, not new matroid theorems.

## 1. Fixed point supports: exact rank

Let \(K\) be an infinite field, \(R=K[x_1,\dots,x_n]\), and use the divided-power dual with the contraction action \(x^\beta\circ y^{[\alpha]}=y^{[\alpha-\beta]}\) if \(\alpha\ge\beta\), and zero otherwise. For a point \(p=[p_1:\cdots:p_n]\) choose one nonzero vector representative and write
\[
 V_d(p)=\sum_{|\alpha|=d}p^\alpha y^{[\alpha]}.
\]
For \(f\in R_j\), \(f\circ V_d(p)=f(p)V_{d-j}(p)\). This identity, with no derivative factorials, works in every characteristic.

Fix a finite point set \(E\), supports \(E_1,\ldots,E_t\subseteq E\), and generator degrees \(D_1,\ldots,D_t\). Take
\[
 F_a=\sum_{p\in E_a} c_{a,p}V_{D_a}(p),
\]
with independently general coefficients for the allowed labels \((a,p)\). The Hilbert function \(H_k\) of the quotient annihilating the resulting inverse system is the dimension of the combined space of degree-\(k\) contractions of the \(F_a\). Let \(M_j\) be the column matroid of the degree-\(j\) evaluation vectors \(V_j(p)\) on \(E\); for \(j<0\) it is the all-loop matroid. Let \(M_{j,E_a}\) keep the same ground set but turn points outside \(E_a\) into loops. Then
\[
 H_k=\max\bigl\{ |T|:\ T \text{ independent in } M_k,\quad
                 T=\bigsqcup_{a=1}^t T_a,\quad
                 T_a\text{ independent in }M_{D_a-k,E_a}\bigr\}.           \tag{1}
\]
This also proves simultaneous attainment of all degrees for a nonempty Zariski open set of coefficients, with ground-field choices because \(K\) is infinite. If all \(D_a=D\), the quotient is level of socle degree \(D\) whenever the generators are not all zero, and its actual type is \(H_D\); it need not equal \(t\) if their supports force dependence.

To see (1), write \(B_j\) for the matrix of columns \(V_j(p)\). The \(a\)-block of the combined contraction matrix is
\[
 B_k\,\operatorname{diag}(c_{a,p})\,B_{D_a-k}^{\,T}
\]
with columns/rows restricted to the support as appropriate. More explicitly it is a single product \(U C V\), with an intermediate label for each \((a,p)\), \(U\) repeating the column \(V_k(p)\) on each available label, \(C\) diagonal with its independent variables, and \(V\) block diagonal with the evaluation rows for each \(a\). In any minor expansion, a set of intermediate labels gives exactly its own squarefree coefficient monomial; it cannot cancel with another such set. The left minor is nonzero only if no point is repeated and their degree-\(k\) evaluations are independent. The right minor is nonzero only if the rows from each \(a\)-block are independent in degree \(D_a-k\). Conversely, given these independences one can choose left rows and right columns with nonzero minors, selecting the right columns separately within each block. This proves equality of the generic rank and (1). When \(D_a=D\), the inverse system is generated entirely in degree \(D\), so duality identifies its minimal generators with the degree-\(D\) socle of the quotient.

## 2. Generic supports on prescribed subvarieties and hypersurfaces

Let \(X_1,\ldots,X_m\) be fixed geometrically integral subvarieties of \(\mathbf P^{n-1}_K\) whose \(K\)-points are Zariski dense. Choose \(b_i\) general points on \(X_i\), with group \(E^{(i)}\), independently. Write
\[
 B(J)=\sum_{i\in J}b_i,\qquad
 \rho_j(J)=\dim_K\operatorname{span}\{V_j(p):p\in \bigcup_{i\in J}X_i(K)\},
\]
where \(\rho_j=0\) for \(j<0\). “General” means simultaneously in the finitely many open conditions in degrees \(0,\ldots,\max_a D_a\). We allow ordinary general points by using \(X_i=\mathbf P^{n-1}\) for one group. For groupwise support choices, let \(I_a\subseteq[m]\) be such that \(E_a=\bigcup_{i\in I_a}E^{(i)}\).

For every subset of selected points \(S\subset E\), the degree-\(j\) evaluation rank is
\[
 r_j(S)=\min_{J\subseteq[m]}\bigl(\rho_j(J)+|S\setminus E_J|\bigr),
 \qquad E_J=\bigcup_{i\in J} E^{(i)}.                                    \tag{2}
\]
Indeed each point slot in group \(i\) ranges over a set of vectors spanning the same subspace. By Rado's independent-representative theorem, the maximum rank is the minimum over subsets of slots of the dimension of the sum of their subspaces plus the number of unselected slots. For a fixed set of represented groups the minimum includes all their available slots. Including a group with no slot cannot improve the right side since the span dimension cannot decrease. A determinant witnessing independence of representatives in the spanning subspaces is multilinear, so it remains nonzero for some choices from the actual available evaluation vectors. Equivalently one can apply Rado directly to finite spanning lists of point evaluations, one list per group, allowing the same list for all its slots. Rank maxima are open conditions. Taking the finite intersection of these opens (all degrees and labelled subsets), on the irreducible product of the \(X_i\)'s gives simultaneous (2). The density hypothesis ensures that choices exist over \(K\). In the applications with positive-dimensional distinct strata one can take all the points distinct, avoiding intersections with other strata.

Apply matroid intersection to (1) and the union rank theorem to its second matroid. If \(j_a=D_a-k\), these give
\[
 H_k=\min_{S\subseteq E,\ T\subseteq E\setminus S}
 \left[r_k(S)+|(E\setminus S)\setminus T|+\sum_{a=1}^t r_{j_a}(T\cap E_a)\right].
\]
Substitute (2) in each term. Introduce a set \(J\subseteq[m]\) on the first rank term and sets \(J_a\subseteq I_a\) on the other rank terms (discarding groups outside \(I_a\) never increases cost). For a point in group \(i\), placing it in \(S\) has cost \(\mathbf1_{i\notin J}\), placing it in \((E\setminus S)\setminus T\) has cost one, and placing it in \(T\) costs \(\sum_a\mathbf1_{i\in I_a\setminus J_a}\). The minimum of these three possibilities is zero except when \(i\notin J\) and \(i\) belongs to some \(I_a\setminus J_a\), in which case it is one. Thus
\[
 H_k=\min_{J,\,J_a\subseteq I_a}\left[
 \rho_k(J)+\sum_a \rho_{j_a}(J_a)+
 B\!\left(\Big(\bigcup_a(I_a\setminus J_a)\Big)\setminus J\right)
 \right].                                                               \tag{3}
\]
In particular for a common support with a common degree \(D\), the sets \(J_a\) may all be replaced by their intersection: the final cost stays unchanged, and the other costs cannot rise. Writing \(j=D-k\), we have the exact reduced formula
\[
 H_k=\min_{\substack{J,J'\subseteq[m]\\J\cap J'=\varnothing}}
 \bigl(\rho_k(J)+t\,\rho_j(J')+B([m]\setminus(J\cup J'))\bigr).              \tag{4}
\]
Disjointness costs nothing since removing any overlap from one set preserves the union and cannot increase its rank.

If the \(X_i\) are distinct geometrically integral hypersurfaces of degrees \(a_i\), put \(N_d=\binom{n-1+d}{n-1}\) for \(d\ge0\), \(N_d=0\) for \(d<0\). The orthogonal of the span defining \(\rho_d(J)\) consists of forms divisible by the product of those defining equations, using density and unique factorization. Hence \(\rho_d(J)=N_d-N_{d-\sum_{i\in J}a_i}\). The function \(x\mapsto N_d-N_{d-x}\) on nonnegative integers has decreasing increments and takes value zero at zero. For any fixed union \(J\cup J'\) of total degree \(w\), the sum of the two rank costs in (4) is a concave function of \(\sum_{i\in J}a_i\in[0,w]\), by piecewise-linear interpolation. Its minimum is at an endpoint, both of which are feasible. This gives
\[
 H_k=\min_{J\subseteq[m]}\left[
 B([m]\setminus J)+
 \min\left\{N_k-N_{k-\sum_{i\in J}a_i},
             \ t\bigl(N_{D-k}-N_{D-k-\sum_{i\in J}a_i}\bigr)\right\}
 \right].                                                               \tag{5}
\]
If there are also \(a\) ordinary general points in projective space, add \(a\) to each right-side term and take the additional minimum with \(N_k,tN_{D-k}\). In (4) any selected full-space group triggers one of these two cost bounds, and putting every group on that side realizes the same bound. Only the degrees of the distinct hypersurfaces enter their union's defining ideal; they need not themselves be in general position.

## 3. Non-SI Gorenstein application

Take \(n=3\) and choose \(a\) ordinary general points off one fixed line and \(b\) general points on it. Let \(L=(L_0,\ldots,L_D)\) be the Hilbert vector of \(t\) general combinations of the corresponding divided powers of degree \(D\). With \(N_k=\binom{k+2}2\), (5) gives the compact formula
\[
 L_k=\min\{N_k,\ tN_{D-k},\ a+\min(b,k+1,t(D-k+1))\}.                     \tag{6}
\]
Let \(e=2d+\epsilon,\ \epsilon\in\{0,1\},\ d\ge4,\ t\ge2,\ D=e-1\). Suppose
\[
 t\binom{d-1}{2}\ \ge\ \binom{d+2}{2}+2+\epsilon.                        \tag{7}
\]
First assume \(t\le N_d+2+\epsilon\); larger codimensions will follow by padding. Choose \(a=N_{d-1}\), \(b=d+3+\epsilon\). Then \(L_1=3\), \(L_D=t\), and
\[
 \begin{split}
 L_k &= N_k &&(0\le k\le d),\\
 L_{d+j} &= N_d+j &&(1\le j\le 2+\epsilon),\\
 L_{D-i} &= \min(tN_i,N_d+2+\epsilon) &&(0\le i\le d-3).
 \end{split}                                                            \tag{8}
\]
For \(k<d\), the bound \(a\ge N_k\) and (7) settle the first line; at \(k=d\), the line contributes at least \(d+1\). For the second line, \(D-k\ge d-3\) and (7) implies \(t(d-2)\ge d+3+\epsilon\), so neither the overall type capacity nor its line cap truncates \(a+k+1=N_d+j\). For the last line, \(k=D-i\ge d+2+\epsilon\) and \(k+1\ge b\). If its line cap \(t(i+1)<b\), then \(t\binom{i+1}{2}\le (d+3)(d-3)/2<a\), so \(tN_i\le a+t(i+1)\); no additional truncation occurs. Otherwise the line cap is \(b\) and (8) follows directly. At \(i=0\), this proves \(L_D=t\) under the imposed bound on \(t\).

Use Stanley's trivial extension of this level algebra to get the Artinian Gorenstein vector
\[
 H=(1,L_1+L_{e-1},\,L_2+L_{e-2},\ldots,L_{e-1}+L_1,1).
\]
Equivalently if the \(t\) generators in the old variables are \(F_a\), use the dual \(\sum_a X_a F_a\) with fresh coefficient variables. A contraction with one \(X\)-derivative gives the pure old-variable inverse-system slice; the all-old derivative gives the complementary rank by transposition; two coefficient derivatives vanish. Thus this identity works with divided powers in every characteristic as well. The codimension is \(r=3+t\).

For \(1\le i\le d-2\), \(H_i=N_i+\min(tN_{i-1},N_d+2+\epsilon)\), an increasing sequence. By (7), \(H_{d-2}=N_{d-2}+N_d+2+\epsilon\). The two entries after that are \(N_{d-1}+N_d+1+\epsilon\) and \(2N_d+\epsilon\). Consequently the first differences at degrees \(d-1,d\) are \(d-1,d\), respectively. They are positive, so unimodality follows by symmetry (the odd case has the central pair equal). But the Macaulay successor of \(d-1\) at degree \(d-1\) is just \(d-1\) (its \((d-1)\)-binomial expansion consists of \(d-1\) entries \(\binom jj\)). This violates the condition for an SI-sequence.

The least integer \(t\ge2\) satisfying (7) always obeys the extra requirement \(t\le N_d+2+\epsilon\), since \(\binom{d-1}2\ge1\). Appending any number of independent one-variable divided powers of degree \(e\) adds one per variable to every positive, nonterminal entry, without altering the two decisive differences or unimodality. Thus (7) gives the asserted range for arbitrary larger \(t\) as well. For example \(e=12,t=3\) gives \((1,6,15,28,45,50,56,50,45,28,15,6,1)\); \(e=8,t=6\) gives \((1,9,23,26,30,26,23,9,1)\). Even and odd thresholds give exactly the added sufficient ranges listed at the start; no necessity within or outside this construction is asserted.
