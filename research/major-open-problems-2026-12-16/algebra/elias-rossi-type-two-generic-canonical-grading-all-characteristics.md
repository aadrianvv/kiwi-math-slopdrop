# Generic canonical grading in type two, in every characteristic

**Same Elias–Rossi compressed-level package.** For a general compressed local level algebra of type two, embedding dimension \(n\ge2\) and socle degree \(d\ge2\), the exact positive list is
\[
  d\le4\quad\text{for every }n,\qquad
  d=5,6\quad\text{when }n=2.
\]
This holds over any field in the geometric-generic sense. More generally, for socle degrees two or three and every feasible type, the general compressed level algebra is canonically graded in every characteristic.

The main new assertion is the positive arbitrary-\(n\) quartic type-two case, including characteristic two. In characteristic zero, Elias–Rossi [Theorem 3.2 and Example 3.5](https://arxiv.org/pdf/1207.6919#page=10) prove the degree-\(\le3\) and binary degree-four positive claims (credit to De Stefani for compressed level cubics) and give a **special** nongraded compressed ternary quartic of type two. This exceptional example pointed toward a negative generic answer in their final Remark 3.6. There is no contradiction: we prove a **generic** positive answer in exactly that type and degree, simultaneously in every embedding dimension. We use the notation, generic compressed Hilbert proof and normalized tuple-jet map \(T_{m,F}\) of the [binary/high-socle note](elias-rossi-generic-compressed-level-grading-binary-high-socle.md).

## 1. Reduction to the quartic first jet

For \(d=2\), the saturated-layer condition of the main note applies because \(nt\ge B_1\). For \(d=3\), it also applies if \(nt\ge B_2\). Otherwise the general combined map
\[
 \bigoplus_{a=1}^t S_1\longrightarrow P_2,\qquad (\ell_a)\longmapsto\sum_a \ell_a\circ F_a
\]
is injective: it is the transpose of the common degree-two catalecticant, whose generic rank is \(nt\). If \((\sigma_a)\in\ker T_{2,F}\), then all derivative entries \(\partial_i\sigma_a\) therefore vanish individually. This kills the \(\sigma_a\) unless the characteristic is two, in which case each \(\sigma_a\) is a combination of the squares \(x_i^2\). The unit entries detect those squares generically, since already \(F_1=\sum_i X_i^{[3]}\) has independent contractions by them. This is a separate nonempty rank open, which intersects the preceding open. The remaining jets are onto from the unit changes whenever the common annihilator in their degree is zero; that holds in degrees zero and one generically.

For quartic type two the common annihilator in degrees at most two is generically zero, so only \(T_{3,F}\) requires work. The binary case is saturated. For \(n\ge3,d\ge5\), the obstruction of the main note already excludes \(t=2\): at \(d=5\), subtracting \(n(B_2-1)\) from \(2(B_4-2n)\) and dividing by \(n\) gives \((n+1)(n^2-n+6)/12-3>0\) for \(n\ge3\), and larger \(d\) only increases it. The exact binary statement for \(d\ge5\) was already established in the main note.

## 2. Quartics in odd or zero characteristic

For each \(i<j\) choose a scalar \(r_{ij}=r_{ji}\), all distinct, and choose scalars \(\lambda_i\) distinct from every \(r_{ij}\); one may freely extend to an infinite field for rank witnesses. Let \(\epsilon\) be an indeterminate and set
\[
 F_1=\sum_i X_i^{[4]}+\epsilon\sum_{i<j}X_i^{[2]}X_j^{[2]},\qquad
 F_2=\sum_i\lambda_i X_i^{[4]}+\epsilon\sum_{i<j}r_{ij}X_i^{[2]}X_j^{[2]}.
\]
Their quadratic catalecticants preserve the square and mixed-monomial blocks, since only even exponents occur. On mixed quadratics \(x_ix_j\) the diagonal entries are \(\epsilon,\epsilon r_{ij}\); on the squares the two matrices specialize at \(\epsilon=0\) to \(I,\operatorname{diag}(\lambda_i)\). Suppose a pair \((\sigma_1,\sigma_2)\) belongs to the kernel of \(T_{3,F}\), and scale its coefficients so that they are regular at \(\epsilon=0\) and at least one constant coefficient is nonzero.

The coefficient of a squarefree cubic on a triple in the two \(\sigma_a\)'s is killed by the mixed derivative equations for two distinct pairs in that triple: after cancelling \(\epsilon\), the two equations have distinct ratios \(r_{ij}\). For a term \(x_i^2x_j\) with \(i\ne j\), let its coefficients be \(b_1,b_2\). The row \(\partial_i\) in the \(x_ix_j\) column, after cancelling \(2\epsilon\), gives \(b_1+r_{ij}b_2=0\). The square part of the row \(\partial_j\) at \(\epsilon=0\) gives \(b_1^{(0)}+\lambda_i b_2^{(0)}=0\) for the \(i\)-th square. Their different ratios kill both constant coefficients. At \(\epsilon=0\) only pure cubics can therefore remain; the unit contractions with \(F_1|_{\epsilon=0}\) detect those independently. This is a contradiction. No division by three is used; in particular this proves the assertion also in characteristic three.

## 3. Quartics in characteristic two

Use a cyclic numbering of the \(n\ge3\) indices. Take two even quartics
\[
 F_1^0=\sum_i A_i X_i^{[4]}+\sum_{i<j}X_i^{[2]}X_j^{[2]},\qquad
 F_2^0=\sum_i B_i X_i^{[4]}+\sum_{i<j}r_{ij}X_i^{[2]}X_j^{[2]} .
\]
Choose all the \(r_{ij}=r_{ji}\) distinct, and \(A_i\) so the square block of \(F_1^0\) is invertible (its determinant contains the product of its diagonal indeterminates with coefficient one). Keep \(F_1=F_1^0\) and put
\[
 F_2=F_2^0+\epsilon\sum_i X_i^{[3]}X_{i+1}.
\]
The perturbation of its quadratic catalecticant has only off-diagonal square/mixed blocks; from the squares to the mixed block it sends \(x_i^2\) to \(X_i X_{i+1}\). The unordered edges \(\{i,i+1\}\) of the cycle are distinct for \(n\ge3\).

Write the cubic operators uniquely as a squarefree sum plus \(\sum_k x_k u_{a,k}\), with each \(u_{a,k}\) a linear combination of squares. In characteristic two, \(\partial_k\) differentiates that square-linear sum to exactly \(u_{a,k}\). In a hypothetical kernel pair over \(k(\epsilon)\), scale to prevent all constant coefficients from vanishing. At order zero in \(\epsilon\), the mixed derivative equations kill every squarefree coefficient in both operators, by the distinct ratios on pairs of each triple, as in §2.

Let \(U_{k,i}\) be the constant coefficient of \(x_i^2\) in \(u_{2,k}\). Consider order one of the mixed derivative equations, in the row \(\partial_k\) and at a mixed pair \(e\). If \(k\in e\), the squarefree terms never contribute to this position, so \(U_{k,i}=0\) whenever \(e=\{i,i+1\}\) is incident to \(k\). If \(k\notin e=\{i,i+1\}\), consider the three positions associated with the triple \(\{k,i,i+1\}\) (one derivative row for each omitted vertex). If this triple contains just that one cycle edge, the other two positions have no perturbation contribution; their two distinct ratios kill the order-one squarefree coefficients on this triple. The remaining position therefore forces \(U_{k,i}=0\) too.

For \(n\ge4\), the only other possibility is that the triple contains two cycle edges, in which case \(k=i-1\) or \(k=i+2\). Thus a row \(k\) has at most the two possible nonzero entries \(i=k+1,k-2\). For \(n=3\) there is at most one possible nonzero entry by the incident-edge test alone. In all cases these remaining indices are different from \(k\). The order-zero unit conditions \(\sigma_2\circ F_b^0=0\), for \(b=1,2\), in the \(X_k\) coordinate give precisely the square-pairing row \(k\) applied to \(u_{2,k}^{(0)}\). On the remaining at-most-two indices these two equations have columns \((1,r_{ki})^\top\). They are independent (or the sole column is nonzero), hence kill all remaining \(U_{k,i}\). Finally the order-zero square derivative equations and the invertible square block of \(F_1^0\) force \(u_{1,k}^{(0)}=0\) for every \(k\). No constant coefficient can remain, a contradiction. This proves first-jet injectivity on a nonempty coefficient open also in characteristic two.
