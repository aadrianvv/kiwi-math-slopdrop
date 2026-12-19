# The sharp uniform first-half log-concavity window for ternary level Hilbert functions

Research draft, 19 December 2026. Independently checked; no external peer review.

**Theorem.** Let \(R=K[x,y,z]\) over any field, and let \(A=R/I\) be standard graded, Artinian and level with socle degree \(e\), socle type \(t\), and Hilbert vector \(h\). At every interior centre
\[
                        1\le j\le \lfloor e/2\rfloor+1
\]
one has \(h_j^2\ge h_{j-1}h_{j+1}\), with equality only on a constant triple. The cutoff cannot be increased by one for either parity of \(e\): a type-three degree-ten example fails at centre seven, and a type-five degree-five example fails at centre four.

There is a stronger local obstruction. Write \(A^\vee\) for the graded dual, regraded so that its generators are in degree zero, and let \(L\subset R^t\) be its module of relations on those \(t\) generators. If \(r(q)\) is the fraction-field rank of the homogeneous relations through degree \(q\), then a failure at centre \(j\) requires
\[
               2\le r(e-j+1)\le t-1.                            \tag{1}
\]
In particular, this gives a shorter resolution-based proof of the already recorded all-field type-two theorem.

**Scope and priority.** The relevant general question is [Zanello, *Log-concavity of level Hilbert functions and pure \(O\)-sequences*, Theorem 5 and Question 6](https://arxiv.org/pdf/2210.09447#page=5), published in the *Journal of Commutative Algebra* in 2024. The type-two full result is already in [the earlier Kiwi manuscript](zanello-ternary-type-two-level-log-concavity-full.md); it is not counted again. For monomial level algebras, earlier first-half constraints include [Hibi’s flawlessness and monotonicity](https://doi.org/10.1016/0097-3165(89)90025-3) and Hausel’s differentiability as stated in [Boij–Migliore–Miró-Roig–Nagel–Zanello, Theorem 2.4](https://arxiv.org/pdf/1003.3825#page=15). The [AlphaProof Nexus pure \(O\)-sequence problem set](https://arxiv.org/abs/2605.22763) treated the usual monomial first-half log-concavity as a preparatory exercise. Here there is no monomial restriction, and (1) is local in the relation filtration. No unrestricted log-concavity, first-half differentiability, flawlessness or Lefschetz property is asserted.

## 1. The complementary minor

Put \(B_i=\binom{i+2}{2}\) for \(i\ge0\), and \(B_i=0\) for \(i<0\). Set \(\tau=e+3\), and write the minimal graded resolution as
\[
  0\longrightarrow R(-\tau)^t
  \overset{D_3}\longrightarrow\bigoplus_v R(-b_v)
  \overset{D_2}\longrightarrow\bigoplus_u R(-a_u)
  \overset{D_1}\longrightarrow R\longrightarrow A\longrightarrow0.
\]
The last shifts follow from top Koszul homology, since the socle is concentrated in degree \(e\). After graded duality for a finite-length module, \(\operatorname{Ext}^3_R(A,R(-\tau))\) is the regraded dual, with its degree-\(q\) component of dimension \(h_{e-q}\). Thus the rows of \(D_3\) generate \(L\), and the row at index \(v\) has degree \(c_v=\tau-b_v\). Equivalently, if the generators of the inverse system are independent divided-power forms \(F_1,\ldots,F_t\) of degree \(e\), a homogeneous vector \((u_1,\ldots,u_t)\) belongs to \(L\) precisely when \(\sum u_\ell\circ F_\ell=0\).

Let \(d=\min_u a_u\), and let \(m_i=\#\{u:a_u=i\}\). For \(d<i<\tau\) set \(q=e+2-i\). Then
\[
 h_i-2h_{i-1}+h_{i-2}\ \le\ t-r(q)-m_i.                          \tag{2}
\]
To see this, choose \(r(q)\) independent rows of \(D_3\) with \(c_v\le q\), and extend to a set \(T\) of \(t\) independent rows; row generators of degree at most \(q\) span the same fraction-field space as all relations through degree \(q\). Over the fraction field, exactness gives \(\ker D_2=\operatorname{im}D_3\) and \(\operatorname{im}D_2=\ker D_1\). Deleting the columns \(T\) restricts the domain to a complement of \(\ker D_2\), because the chosen rows of \(D_3\) are independent. In the codomain, deleting one row \(u_0\) of degree \(d\) projects \(\ker D_1\) isomorphically to the remaining coordinates, because the generator at \(u_0\) is nonzero. The resulting square minor is therefore invertible. A nonzero determinant term matches each retained column to a distinct retained row with \(a_u<b_v\), since entries of \(D_2\) are in the homogeneous maximal ideal. In particular every retained \(b_v\le i\) is matched to \(a_u<i\). Among deleted columns, at most \(t-r(q)\) have \(b_v\le i\), since \(c_v\le q=\tau-i-1\) implies \(b_v>i\). Including the deleted row of degree \(d<i\) proves
\[
 \#\{u:a_u<i\}\ \ge\ 1+\#\{v:b_v\le i\}-(t-r(q)).
\]
The coefficient of degree \(i\) in \((1-z)^2H_A(z)\) is \(1-\#\{u:a_u\le i\}+\#\{v:b_v\le i\}\) for \(i<\tau\). This gives (2).

## 2. At and before the midpoint

For \(0\le q\le e\), projection to \(r=r(q)\) suitably chosen coordinates is injective on the fraction-field span of the low-degree relations. Consequently
\[
                            h_{e-q}\ge (t-r)B_q.                 \tag{3}
\]
For \(r>0\) the inequality in (3) is strict. Indeed, equality would mean that projection maps \(L_q\) onto \(R_q^r\). Over the fraction field, each omitted coordinate is a fixed rational linear combination of the selected coordinates. Surjectivity implies that each coefficient in these combinations sends all of \(R_q\) into \(R_q\). The degree-\(q\) monomials have greatest common divisor one, so each coefficient is a polynomial; preserving degree makes it constant. Thus some fixed nonzero constant vector \(v\in K^t\) satisfies \(pv\in L_q\) for every \(p\in R_q\). All degree-\(q\) contractions of \(\sum v_\ell F_\ell\) vanish; as \(q\le e\), the perfect pairing implies that this form is zero, contradicting independence.

Assume \(t\ge2\). If \(q>e/2\), (3) and \(h_{e-q}\le B_{e-q}<B_q\) force \(r(q)=t\). If \(q=e/2\), the case \(r=0\) contradicts \(tB_q>B_q\), and \(0<r<t\) contradicts strictness in (3). Hence \(r(q)=t\) for all integers \(e/2\le q\le e\). For \(j\le\lfloor e/2\rfloor+1\), put \(i=j+1\) and \(q=e-j+1\). If \(i>d\), (2) gives nonpositive second difference and the arithmetic–geometric mean inequality gives the desired log-concavity. If \(i\le d\), the left and centre entries are the ambient \(B\)'s and the right entry is at most its ambient value, giving strict log-concavity. The type-one assertion follows from the next section as well, or from the known ternary Gorenstein case.

## 3. Low-rank relations cannot cause failure

The preceding argument already excludes \(r(q)=t\) at any centre \(j\), whether or not it is in the first half. If \(r(q)=0\), all three reversed entries are \(tB_k\) at \(k=e-j-1,e-j,e-j+1\), so the inequality is strict. Suppose \(r(q)=1<t\). For all degrees \(l\le q\), polynomial vectors on this fraction-field line are polynomial multiples of a primitive homogeneous vector \(v\) of degree \(s\), by unique factorization. Set \(F_v=\sum v_\ell\circ F_\ell\), and let \(f\) be its Gorenstein Hilbert function (zero if \(F_v=0\), and with \(f_u=0\) for \(u<0\)). The multiple \(p v\) belongs to \(L\) precisely when \(p\circ F_v=0\). It follows that
\[
              h_{e-l}=U_l=tB_l-B_{l-s}+f_{l-s}\quad(0\le l\le q). \tag{4}
\]
Here (3) gives \(q\le e/2\), so through \(q-s\) the nonnegative indices of \(f\) are in the first half of its socle degree \(e-s\). By [Stanley's theorem on ternary Gorenstein Hilbert vectors](https://doi.org/10.1016/0001-8708(78)90045-2), their first differences form an \(O\)-sequence in at most two variables. Such a sequence is nonnegative, grows as \(u+1\) until its first deficiency, and is subsequently nonincreasing by Macaulay growth. In particular the second difference of \(f\) is at most zero except where its whole triple is ambient.

Set \(k=e-j\), so the largest reversed index in the triple is \(k+1=q\). If \(k+1<s\) or the relevant \(f\)-triple is ambient, (4) gives the strictly log-concave ambient multiple \(tB\). Otherwise \(k+1\ge s\), and the second difference of \(U\) is at most \(t-1\). Its two slopes \(a=U_k-U_{k-1}\), \(b=U_{k+1}-U_k\) satisfy
\[
 a\ge(t-1)(k+1)+s,\qquad b\ge(t-1)(k+2)+s,
\]
by nonnegative first differences of \(f\); these bounds also hold at the seam \(k=s-1\) since the first increment of \(B_{l-s}\) there is one. If the second difference \(b-a\) is nonpositive, use the arithmetic–geometric mean as before. If it is positive, then
\[
 ab\ge(t-1)^2(k+1)(k+2)\ge (t-1)tB_k\ge (b-a)U_k,
\]
which is precisely the desired inequality. This is strict if \(t>2\) or \(s>0\). For \(t=2,s=0\), it is also strict if \(U_k<2B_k\); otherwise \(f_k=B_k\) and the ambient values through \(k\) give the additional strictly positive first slope of \(f\) in the bound for \(a\). This proves (1) and the equality statement.

## 4. Sharpness for both parities

In [Zanello, Theorem 5, p. 6 of the preprint](https://arxiv.org/pdf/2210.09447#page=6), take \(t=3,e=10\) in the generic-form-plus-two-sums-of-six-powers construction. The entries at degrees \(6,7,8\) are \((15+12,10+12,6+12)=(27,22,18)\); indeed \(22^2=484<486=27\cdot18\). This is the first centre outside the cutoff. The construction works in divided powers over every infinite field: take twenty-seven general projective points, the first fifteen used for the compressed summand and two disjoint groups of six used for the other two summands. Require their degree-six evaluation functionals to be independent, the first fifteen to have independent degree-four evaluations, and each group of six to have independent degree-two evaluations. These are simultaneous nonempty open conditions. Contraction of the divided pure power at \(P\) by \(p\) multiplies the lower pure power by \(p(P)\). Thus in orders \(2,3,4\) the first group yields rank \(B_l\) at order \(l\), and each group of six contributes its full six independently.

For the odd example take ten general projective points in degree five, with degree-three evaluations independent and the first six independent in degree two. Let \(F\) be the sum of the first six divided pure powers, and take each of the remaining four as a separate generator. In orders \(2,1,0\) the ranks are \(6+4,3+4,1+4\), giving the degree \(3,4,5\) triple \((10,7,5)\) of the type-five algebra. Since \(49<50\), centre four is already a failure. The evaluation conditions used in both examples exist over any infinite field: evaluations in an affine chart span the dual of polynomials of the indicated bounded degree, and imposing finitely many attained rank conditions on the tuple of points leaves a nonempty open subset. Multiplication by the affine-chart coordinate transfers full sample rank upward, and full ambient rank downward where used above.

