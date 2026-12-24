# Ternary level Hilbert functions with an inverse-system hyperplane of binary forms

Research manuscript, 19 December 2026 UTC. This is a graded commutative-algebra result over any field.

**Theorem.** Let \(R=K[x,y,z]\), let \(R^\vee\) be its graded divided-power dual, and let \(W\subset R^\vee_e\) generate the inverse system of the standard graded Artinian level algebra \(A=R/\operatorname{Ann}(W)\). Suppose that for some nonzero linear differential operator \(\ell\in R_1\) the map \(\ell:W\to R^\vee_{e-1}\) has rank at most one. If the level type \(\dim W\) is at most three, then the Hilbert function \(h=(h_0,\ldots,h_e)\) of \(A\) is log-concave. In particular, in codimension three and type two, this applies whenever the inverse pencil contains a nonzero binary form, including after any field extension. There is no restriction on the other form. Conversely, for every type \(t\ge4\) and every infinite field there is a codimension-three example with this same rank-one property whose Hilbert function is not log-concave.

**Scope and prior.** The outstanding case of [Zanello, *Log-concavity of level Hilbert functions and pure \(O\)-sequences*, Theorem 5 and the discussion preceding Question 6](https://arxiv.org/pdf/2210.09447#page=5) asks about all ternary type-two level Hilbert functions; its unimodality counterpart is Question 6(1) (and is already posed within the older [Zanello 2005, Question 6](https://arxiv.org/abs/math/0505678) on the maximal unimodality type). Our result does not cover pencils disjoint from the binary locus. The pure (monomial) \((3,2)\) log-concavity statement was settled by [Tsoukalas et al., Appendix, “Log-Concavity of Hilbert Sequences”](https://arxiv.org/abs/2605.22763), and that statement is neither recovered nor claimed here. [Iarrobino, Theorem 2.1 and Proposition 4.3](https://arxiv.org/abs/2207.10753) proves the ternary Gorenstein and the binary level cases. [El Khoury–Jayanthan–Srinivasan, Corollary 3.2 and preceding discussion](https://arxiv.org/pdf/1304.0305#page=13) treat unimodality with a pure power by a different lifting (the printed display uses a power one degree lower, although the surrounding discussion refers to type two). We did not find the binary-pencil or arbitrary-type rank-one condition in targeted searches.

## 1. A cancellation inequality for a ternary Gorenstein resolution

Write \(\Delta^2 f_i=f_i-2f_{i-1}+f_{i-2}\), extending Hilbert functions by zero to negative degrees. For a nonzero degree-\(e\) inverse form \(F\), put \(I=\operatorname{Ann}(F)\) and \(f_i=\dim (R/I)_i\). Write \(d_0,d_1,\ldots,d_{m-1}\) for the degrees of the minimal generators of \(I\) with \(d=d_0\) the minimum, put \(\tau=e+3\), and set \(m_i=\#\{j:d_j=i\}\). Then
\[
             \Delta^2 f_i+m_i\le 0\qquad (d<i<\tau-d).              \tag{1}
\]
Indeed, the minimal Gorenstein resolution is self-dual with last shift \(\tau\); the middle matrix has entry in row \(u\), column \(v\) of homogeneous degree \(\tau-d_u-d_v\), and every nonzero entry has positive degree. The latter is minimality. These are standard graded Gorenstein resolution facts (also in [Buchsbaum–Eisenbud](https://doi.org/10.2307/2373926)); no characteristic restriction or alternating-matrix argument is needed. The determinant of the submatrix deleting the row and column of \(d_0\) is nonzero: over the fraction field the middle matrix has rank \(m-1\), and its adjugate is a nonzero scalar multiple of the outer product of its right and left kernel vectors. The two kernel vectors are the terminal generator vector and the first generator row; their coordinates at \(0\) are nonzero, choosing the dual bases so that both correspond to \(d_0\). Thus a nonvanishing term in that determinant matches each remaining column \(v\) to a distinct remaining row \(u\) with \(d_u+d_v<\tau\). In particular \(2d<\tau\).

For \(i<\tau-d\), the columns with \(d_v\ge\tau-i\) do not include column \(0\), and their matched rows have \(d_u<i\). Since row \(0\) is an extra row of degree \(<i\) when \(d<i\), we have
\[
 \#\{u:d_u<i\}\ \ge\ 1+\#\{v:d_v\ge\tau-i\}.
\]
The resolution gives \(\Delta^2 f_i=1-\#\{u:d_u\le i\}+\#\{v:d_v\ge\tau-i\}\) for \(0\le i<\tau\), which proves (1).

## 2. The binary summand costs no more than those cancellations

If \(\ell W=0\) this is the binary level case (or fewer effective variables), already covered by Iarrobino. Assume the rank is one, \(W=KF\oplus V\) with \(V=\ker(\ell|_W)\), and let \(V\ne0\); if \(W=KF\), use the ternary Gorenstein case. Set \(J=\operatorname{Ann}(V)\) and \(S=R/(\ell)\). We have \(J=(\ell,J')\) in the sense that \(J\) is the inverse image of the binary level ideal \(J'\subset S\). The binary quotient \(B=S/J'\) has socle in degree \(e\). If \(L'=J'+\overline I\) in \(S\), then the intersection exact sequence gives
\[
                    h_i=f_i+\dim (L'/J')_i .                     \tag{2}
\]
The Hilbert numerator with denominator \((1-z)^2\) of the difference \(L'/J'\) is the numerator of \(S/J'\) minus that of \(S/L'\). The last syzygies for \(S/J'\) all have degree \(e+2\), since the top Koszul homology in two variables is the socle shifted by two. Every minimal generator of \(L'\) comes from a homogeneous generating list consisting of the minimal generators of \(J'\) and the images of the \(m\) chosen generators of \(I\); counts at each degree of a minimal generating set cannot exceed the counts in any such list. For \(i\le e+1\) the coefficient of the numerator in question is consequently at most
\[
 \#\{\text{minimal generators of }L'\text{ in degree }i\}
 -\#\{\text{minimal generators of }J'\text{ in degree }i\}
 \ \le\ m_i .
\]
Here the omitted term is minus the number of degree-\(i\) last syzygies of \(S/L'\). Combining with (1), \(\Delta^2 h_i\le0\) for \(d<i<\tau-d\). Hence for every interior center \(j\) in \(d\le j\le e+1-d\), arithmetic–geometric mean proves log-concavity, with equality only on a constant triple.

## 3. Initial and terminal indices

For \(i<d\), \(h_i=f_i=\binom{i+2}{2}\), because \(R/I\) already fills the ambient degree. In every degree \(h_i\le\binom{i+2}{2}\). Strict log-concavity of that binomial profile proves the assertion at the remaining initial centers \(1\le i\le d-1\), since at the last such center only the right entry may lie below the profile.

For the other end, the degree \(e-k\) inverse derivatives of \(F\) meet those of \(V\) only in zero if \(k\le d-2\). In fact if \(p\circ F\) with \(\deg p=k\) is in the inverse system generated by \(V\), then \(\ell p\in I\). Its degree is \(k+1<d\), so \(p=0\). Therefore with \(g\) the Hilbert function of \(B\), Gorenstein symmetry of \(f\) gives
\[
 h_{e-k}=U_k:=\binom{k+2}{2}+g_{e-k}\quad(0\le k\le d-2),           \tag{3}
\]
and the same expression bounds \(h_{e-(d-1)}\) from above. The upper bound uses only the sum of the two derivative-space dimensions, not any symmetry of \(B\). The unhandled interior centers \(j\ge e+2-d\) correspond to \(1\le k=e-j\le d-2\). At such centers both the center and the neighbor at \(k-1\) are exact in (3); the neighbor at \(k+1\) is at most its displayed reference value.

Write \(b=\dim V\in\{1,2\}\) for the positive direction of the theorem. The binary resolution of \(B\) has numerator \(1-\sum_{r=1}^{b+1} z^{a_r}+b z^{e+2}\), where the \(a_r\) are the binary generator degrees; there are \(b+1\) generators by ranks, and \(\sum a_r=b(e+2)\) because the numerator has a double zero at \(1\). All \(a_r\le e+1\) since \(B_{e+1}=0\). With \(l_r=e+1-a_r\), apply \((u)_+=u+(-u)_+\) to the direct coefficient formula for \(g_{e-k}\) to obtain
\[
     w_k:=g_{e-k}=b(k+1)-\sum_r(k-l_r)_+,\qquad
     l_r\ge0,\quad\sum_r l_r=e+1-b.                               \tag{4}
\]
Here \(0\le k\le e\). In particular \(w\) is concave, with integer slopes between \(-1\) and \(b\).

At a tail center \(k\), if \(U_{k+1}-2U_k+U_{k-1}\le0\), arithmetic–geometric mean suffices. Otherwise the second difference is one, and \(w\) has a common integral slope \(s\) on this triple. Put \(A_k=\binom{k+2}{2}\). The reference log-concavity deficit \(U_k^2-U_{k-1}U_{k+1}\) is then
\[
                   (k+1+s)(k+2+s)-(A_k+w_k).                   \tag{5}
\]
For \(s\ge1\) this is positive by \(w_k\le2(k+1)\); for \(s=0\) it is positive by \(w_k=w_{k-1}\le2k<A_k\). Finally \(s=-1\) requires all \(l_r\le k-1\) by using the slope from \(k-1\) to \(k\). Then \(w_k=e-k+1\) and \(e\le (b+1)k-2\). Also \(d\le\lfloor(e+2)/2\rfloor\) by the matching in §1, and \(k\le d-2\) by this tail range, so \(e\ge2k+2\). The \(b=1\) case is impossible. For \(b=2\) one has \(k\ge4\), and (5) equals \((k^2+k-4)/2-e\ge k(k-5)/2\), which is nonnegative for \(k\ge5\).

The sole remaining numerical case is \(b=2,k=4,e=10,d=6\). All three \(l_r\) then equal \(3\). The reference values at \(k=3,4,5\) are \(18,22,27\), but the last term is the actual degree-five value \(h_5\le\binom{7}{2}=21\). Thus \(22^2>18h_5\). This finishes the positive assertion.

In type two the inequalities are strict off constant triples. In type three there is one additional equality possibility, only at \((e,j)=(13,8)\): the bound in (5) can be zero only at \(k=5,e=13\), with all \(l_r=4\), and then the decreasing triple \((36,30,25)\) needs equality in the derivative-space upper bound at degree \(7\). The latter is attainable over any infinite field: take \(V=\langle Y^{[4]}Z^{[9]},Y^{[9]}Z^{[4]}\rangle\) with \(\ell=x\), and choose \(F\) so that \(x\circ F\) has a nonsingular middle catalecticant in degree six. Such an \(F\) exists by surjectivity of divided-power contraction by \(x\) and the evaluation construction below with degree \(12\) and evaluation degree \(6\). The nonsingularity eliminates overlap at degree \(7\) and ensures \(d\ge7\), as needed.

## 4. Sharpness in every larger type

Fix \(b=t-1\ge3\), take \(e=3b+1\), and use dual variables \(X,Y,Z\) with \(\ell=x\). Let \(V\) be generated in degree \(e\) by the binary monomials with \(Y\)-exponents \(2+3r,\ 0\le r<b\). At order two the \(Y\)-exponents of their derivatives form the disjoint intervals \([3r,3r+2]\); these cover \(0,\ldots,e-2\). Therefore the order-two derivatives span the full binary component, and \(g_{e-k}=e-k+1\) for \(k=2,3,4\).

Take a ternary inverse form \(F\) whose annihilator has no nonzero elements through degree five. For an explicit existence proof over any infinite field, select 21 affine points in \(X=1\) giving an invertible evaluation matrix \(E\) on ternary degree-five forms: independence of those polynomial functions allows the points to be chosen successively. Take \(F\) to be the degree-\(e\) linear functional given by the sum of evaluations there. The pairing \((u,v)\mapsto F(x^{e-10}uv)\), for \(\deg u=\deg v=5\), has matrix \(E^{\mathsf T}E\), invertible in any characteristic. Thus no degree-five form annihilates \(F\), nor any smaller-degree form since it could be multiplied to degree five. This construction likewise works with degree-six evaluation and \(e=12\) in the preceding equality example. In the present construction \(x\circ F\ne0\), and \(F\notin V\); the whole inverse system generated by \(KF\oplus V\) is level of type \(t\) and codimension three.

Now (3) is exact at \(k=2,3,4\). The three reversed entries are \(e+5,e+8,e+12\), with log-concavity deficit
\[
                      (e+8)^2-(e+5)(e+12)=4-e<0 .
\]
This proves the sharp type threshold **under the rank-one condition**. Arbitrary ternary type-two pencils remain outside the conclusion unless they meet the binary locus.
