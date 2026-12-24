# Sharp second term for the type-two center and penultimate census

Companion to the [fixed-socle census](boij-migliore-miro-roig-nagel-zanello-fixed-socle-level-census-unimodality.md) and [even-center paper](boij-migliore-miro-roig-nagel-zanello-even-level-center-quartic-census.md). For every fixed even \(e=2m\ge4\), put \(d=e-1\). Over **every field** let \(M_e(r)\) count the distinct pairs \((b,a)=(h_{e-1},h_m)\) of standard graded type-two Artinian level Hilbert vectors of codimension \(r\) and socle degree \(e\). Then
\[
M_e(r)=\frac{1+1/(2(m+1))}{m!}\,r^{m+1}
-\frac{(d!/2)^{1/d}}{\displaystyle\prod_{j=1}^m(j+1/d)}\,r^{m+1/d}
+O_e(r^m).
\tag{1}
\]
At \(e=4\), these are all free entries, so in particular the full answer for that case of [BMMNZ Question 9.6(c)](https://arxiv.org/pdf/1003.3825#page=75) strengthens to
\[
L_{r,2,K}(4)=\frac7{12}r^3-\frac{9\sqrt[3]{3}}{28}r^{7/3}+O(r^2).
\]
For \(e\ge6\) (1) is a projection census only. The new mechanism is to place the variables of the shared-monomial block **inside** the central Gorenstein variables, rather than take disjoint supports. The [previous exact type-two penultimate classification](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/algebra/zanello-type-two-level-penultimate-exact-projection.md) and its Iarrobino–Zanello primary antecedents already address the attainable \(b\) alone. No novelty is claimed for its minimum or interval.

## 1. Sharpening the center upper bound when \(b<r\)

Use \(N_j(x)=\binom{x+j-1}{j}\) for \(x\ge1\), \(N_j(0)=0\), \(j\ge1\). For \(b<r\) set
\[
q=r-b,\qquad p=2b-r,\qquad
u=\min\{z\ge0:N_d(z)\ge q+z\}.
\]
We use the split from §1 of the companion even-center proof, recalling the mechanism. For the two inverse generators \(F_i\), write \(U_i\) for its essential variable space of dimension \(r_i\), and \(C=U_1\cap U_2\) of dimension \(w\). The intersection of their first-contraction spaces has dimension \(\delta=r_1+r_2-b=w+q\) and is supported in \(C\). In \(U_i^*\), let \(A=C^\perp\) and \(P\) be the preimage of this intersection under first contraction. The products \(AP\) kill \(F_i\). Take a basis adapted to the intersection \(A\cap P\), the two separate complements in \(P,A\), and the complement of \(A+P\). The dual variable groups \(Y_i,B_i,D_i,Z_i\), with \(z_i=\dim Z_i\), give a form comprised of a form on \(C=B_i+Z_i\), one on \(D_i+Z_i\), and a term linear in \(Y_i\) with degree-\(d\) coefficients in \(Z_i\). In particular \(\dim Y_i=q+z_i\).

First contractions along \(Y_i^*\) are independent by essentiality of \(U_i\) and lie in \(\Gamma^d(Z_i)\), so \(q+z_i\le N_d(z_i)\) and \(z_i\ge u\). Also \(w\ge z_i\) and \(v_i:=b-r_{3-i}=\dim(D_i+Z_i)\ge z_i\). The earlier estimate bounds the total middle rank by \(N_m(w)+N_m(v_1)+N_m(v_2)\): outside \(\Gamma^m(C)\), the middle contractions of the term linear in \(Y_i\) cost at most \(N_m(z_i)\), exactly offset by subtracting the shared \(\Gamma^m(Z_i)\) in the \(D_i+Z_i\) term. Since \(w+v_1+v_2=p\) and all three are at least \(u\), discrete convexity of \(N_m\) gives
\[
p\ge3u,\qquad a\le N_m(p-2u)+2N_m(u).
\tag{2}
\]
The necessary condition \(p\ge3u\) is equivalent to the prior exact feasibility condition on \(b\) alone, \(q\le N_d(\lfloor p/3\rfloor)-\lfloor p/3\rfloor\).

## 2. Attainment together with interval filling

For every \(q>0,p\ge3u\), put \(w=p-2u\ge u\) and \(n=q+u\). In \(w\) common variables \(C\) reserve \(u\) of them as \(Z\), and choose \(n\) distinct divided monomials \(Q_i\) of degree \(d\) in \(Z\), including all pure divided powers. Add disjoint \(n\)-variable groups \(Y_{\ell,i}\) to the two forms and take
\[
F_\ell=F_0(C)+\sum_{i=1}^{n}Y_{\ell,i}Q_i(Z),\qquad \ell=1,2.
\]
Use for \(F_0\) the sum of degree-\(e\) point evaluations at any \(s\) selected \(0/1\) points \(p_S=\mathbf1_S\), \(1\le |S|\le m\), containing all \(w\) singleton points. For each degree \(j\ge m\), evaluation on any such subset is onto by one monomial of degree \(j\) on each selected support and the triangular incidence \(S\subset T\).

The two forms have independent top terms in their separate \(Y\) groups. Their combined penultimate space has three independent contributions:
* the \(n\) independent \(Q_i\) from \(Y\)-contractions;
* the \(w-u\) contractions of the shared \(F_0\) along the \(C\setminus Z\) variables, independent modulo \(\Gamma^d(Z)\);
* \(2u\) further rows from \(Z\)-contractions of the two generators, independent modulo the pure \(C\) space by their separate \(Y\)-mixed supports and the retained pure \(Q_i\)'s.

For the second assertion, use the triangular evaluation minor on the selected supports **not contained in \(Z\)**, using the degree-\(d\) monomials with the respective same supports. All point powers with support in \(Z\) vanish on these tests. Thus a point-power combination in \(\Gamma^d(Z)\) has zero coefficient at every selected outside point. If it is the contraction of \(F_0\) by an operator on \(C\setminus Z\), its coefficients at the outside singleton points are exactly that operator's coordinates, forcing zero. The same row independence shows no simultaneous linear annihilator: the \(Z\)-part would give nonzero mixed output, the \(C\setminus Z\) part nonzero modulo the \(Z\) outputs, and the remaining \(Y\)-coordinates are detected individually in their form. Hence the two required dimensions are exactly \(r=w+2n=p+2q\), \(b=n+w+u=p+q\).

The middle rank is at least \(s\), by projection of the middle contractions along \(C\) to their pure \(C\) part, the middle catalecticant of \(F_0\). Its upper bound in this construction is \(s+3N_m(u)\): additional pure rows from contractions involving some \(Y\) lie in \(\Gamma^m(Z)\), and each \(Y\)-mixed sector is generated by contractions by \(m\) \(Z\)-operators. Let \(s\) run consecutively from \(w\) to \(P_m(w)=\sum_{j=1}^m\binom wj\) by adding one point at a time. Adding the same point to both generators gives a rank-at-most-one update to the combined catalecticant whose domain is the direct sum of the two contraction domains, because the two updates have the same one-dimensional output line. Thus the integer ranks change in absolute value by at most one. All intermediate ranks between the two extremal constructions are attained, even without monotonicity of the ranks. The resulting column of attainable \(a\)'s starts at or below \(w+3N_m(u)\) and reaches at least \(P_m(w)\). This rank argument needs no generic coefficients or determinant-sign assumption.

## 3. Summing the columns

Let \(C_e(r,b)\) be the number of attainable \(a\)'s at fixed \(r,b\). Since \(u=(d!q)^{1/d}+O_e(1)\), \(N_m(u)=O_e(r^{m/d})=O_e(r^{m-1})\), and \(P_m(w)=N_m(w)+O_e((w+1)^{m-1})\), the two sides just proved yield
\[
C_e(r,b)=N_m(p-2u)+O_e(r^{m-1})
=\frac{p^m}{m!}-\frac{2p^{m-1}(d!q)^{1/d}}{(m-1)!}+O_e(r^{m-1})
\tag{3}
\]
whenever \(r/2\le b<r\) and \(p\ge3u\). For the last expansion, the quadratic-in-\(u\) error is \(O_e(r^{m-2+2/d})=O_e(r^{m-1})\). The expansion on the right of (3) also holds when \(p<3u\): the column is empty by (2), and both displayed terms have size \(O_e(r^{m/d})\). This handles the lowest interval without evaluating binomials at negative arguments.

For \(r\le b\le2r\) the old point-pool construction realizes middle interval \([b,P_m(r)]\) at \(b>r\), and the construction using one isolated second form works for \(b=r\). Thus the number of choices there is \(N_m(r)+O_e(r^{m-1})\); outside \([r/2,2r]\) the level pairing excludes any column.

Summing (3) using \(q=r-b\), \(p=r-2q\), gives the leading integral \(\int_0^{1/2}(1-2x)^m dx=1/(2(m+1))\), in addition to the high columns. The second coefficient is
\[
\frac{2(d!)^{1/d}}{(m-1)!}\int_0^{1/2}(1-2x)^{m-1}x^{1/d}\,dx
=\frac{(d!/2)^{1/d}}{\prod_{j=1}^m(j+1/d)}.
\]
The substitution \(y=2x\) gives the beta integral and \(m-1\) integrations by parts give the displayed product. Both integrands have bounded variation on their compact interval, so Riemann-sum errors are \(O(1/r)\) in the normalized sums, below \(O(r^m)\) in (1). The uniform column errors sum to \(O_e(r^m)\), proving the claim.