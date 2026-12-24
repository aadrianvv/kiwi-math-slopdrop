# Type-two even-socle center envelope and sharp quartic level census

Let \(K\) be any field. We count distinct Hilbert vectors of standard graded Artinian level \(K\)-algebras, not isomorphism classes. Write \(N_j(x)=\binom{x+j-1}{j}\) for \(x\ge1\) and \(j\ge1\), and \(N_j(0)=0\).

**Results.** For every even \(e=2m\ge4\), every type-two level vector with codimension \(r\) and penultimate entry \(b=h_{e-1}\) satisfies the exact bound
\[
h_m\le N_m\big(\min\{r,\,2b-r\}\big).
\tag{1}
\]
Uniformly for \(r/2+C_e r^{1/(e-1)}\le b\le 2r\) at large \(r\), the attainable \(h_m\) include an interval with lower endpoint \(O_e(r)\) and upper endpoint differing from the right side of (1) by at most \(O_e(r^{m-1+1/(e-1)})\). In particular the normalized center-maximal profile, for \(b/r\to s>1/2\), is \(\min\{1,2s-1\}^m/m!\).

For quartic type two this gives a closed leading equivalent for both free entries together:
\[
L_{r,2,K}(4)=\frac{7}{12}r^3+O(r^{7/3}).
\tag{2}
\]
Moreover, for every fixed \(t\ge2\), the number of **nonunimodal** socle-four level vectors is
\[
\left(t-\frac12-\frac1{2t^2}\right)r^2+O_t(r^{5/3}).
\tag{3}
\]
Thus the quartic type-two nonunimodal fraction is \(\sim 33/(14r)\). This yields the sharp order in that socle for all fixed \(t\ge2\), jointly with the fixed-socle census exponent from the companion paper.

**Priority and scope.** The original [BMMNZ monograph, Question 9.6(c)](https://arxiv.org/pdf/1003.3825#page=75) asks for a closed asymptotic at fixed socle and type. Our companion settles their Conjecture 5.8 and finds the enumeration exponent, not the general leading constant. [Zanello, *Level Algebras of Type 2*, Theorem 3.5](https://arxiv.org/pdf/math/0411228#page=14) previously gives the exact quartic attainable interval \(b\le h_2\le N_2(r)\) at \(b>r\) in characteristic zero and a stronger exact bound at \(b=r\). This manuscript's difficult new range in (1) is \(b<r\), and (2) counts the whole two-entry region. The closest earlier [Iarrobino pencil theorem](https://arxiv.org/pdf/math/0412361#page=7) is a generic quotient lower bound, not a simultaneous middle-entry upper bound. The earlier Kiwi [type-two exact penultimate projection](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/algebra/zanello-type-two-level-penultimate-exact-projection.md) classifies \(b\) alone; we reuse its shared-monomial block and star-plus-triple point construction. No new claim is made about that one-entry projection. No exact prior for the low-\(b\) center bound, quartic census or quartic nonunimodal equivalent was located. Neither (1) nor (3) is a full leading census at socle degree \(e\ge6\) or at quartic type \(t\ge3\).

## 1. The common-variable obstruction

Use divided power inverse forms \(F_1,F_2\) of degree \(e=2m\) spanning the top of the inverse system. Contractions are the dual operations to multiplication, so no factorial assumptions occur. Let \(U_i\) be the essential variable space of \(F_i\), of dimension \(r_i\). Equivalently its annihilator in the degree-one operator space is precisely the kernel of first contraction on \(F_i\). Put \(C=U_1\cap U_2\), \(w=\dim C\). Because \(A_1\) detects both forms, \(U_1+U_2\) has dimension \(r\), so \(r_1+r_2=r+w\).

Let \(W_i\) be the space of first contractions of \(F_i\), of dimension \(r_i\), and \(W=W_1\cap W_2\), of dimension \(\delta=r_1+r_2-b\). Each \(W_i\subset\Gamma^{e-1}(U_i)\), where \(\Gamma\) denotes the divided dual of a symmetric power. Therefore \(W\subset\Gamma^{e-1}(C)\); extend a basis of \(C\) to bases of \(U_1,U_2\) and their sum and check monomial supports.

For one fixed \(i\), work in the degree-one operator space \(U_i^*\). Write \(A=C^\perp\subset U_i^*\), and let \(P\) be the inverse image of \(W\) under first contraction of \(F_i\). Then \(\dim A=r_i-w\), \(\dim P=\delta\), and every product of an operator from \(A\) and one from \(P\) kills \(F_i\). Choose a basis in four groups for \(A\cap P\), a complement in \(P\), a complement in \(A\), and a complement to \(A+P\). Denote the corresponding **dual variable groups** by \(Y,B,D,Z\), and set \(z=\dim Z\). The common variable space \(C\) is the space on \(B,Z\). Forbidden contractions show that the monomials of \(F_i\) lie in three families:
\[
\Gamma^e(B+Z),\qquad \Gamma^e(D+Z),\qquad
\sum_{y\in Y} y\,\Gamma^{e-1}(Z).
\tag{4}
\]
Indeed an \(A\)-operator and a \(P\)-operator prohibit their combined exponent pattern. A monomial involving a \(Y\)-variable has just one such variable and no \(B,D\) variables; if there is no \(Y\), it cannot involve both \(B\) and \(D\). The fixed pair contraction sends distinct surviving divided monomials to distinct outputs, so this is valid even in small characteristic.

Modulo \(\Gamma^m(C)\), the middle contractions of the first family contribute zero. Those of the second contribute dimension at most \(N_m(v_i)-N_m(z)\) where
\[
v_i=\dim(D+Z)=r_i-\delta=b-r_{3-i}.
\]
For the last family, contractions involving a \(Y\)-operator land in \(\Gamma^m(Z)\); to remain outside the common space they must use \(m\) operators all in \(Z^*\), a space of dimension \(N_m(z)\). This last term exactly offsets the subtraction for the shared \(Z\)-space. Consequently the sum of the two middle contraction spaces has dimension at most
\[
N_m(w)+N_m(v_1)+N_m(v_2)\le N_m(w+v_1+v_2)=N_m(2b-r).
\]
The inequality follows by taking the three pure-block summands in \(w+v_1+v_2\) variables; every \(v_i\ge0\). The additional ambient bound is \(N_m(r)\). This proves (1).

## 2. Attaining the envelope over every field

Here is a characteristic-free point pool. In \(n\) variables use the vectors \(p_S=\mathbf1_S\), \(1\le |S|\le m\). In each degree \(j\ge m\), choose one degree-\(j\) monomial of each support \(S\). Its value on \(p_T\) is \(\mathbf1_{S\subset T}\); thus the evaluation matrix on the pool has a unit triangular square minor (order by support size). This makes evaluation onto the pool, and onto each subset, in all these degrees. Its size \(P_m(n)=\sum_{a=1}^m\binom na\) satisfies \(N_m(n)-P_m(n)=O_e(n^{m-1})\), and \(P_2(n)=N_2(n)\). With the \(n\) singleton points plus any others, a single sum of \(s\) degree-\(e\) evaluations has first and penultimate ranks \(n\), and middle rank \(s\), for every \(n\le s\le P_m(n)\): the complementary evaluation onto the point coordinates makes the derivative ranks exactly the claimed ranks, with complementary degree one detecting all variables.

For \(b>r\), put \(n=r\). The nonsingleton pool contains \(r\) linearly independent points, namely the \(r-1\) stars \(e_1+e_i\) for \(i\ge2\), and \(e_1+e_2+e_3\) outside their span \(x_1=\sum_{i\ge2}x_i\). For \(m=2\), replace the pool point \(e_2+e_3\) by this triple. The pool retains its size and full evaluation ranks in degrees \(j\ge2\): the monomial with support \(\{2,3\}\) vanishes on all unchanged points but not on the triple, and the unchanged submatrix is triangular. For \(m\ge3\) the triple is already in the pool. Let \(F_2\) sum evaluations at \(b-r\) members of the independent list and \(F_1\) at \(s_1\) of the remaining pool points including the \(r\) singletons. First contractions give penultimate ranks \(b-r\) and \(r\) with joint independence by the degree-\((e-1)\) evaluation on their union. The degree-one dimension is \(r\). Middle contractions give exactly \(s_1+b-r\) by onto middle evaluations of the groups and their union. Both forms are independent by onto degree-\(e\) evaluation. Hence the full interval \([b,P_m(r)]\) is attained for \(r<b\le2r\), \(r\ge3\). On \(b=r\), add an isolated \(e\)-th pure divided power as the second form to a one-form pool construction on \(r-1\) variables.

For \(b<r\), put \(q=r-b\), and let \(u(n)\) be the least integer with \(N_{e-1}(u)\ge n\), taking \(u(0)=0\). The function \(n-u(n)\) starts at zero, is unbounded, and increases by 0 or 1. Choose \(n\) with \(n-u(n)=q\), so \(u=O_e((q+1)^{1/(e-1)})\). In \(u\) common variables choose \(n\) distinct divided monomials \(Q_i\) of degree \(e-1\), including all pure divided powers. Add separate variables \(Y_{\ell i}\) in each form \(F_\ell=\sum_i Y_{\ell i}Q_i\) for \(\ell=1,2\). The first and penultimate ranks are \(2n+u\) and \(n+2u\), respectively, by the shared \(Q_i\) contractions and separate independence of the common-variable derivatives (use each pure \(Q_i\)). The middle rank is at most \(3N_m(u)\): contractions involving a \(Y\) land in the common middle space, and each form gives at most \(N_m(u)\) further rows by contracting only common variables.

Now use a disjoint \(R=r-2n-u=2b-r-3u\)-variable block with the single-form point pool added to \(F_1\). On every interior degree these disjoint-block ranks add, since the nonconstant contractions isolate their own variable blocks and positive-degree outputs have disjoint support. The resulting algebra has codimension \(r\), penultimate entry \(b\), and all middle entries from \(a_0+R\) to \(a_0+P_m(R)\), where \(a_0\le 3N_m(u)\) is the low block's middle rank. The top type remains two from the low block. For \(2b-r\ge 3u+1\), the bottom is \(O_e(r)\) and the top is within \(O_e(r^{m-1+1/(e-1)})\) of (1). The assumed lower edge on \(b\) guarantees this. This completes the stated uniform envelope. At \(b/r\to 1/2\), whenever the parameter pair occurs, (1) already forces \(h_m=o(r^m)\).

## 3. Integrating the quartic type-two envelope

For \(m=2\), \(r/2\le b\le2r\) by the level product embeddings in both directions. The unrestricted number of candidate pairs at a given \(b\) is at most \(N_2(\min(r,2b-r))+O(1)\). Away from an \(O(r^{1/3})\) left boundary, §2 gives that many up to \(O(r^{4/3})\) exceptions per \(b\); the bound on the boundary columns is no greater than \(O(r^{2/3})\) per \(b\). Thus total slack is \(O(r^{7/3})\). The Riemann sum at step \(1/r\) of the rescaled upper envelope has limit
\[
\frac12\int_{1/2}^1(2s-1)^2\,ds+\frac12\int_1^2 1\,ds
=\frac1{12}+\frac12=\frac7{12},
\]
with a discretization error \(O(r^2)\) in the unscaled sum. This proves (2).

## 4. Counting the nonunimodal quartic vectors at every fixed type

Write a quartic vector \((1,r,a,b,t)\). The level embeddings give \(r/t\le b\le tr\), and hence \(b\ge t\) for all large \(r\). Nonunimodality is then exactly \(a<\min(r,b)\). Counting all numerical candidates gives the upper bound in (3), by summing \(\min(r,b)\) over the possible \(b\)'s; the Riemann integral on \([1/t,t]\) is \(t-\frac12-\frac1{2t^2}\).

For a matching lower bound let \(u=\lceil(6tr)^{1/3}\rceil\), \(D=t^2-1\), \(J=tu+D\), and \(m_0=\lceil2\sqrt r\rceil\). Reserve two disjoint groups of \(u\) common variables (one per block below), \(2J\) calibration variables and \(m_0\) center-tuning variables. Remaining variables number \(R_0=r-2u-2J-m_0\). Split them as \(tn+n'=R_0\) in two blocks.

* In the low block use \(n\) common cubic divided monomials containing all pure cubes and separate \(Y_{\ell i}\) for each form \(\ell\). Its codimension contribution is \(tn+u\), and its penultimate contribution is \(n+tu\).
* In the high block use \(n'\) variables \(Y_i\) **shared** across the \(t\) forms, and choose \(tn'\) mutually distinct cubic divided monomials \(Q_{\ell i}\) on the high block's \(u\) common variables, with all pure cubes in the first form's list. Such lists exist if \(n'\ge u\) since \(N_3(u)\ge tr\). The forms are \(\sum_iY_iQ_{\ell i}\). Their penultimate rank is \(tn'+\eta\) for some \(0\le\eta\le tu\): the \(Y\)-contractions give all distinct \(Q_{\ell i}\) and the remaining contractions occupy the disjoint sector with a \(Y\). The codimension contribution is \(n'+u\), as third-order contractions on the first form isolate each \(Y_i\) by its distinct cubic, and each common variable via its pure cube. Both low and high blocks have middle rank at most \((t+1)N_2(u)\): either a contraction uses some \(Y\) and lands in the common quadratics, or uses only common variables, with at most \(N_2(u)\) rows per form.
* Each two-variable calibration block always uses \(X^{[4]}+Y^{[4]}\) in the first form, and can optionally use \(X^{[3]}Y\) in the second form. Its penultimate rank changes from 2 to 3 while codimension stays 2; its middle contribution is at most 3. Use \(J\) such blocks. The last, center-tuning block uses the single-form degree-four construction from §2 on \(m_0\) variables, varying its middle rank from \(m_0\) through \(N_2(m_0)>r\), without varying codimension or penultimate rank.

The base penultimate contribution before optional calibrations, excluding the high-block \(\eta\), is \(B_0(n)=m_0+2J+tu+tR_0-Dn\). Given \(b\in[r/t+C_t\sqrt r,tr-C_t\sqrt r]\), choose \(n\) by rounding upward so \(b-tu-(D-1)\le B_0(n)\le b-tu\). For \(C_t\) sufficiently large and all large \(r\) this ensures \(n,n'=R_0-tn\ge u\): at the upper end \(n\ge (C_t\sqrt r-(t-1)(m_0+2J))/D\), while at the lower end \(n'\ge (tb-r)/D-(m_0+2J)/(t+1)-2u-t\). Thus the needed monomial lists exist and the low block guarantees type \(t\). The actual base \(B_0(n)+\eta\) is below or equal to \(b\) and at most \(J\) short, so calibrations give the **exact** target \(b\). With all this held fixed, the middle tuning block now realizes all \(a\) from an integer \(O_t(r^{2/3})\) to beyond \(r\). In each such column at most \(O_t(r^{2/3})\) numerical nonunimodal candidates are missing. The omitted endpoint bands have \(O_t(\sqrt r)\) columns, with \(O(r)\) possible nonunimodal entries per column. Hence the discrepancy is \(O_t(r^{5/3})\), proving (3). For \(t=2\), dividing its leading coefficient \(11/8\) by \(7/12\) gives \(33/14\).