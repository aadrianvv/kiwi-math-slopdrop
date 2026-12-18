# Rational actions are weakly equivariantly normal, with a locally precompact proximity theorem

**Theorem.** Suppose a locally precompact Hausdorff group \(G\) acts continuously on a Lindelöf Tychonoff space \(X\). For any \(A,B\subset X\), the following are equivalent:
1. their image closures in the maximal equivariant compactification \(\beta_G X\) are disjoint;
2. some identity neighborhood \(V\) satisfies \(\overline{VA}\cap\overline{VB}=\varnothing\), with closures in \(X\).

In particular all such actions are \(G\)-Tychonoff (properly equivariantly compactifiable), and disjoint closed invariant subsets are separated by a bounded right uniformly continuous function. This answers the literal [Megrelishvili 2007 Question 3.3](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=5) and [Google–Megrelishvili 2009 Question 8.15](https://u.cs.biu.ac.il/~megereli/SMIRNOV.pdf#page=33) affirmatively: both ask whether every second-countable Tychonoff \(\mathbb Q\)-space is weakly \(G\)-normal. Here \(\mathbb Q\) has its usual subspace group topology, and is locally precompact in \(\mathbb R\). This also proves proper equivariant compactifiability for every Lindelöf Tychonoff action of the infinite cyclic group with its p-adic topology, but is not a claim about the unrestricted \(V\)-group questions in [2007 Question 2.3](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=3).

The condition in (2) is stronger than the ordinary \(\pi\)-disjoint condition \(VA\cap VB=\varnothing\) in [Definition 3.1](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=4). Thus there is no conflict with the cited non-\(G\)-normal action of \(\mathbb Q\) by translations on \(\mathbb R\). The theorem extends the proximity separation criterion of [Megrelishvili 2023, Theorem 4.8](https://u.math.biu.ac.il/~megereli/23MaxEqComp_TopAppl.pdf#page=16) from locally compact groups to locally precompact ones in the stated Lindelöf phase-space range. That theorem covers arbitrary Tychonoff phase spaces when the acting group is locally compact; its following Remark 4.9 gives the contrasting obstruction for non-locally-compact **Polish** groups. The groups of primary interest here need not be complete. Targeted exact-phrase and literature searches found no earlier result giving this Lindelöf phase-space generalization or answering the two stated rational-action questions.

## 1. Opening two closed sets by a common scale

Here local precompactness is used only as follows: there are precompact identity neighborhoods \(L\) as small as desired, so for every identity neighborhood \(R\) one has \(L\subset F R\) for a finite \(F\subset L\). The centers can be taken from \(L\) by first covering with a smaller symmetric \(R'\) satisfying \((R')^{-1}R'\subset R\), and replacing a chosen center by a point of \(L\) from each translate that meets \(L\). This is the usual local precompactness condition for a subgroup of a locally compact group. All identity neighborhoods used for multiplications below can be taken open and symmetric.

Suppose \(C,D\) are closed subsets such that \(\overline{VC}\cap D=C\cap\overline{VD}=\varnothing\) for some identity neighborhood \(V\). We show there are open neighborhoods \(P\supset C\), \(Q\supset D\) and an identity neighborhood \(W\) with \(WP\cap WQ=\varnothing\).

Fix a single symmetric precompact \(L\subset V\). For each \(c\in C\), choose an open \(J_c\) about \(c\) with \(\overline{J_c}\cap VD=\varnothing\), by regularity and \(c\notin\overline{VD}\). By joint continuity take open \(U_c\ni c\) and an identity neighborhood \(R_c\) with \(R_c U_c\subset J_c\). If \(L\subset F_c R_c\) with \(F_c\subset L\) finite, then
\[
  \overline{L U_c}\ \subset\ \bigcup_{a\in F_c}a\overline{J_c},
  \qquad \overline{L U_c}\cap D=\varnothing
\]
because \(a^{-1}D\subset VD\). The analogous neighborhoods \(U'_d\) satisfy \(\overline{L U'_d}\cap C=\varnothing\). The closed sets \(C,D\) are Lindelöf. Extract countable covers \((U_i)_{i\ge1}\) and \((U'_j)_{j\ge1}\) from these neighborhoods (repeat terms if a cover is finite; empty sets are trivial) and put
\[
 P=\bigcup_{i\ge1}\left(U_i\setminus\bigcup_{j\le i}\overline{LU'_j}\right),
 \qquad
 Q=\bigcup_{j\ge1}\left(U'_j\setminus\bigcup_{i\le j}\overline{LU_i}\right).
\]
The subtractions are finite unions of closed sets and do not remove points of the respective \(C,D\), so \(P,Q\) are the asserted open neighborhoods. If \(p\) is in piece \(i\) of \(P\) and \(q\) in piece \(j\) of \(Q\), \(q\in Lp\) contradicts the subtraction for \(Q\) when \(i\le j\), and by symmetry of \(L\) contradicts the subtraction for \(P\) when \(j<i\). Thus \(LP\cap Q=\varnothing\), and take \(W=W^{-1}\) with \(W^2\subset L\).

## 2. Insertion preserving closure separation

Write \(C\perp D\) if \(\overline{VC}\cap\overline{VD}=\varnothing\) for some identity neighborhood \(V\). For closed \(C\perp D\), we prove there is an open \(U\) with
\[
    C\perp (X\setminus U),\qquad \overline U\perp D .
\]
Choose \(V_1\) with \(V_1^2\subset V\), and apply §1 to the enlarged closed sets \(C_1=\overline{V_1 C}\), \(D_1=\overline{V_1 D}\), using \(V_1\) as their neighborhood in that section's assumptions. Indeed \(\overline{V_1 C_1}\subset\overline{VC}\) and \(\overline{V_1 D_1}\subset\overline{VD}\), by continuity of each group translate. We obtain \(P\supset C_1,Q\supset D_1\) open, with \(WP\cap WQ=\varnothing\). Set \(U=W_0P\), with \(W_0=W_0^{-1}\) and \(W_0^2\subset W\).

For a symmetric identity neighborhood \(L_0\subset V_1\cap W_0\), one has
\[
   \overline{L_0 C}\subset C_1\subset P,\qquad
   \overline{L_0(X\setminus U)}\cap P=\varnothing.
\]
For the second assertion, if \(\ell z\in P\) with \(\ell\in L_0\), then \(z\in W_0P=U\); the closure still misses the open \(P\). This proves the first separation. For the second,
\[
   \overline{L_0\overline U}\ \subset\ \overline{L_0U}\
       \subset\ \overline{WP},\qquad
   \overline{L_0D}\subset D_1\subset Q\subset WQ .
\]
The first inclusion follows by continuity for each individual \(\ell\); and the open \(WQ\) misses \(\overline{WP}\). This proves insertion, in particular \(C\subset U\) and \(\overline U\cap D=\varnothing\).

## 3. Dyadic Urysohn construction and properness

For closed \(C\perp D\), start with \(U_0=C,\ U_1=X\setminus D\). At each refinement, insert an open set \(U_{(r+s)/2}\) by §2 for consecutive dyadic indices \(r<s\), with input pair \((\overline{U_r},X\setminus U_s)\). The needed separation is precisely the previous refinement invariant, and \(U_0\) is closed. Thus \(\overline{U_r}\subset U_s\) for all dyadic \(r<s\); for consecutive \(r,s\) at each given mesh there is an identity neighborhood \(V_{r,s}\) with \(V_{r,s}\overline{U_r}\subset U_s\).

Set \(f(x)=\inf(\{r:x\in U_r\}\cup\{1\})\). This is the usual continuous \([0,1]\)-valued Urysohn function: for \(0<a<1\), use the open \(U_r\) with \(0<r<a\) to express \(\{f<a\}\), and the open complements of \(\overline{U_r}\) with \(a<r<1\) to express \(\{f>a\}\). It is zero on \(C\), one on \(D\). For a dyadic mesh \(\delta>0\), let \(V_\delta\) be a common symmetric neighborhood contained in all its \(V_{r,r+\delta}\). If \(f(x)\le1-2\delta\), choose the first grid point \(r>f(x)\), so \(x\in U_r,\ r+\delta\le1\), and \(f(gx)\le r+\delta\le f(x)+2\delta\) for all \(g\in V_\delta\). If \(f(x)>1-2\delta\) the same inequality is automatic. Applying it to \(g^{-1}\) gives \(\sup_x |f(gx)-f(x)|\le2\delta\). Hence \(f\in\operatorname{RUC}_G(X)\).

If \(A,B\) are arbitrary and satisfy (2), apply this construction to \(C=\overline A,D=\overline B\), since \(\overline{V\overline A}=\overline{VA}\) by continuity of each translate (and similarly for \(B\)). The extension of \(f\) to \(\beta_G X\) then separates their image closures. Conversely, if these image closures are disjoint, separate them by a continuous \([0,1]\)-valued function on the compact Hausdorff \(\beta_G X\). Its pullback is RUC, so for small enough \(V\) its values on \(VA\) are at most \(1/3\) and on \(VB\) at least \(2/3\); these inequalities survive closure in \(X\). This proves the proximity equivalence.

Disjoint closed invariant sets satisfy (2) with \(VA=A, VB=B\). Finally if \(x\notin D\) with \(D\) closed, continuity at \((e,x)\) gives an open \(O\ni x\) and symmetric neighborhood \(V\) such that \(VO\subset X\setminus D\). Thus \(VD\cap O=\varnothing\). By regularity and continuity shrink the neighborhood to \(V'\subset V\) with \(\overline{V'x}\subset O\). Then (2) holds for \(\{x\},D\), so all points and closed sets are separated by RUC functions. This is precisely the criterion for the canonical map into \(\beta_G X\) to be a topological embedding, as recalled in the [2007 source, §2](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=2).
