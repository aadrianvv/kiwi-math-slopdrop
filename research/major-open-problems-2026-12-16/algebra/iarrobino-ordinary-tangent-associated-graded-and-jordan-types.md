# Ordinary local complete intersections: initial ideals and Lefschetz strings

Research manuscript, 19 December 2026 UTC. This is a companion to the [ordinary Hilbert-profile classification](iarrobino-local-complete-intersection-ordinary-tangent-hilbert-profiles.md) and its [symmetric-decomposition theorem](iarrobino-ordinary-tangent-symmetric-decomposition.md). It computes the associated graded algebra, not just its Hilbert vector, on the full ordinary uniform-tangent class. It then computes the generic Jordan degree type, the sequential Jordan type, and all symmetric-layer Jordan degree types in the higher-section range. The last is a calculation of the invariant proposed by [Altafi–Iarrobino–Macias Marques, Question 3.12](https://arxiv.org/pdf/2307.00957#page=21) in this class, not an answer to their general irreducible-components question.

## 1. The actual initial ideal for every branch-order list

Use the notation of the companions: \(K\) is infinite of arbitrary characteristic, the reduced complete-intersection tangent points split over \(K\) and their evaluation flags \(E_q\subset K^N\) are uniform of rank \(r_q\). The transverse linear parameter is \(t\), and its multiplication on the normalized evaluation spaces is the inclusion \(E_q\subset E_{q+1}\). The curve \(B\) embeds in \(T=K[[t]]^N\) with \(\mathfrak m_B^q=B\cap t^qT\), and \(\rho=\min\{q:r_q=N\}\) is its conductor exponent. Let \(h_s=t^{\nu_s}a_s(t)\), \(u_s=a_s(0)\ne0\), on branch \(s\), and \(A=B/hB\). Assume \(h\) is a nonunit and all \(\nu_s\) are finite. The split/infinite-field assumptions concern realizability and generic specialization, not a division by small integers.

Fix \(q\ge0\). For \(j\ge0\) put \(U_j=\{s:q-\nu_s>j\}\), \(V_j=\{s:q-\nu_s=j\}\), and
\[
 j_*=\min\{j\ge0:r_j>|U_j|\}.
\]
It exists even if all \(q-\nu_s<0\), since \(U_j\) is eventually empty and \(r_j\ge1\). On normalized branch coordinates the degree-\(q\) initial ideal \(J_q\subset E_q\) of \(hB\) is exactly
\[
 J_q=\operatorname{diag}(u_s)
     \left(K^{U_{j_*}}\oplus
       \operatorname{pr}_{V_{j_*}}\ker(E_{j_*}\longrightarrow K^{U_{j_*}})\right).       \tag{1}
\]
The two summands are supported on their named disjoint sets and extended by zero to \(K^N\). Empty sets give zero summands. In particular for \(q<\min\nu_s\) the formula gives \(J_q=0\).

Indeed \(h b\in \mathfrak m_B^q\) requires the coefficient of \(b_s\) at each degree \(j\) to vanish on \(U_j\), and the degree-\(q\) output on \(V_j\) is \(u_s\) times the degree-\(j\) coefficient of \(b_s\). Branches with \(q-\nu_s<0\) contribute zero. For \(j<j_*\) the coefficient vector is globally zero: the preceding prefix is zero by induction and projection of \(E_j\) onto \(U_j\) is injective. At \(j_*\) its permitted space is precisely the kernel in (1). For \(j>j_*\), the prefix of any lift leaves an affine translate of \(E_j\) as the available coefficient vectors. Here \(U_j\cup V_j\subset U_{j_*}\) and \(|U_{j_*}|<r_{j_*}\le r_j\). Therefore restriction onto the union is surjective, so it is possible to require zero on \(U_j\) and independently choose **every** entry on \(V_j\), regardless of the previous prefix. These later equality sets partition \(U_{j_*}\). Only finitely many jet constraints occur; afterwards complete the chosen lift arbitrarily. This proves (1).

The spaces \(E_q\) with componentwise products already give \(\operatorname{gr}B\). Thus (1) determines \(\operatorname{gr}A\) as a graded algebra from the normalized tangent configuration and the labeled leading branch terms alone. Higher coefficients of \(h\), or changes in the curve keeping those tangent data, do not affect this associated graded algebra. This statement includes low orders, but does not assert that their leading units can be prescribed arbitrarily.

## 2. Strong Lefschetz and exact strings

Now suppose \(\min_s\nu_s\ge\rho\). For each **fixed** \(B,t\) and each fixed labeled list \(\nu_s\), there is a nonempty Zariski open subset of \((K^\times)^N\) of leading units \(u_s\) such that \(t\) is strong Lefschetz on \(\operatorname{gr}A\). All such units occur, since \(t^\rho T\subset B\). The Jordan degree strings in the graded algebra are the nested nonempty intervals
\[
        [\,b_{N+1-s},\ b_s+\nu_{(s)}-1\,],\qquad 1\le s\le N,                         \tag{2}
\]
where \(\nu_{(s)}\) are in increasing order and \(b_s=\min\{j:r_j\ge s\}\). The ordinary Jordan type on \(A\) has these interval lengths; that on every \(A/\mathfrak m_A^q\) has the lengths after intersecting each interval with \([0,q-1]\). If the branch orders are pairwise distinct, these conclusions hold for every section with those orders and every transverse linear \(t\), with no generic-unit restriction.

For the proof, \(J_i=0\) for \(i<\rho\) and \(E_j=K^N\) for \(j\ge\rho\). The multiplication \(t^{j-i}\) for \(i\le j<\rho\) is injective, and for \(\rho\le i\le j\) is surjective. For \(i<\rho\le j\) maximal rank is precisely generic position of \(E_i\) and \(J_j=\operatorname{diag}(u)W_j\), where \(W_j\) is the space in parentheses in (1). Let \(c'=\min(\dim W_j,N-r_i)\). Select \(c'\) independent columns of a basis matrix for \(W_j\) and a \(c'\)-set of rows on which they have a nonzero minor. Choose \(r_i\) disjoint rows; uniformity gives a nonzero row minor of a basis of \(E_i\) on that set. Expanding the concatenated square minor of the two matrices along the \(W_j\) columns, the product of those two minors is the nonzero coefficient of its particular squarefree monomial in \(u\). Distinct row choices give distinct monomials, in every characteristic. Hence maximal position holds on a nonempty open set, and there are only finitely many nontrivial pairs \(i,j\). If the orders are distinct, each \(V_{j_*}\) has at most one element, so \(W_j\) is a coordinate space, already in generic position with \(E_i\) by uniformity.

By the Hilbert-profile theorem, \(H_A(q)\) counts the starts \(b_s\le q\) minus the ends \(b_s+\nu_{(s)}\le q\). Each end is at least \(\rho\) and each start is at most \(\rho\), so pairing the starts in decreasing order with the ends in increasing order gives the nested interval diagram (2), allowing empty intervals. Strong Lefschetz forces precisely the degree strings of this diagram: on a graded nilpotent degree-one module the ranks of all degree-to-degree powers count strings crossing the corresponding range and recover every string multiplicity by adjacent differences. For \(A/\mathfrak m_A^q\), the associated graded is the truncation and inherits the same maximal-rank property. Its \(t\)-Jordan partition dominates that of its associated graded (ranks of powers under filtration), and is bounded above by the conjugate of its Hilbert function by [Iarrobino–Macias Marques–McDaniel, Theorem 2.5](https://arxiv.org/pdf/1802.07383#page=9). This proves the claimed partition and the entire sequential Jordan type. Taking \(q\) above the socle gives the partition on \(A\).

The open set here may depend on the fixed transverse \(t\); there is no assertion that a generic choice of units works at all transverse \(t\) simultaneously. The generic condition cannot simply be removed for a prescribed \(t\) with repeated orders. For instance \(B=K[[t,x,y]]/(x(x-t),y(y-t))\) has four ordinary uniform directions even in characteristic two. Its section \(h=t^3\) has four branch orders equal to three and \(H_A=(1,3,4,3,1)\), but the chosen \(t\) has four blocks of length three, not the maximal \((5,3,3,1)\).

## 3. Strong Lefschetz on all symmetric layers

In the same higher-section range and with the same generic-unit or pairwise-distinct scope, \(t\) is simultaneously strong Lefschetz on every Iarrobino subquotient \(Q(a)\). More precisely, let \(v=\nu_{\max}-a\), \(D=v+\rho-1\), \(n_>(v)=\#\{\nu_s>v\}\), \(n_\ge(v)=\#\{\nu_s\ge v\}\). Its strings are the nonempty intervals
\[
         [\,b_s,\ D-b_s\,],\qquad n_>(v)<s\le n_\ge(v),                              \tag{3}
\]
and there is no layer when no branch has order \(v\).

Here are the pairing and specialization details. The single-branch case \(N=1\) is the one-variable quotient and immediate, so assume \(N>1\). Choose lifts of an adapted basis of the flags; an adapted vector first appearing in degree \(b_s\) is the leading coefficient vector of a lift \(t^{b_s}\mathbf v_s(t)\) in \(B\). These lifts form a \(K[[t]]\)-basis of \(B\): they are independent because \(U(t)=(\mathbf v_s(t))_s\) is invertible, and they span by correcting successive initial coefficients and using completeness. Let \(L(t)=e_N^{\mathsf T}U(t)^{-1}\), the last dual row. Then \(L(t) B\subset t^\rho K[[t]]\), and \(L(0)\) annihilates \(E_{\rho-1}\), which has codimension one by the graded complete-intersection Hilbert series. Every coefficient \(L_s(0)\) is nonzero, since projection of this hyperplane to any \(N-1\) coordinates is injective by uniformity. On \(A\) the functional
\[
             \lambda(\bar b)=[t^{\rho-1}]L(t)(b_s/h_s)_s
\]
is well defined. It is nonzero on the socle: for a branch \(s\) of maximum order use the vector \(t^{e}e_s\in B\) with \(e=\nu_{\max}+\rho-1\); its image lies in the socle and has functional \(L_s(0)/u_s\ne0\). Thus \(\lambda(xy)\) is a perfect pairing on the local Gorenstein \(A\).

Write \(\mathfrak n\) for \(\mathfrak m_A\) and \(D_j^A=0:\mathfrak n^j\). For \(i+k=D\), the degree-\(i\) layer is the quotient of \(M_i=\mathfrak n^i\cap D_{k+1}^A\) by
\[
           (\mathfrak n^{i+1}\cap D_{k+1}^A)+(\mathfrak n^i\cap D_k^A).
\]
The perpendicular of \(M_k\) is \(D_k^A+\mathfrak n^{i+1}\), since \((\mathfrak n^j)^\perp=D_j^A\). Intersecting with \(M_i\) gives exactly the displayed denominator: in a sum of the two subspaces, the second is in \(\mathfrak n^i\) and the first is in \(D_{k+1}^A\), so if the sum is in the intersection each summand is as well. This proves the induced perfect pairing \(Q(a)_i\times Q(a)_k\). Multiplication by \(t^{k-i}\) for \(i\le k\) takes \(M_i\) to \(M_k\), and the two terms of the denominator to their respective terms, by multiplication of powers of \(\mathfrak n\); the paired value against a further degree-\(i\) class is \(\lambda(t^{k-i}bb')\).

For \(i\le D/2\) one has \(i\le v-1\). The colon calculation in the symmetric-decomposition companion applies with \(k+1=v+\rho-i\ge\rho\): the lift of \(D_{k+1}^A\) is \(V(((\nu_s-v+i)_+)_s)\). Thus a lift of \(M_i\) has order at least \(i\) on every branch and at least \(i+\nu_s-v\) on higher-order branches. Its possible degree-\(i\) coefficients form the kernel of \(E_i\to K^{\{\nu>v\}}\): if a nonzero vector in that kernel occurs at this degree then \(r_i>\#\{\nu>v\}\), and the later, weaker branch cuts extend this coefficient freely by surjectivity of their restrictions. The case of the zero vector requires only its zero lift. Replacing \(v\) by \(v-1\) gives the next symmetric layer in degree \(i\); its corresponding cutoff remains at least \(\rho\). Furthermore \(J_i\) is supported on \(\{\nu<v\}\), since \(i<v\). Consequently \(Q(a)_i\) identifies with
\[
                  P_i=\operatorname{pr}_{\{\nu=v\}}\ker(E_i\to K^{\{\nu>v\}}).
\]

In the coefficient defining \(\lambda(t^{k-i}bb')\), branches of order below \(v\) give orders at least \(k+i-\nu_s\ge\rho\); branches of order above \(v\) also give at least \(k+i+\nu_s-2v\ge\rho\), by their enhanced vanishing in both lifts. On order exactly \(v\) the coefficient is at order \(k+i-v=\rho-1\). Thus the middle map on \(Q(a)\) is represented, against its perfect pairing, by
\[
          (p,p')\longmapsto
             \sum_{\nu_s=v} (L_s(0)/u_s)\,p_s p'_s \quad\text{on }P_i .
\]
This form is nondegenerate for generic independent units. For a basis matrix of \(P_i\) its Gram determinant by Cauchy–Binet has one monomial per row subset of size \(\dim P_i\); each coefficient is the square of the corresponding row minor times the product of its nonzero \(L_s(0)\). At least one coefficient is nonzero, and this reasoning also holds in characteristic two. If there is just one branch of order \(v\), the form is nondegenerate for every unit (also when the space is zero). The finitely many generic conditions from §§2–3 can be imposed simultaneously.

Every central map \(t^{D-2i}:Q(a)_i\to Q(a)_{D-i}\) is now an isomorphism. The maximal rank of all other powers follows by factoring through a central map: a map from \(i\) to \(j\) is injective when \(i+j\le D\) and surjective when \(i+j\ge D\). Finally the higher-section symmetric Hilbert formula gives the centered, nested intervals in (3), which are exactly the strings by the same rank-difference argument.
