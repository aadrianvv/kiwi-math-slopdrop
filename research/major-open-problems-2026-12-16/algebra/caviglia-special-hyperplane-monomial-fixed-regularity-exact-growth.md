# Fixed-regularity growth in the support size of a monomial linear section

Companion to [the fixed-support sharp growth theorem](caviglia-special-hyperplane-monomial-fixed-support-exact-growth.md). Let \(M_k(r,m)\) be the supremum of \(\operatorname{reg}(S/(I,L))\) among proper monomial ideals over a field \(k\) with \(\operatorname{reg}(S/I)=r\), and linear forms supported on exactly \(m\) variables in the monomial coordinates (the ambient variable count is unrestricted). In addition to \(M_k(r,m)=\Theta_m(r^m)\) for fixed \(m\ge2\) and growing \(r\), one has
\[
                      M_k(r,m)=\Theta_r(m^r)\qquad(r\ge1\text{ fixed}). \tag{1}
\]
The estimates are uniform over all fields. More explicitly, for \(r\ge1,m\ge2\),
\[
 \max_{1\le d\le r}
 \left[d+(r-d)\binom{d+m-1}{m-1}+\binom{d+m-2}{m-2}-1\right]
 \ \le\ M_k(r,m)\ \le\
 (2r+1)\binom{r+m-1}{m-1}+m(r+1).                                     \tag{2}
\]
In particular the lower bound with \(d=r\) is \(r+\binom{r+m-2}{r}-1\). For \(m=1\) the optimum remains \(r\). No joint-limit leading constant is claimed. Nguyen's prior general negative answer and the distinction from arbitrary ideals remain as in the main note.

## 1. Smaller antichains suffice for the upper bound

Use the notation of the main note: \(W\) is the support variables and \(T\) the polynomial ring in the others. All minimal generators of \(I\) have total degree at most \(r+1\). Separate the generators that are pure in \(W\) and put their images into **every** inside quotient, independent of the outside multidegree. All other generators have outside degree at least one, so their \(W\)-degrees are at most \(r\). Thus in the outside-type filtration it suffices to test the set \(Q\) of support exponent vectors of total degree at most \(r\) (or \(\min(r,D)\) if the support degrees are bounded by \(D\)). Coefficient ideals, their minimal positive and maximal negative tests, and their multidegreewise tensor resolutions work unchanged. The two test antichains have size at most \(\binom{r+m-1}{m-1}\), by the same injection to the top rank. Each inside quotient is still obtained from a monomial ideal with maximum exponents at most \(r+1\) by the full-support filter-regular section; including the fixed pure generators does not change this argument. Its regularity is at most \(m(r+1)\) by the Taylor shifts. The previous filtration bound is therefore the right side of (2).

## 2. Exact regularity of the selector example

Use the example of the main note with degrees \(d,t\ge1\). It has \(r=d+t-1\). Let \(E=\{\alpha:|\alpha|=d\}\), \(N=|E|\), \(A=k[x_1,\ldots,x_m]/(L)\), \(V=A_d\), and \(g_\alpha=\overline{x^\alpha}\in V\). We show its section has exact regularity
\[
                        d+(t-1)N+\dim V-1.                            \tag{3}
\]
This requires a concentration fact for the universal selector module \(M_0\) over \(P=k[z_\alpha:\alpha\in E]\), with generators \(V\) and relations \(z_\alpha g_\alpha\).

For any spanning list of vectors indexed by \(U\), put \(V_F=\operatorname{span}(g_\alpha:\alpha\in F)\) and form the cochain complex
\[
          C^p(V_U,U)=\bigoplus_{\substack{F\subseteq U\\ |F|=p}}V_U/V_F ,
\]
with alternating restriction quotients upon adding indices. Its cohomology is concentrated, if nonzero, at \(p=\dim V_U-1\). This concentration and the corresponding beta-invariant multiplicity also follow from [Charalambous–Tchernev, Theorem 5.8](https://arxiv.org/pdf/1004.5472#page=12): the selector relation degrees are distinct unit multidegrees, so the minor for a squarefree subset is its restriction. Here is a self-contained deletion–contraction proof; the growth statement and the monomial-section construction, not this Betti formula by itself, are the claims of novelty. For a chosen index \(e\), subsets containing \(e\) give the subcomplex shifted up one degree from the quotient vector list in \(V_U/k g_e\); the quotient complex is the deletion. If \(e\) is neither loop nor coloop, deletion has rank \(\dim V_U\) and contraction rank \(\dim V_U-1\), so induction and the long exact sequence give concentration in the same degree. If \(e\) is a loop, the differential adding \(e\) is the identity between the two deletion copies (up to signs), so the complex is an acyclic cone. If \(e\) is a coloop, split off \(k g_e\) from the deletion span. The deletion-span summands again form the acyclic identity cone; the \(k g_e\) summands left on subsets not containing \(e\) form the augmented constant cochain complex of the simplex on \(U\setminus\{e\}\). It is acyclic unless \(U=\{e\}\), when one copy survives at degree zero as required. The empty spanning list gives the zero complex. This proves the fact in every characteristic.

In a nonempty squarefree multidegree \(U\subseteq E\), the Koszul strand for \(M_0\) is this quotient cochain complex with \(p=|U|-i\), where \(i\) is the homological degree. One can first split off a complement to the span \(V_U\) in \(V\): those constant-quotient summands form the augmented simplex complex on nonempty \(U\), so contribute no homology. In nonsquarefree multidegrees the strand is acyclic by toggling a positive-excess variable in the Koszul subset; the two monomial pieces being paired have identical support and the multiplication map is an isomorphism. The zero multidegree contributes only its degree-zero generators. Thus in nonempty \(U\) all possible Betti contributions after the substitution \(z_\alpha\mapsto u_\alpha^t\) are
\[
                  t|U|-i=(t-1)|U|+\dim V_U-1.
\]
The substitution is free and minimal resolutions remain minimal as proved in the main note. This expression is at most \((t-1)N+\dim V-1\), by \(t\ge1\) and monotonicity of span dimension. The full multidegree reaches it: the vector configuration is connected, and its nonzero Crapo beta invariant forces a nonzero Koszul group there by the integer Euler characteristic in the main note. This proves the exact outside regularity of the selector module. The lower inside layers of the section are free shifted outside modules with shifts at most \(d-1\), so cannot increase the maximum after adding \(d\) to the top inside layer's regularity. Nilpotence again makes the outside and ambient regularities agree. This proves (3). Finally \(\dim V=\binom{d+m-2}{m-2}\), leading to (2) and (1).