# Removing midpoint parity from exact Koszul Gorenstein Roller Coaster vectors

For each socle degree \(e\ge2\) there exist \(\epsilon_e>0\) and \(R_e\) such that **every** integer tuple \(H=(H_1,\ldots,H_{\lfloor e/2\rfloor})\) satisfying
\[
           H_1\ge R_e,\qquad \max_j|H_j-H_1|\le \epsilon_e H_1
\]
is the first half of the Hilbert vector of a standard graded Artinian Gorenstein algebra with a quadratic Gröbner basis over **every field**. In even degree \(e=2p\), \(H_p\) can be odd as well as even. This strengthens the [earlier exact Roller Coaster theorem](holleben-nicklasson-g-quadratic-gorenstein-roller-coaster.md), whose simplicial idealizations impose even midpoint in even degree. It does not claim that odd midpoint alone was unknown, nor count the already-settled strict-order conjecture of [Holleben–Nicklasson](https://arxiv.org/pdf/2502.00155v2#page=17) again.

The new step is a divided-power matching decoration of a shellable flag facet algebra. Decorations give a parity-changing Hilbert shift with bounded support and preserve a quadratic Gröbner basis. This is different from the original idealization, from [D'Alì–Venturello's shellability criterion for the undecorated algebra](https://arxiv.org/pdf/2106.05051#page=33), and from tensoring with a fixed factor, which need not preserve a neighborhood of the flat Hilbert ray.

## 1. Decoration of one extended facet

Let \(e=2p\), and let \(\Delta\) be a pure shellable flag complex with facets of size \(e-1\). Its undecorated inverse system is
\[
                 \Phi_\Delta=\sum_{F} Z_F\prod_{v\in F}Y_v.
\]
We use divided powers throughout. An old atom is one of \(Z_F,Y_v\); the corresponding differential is \(z_F,y_v\). The extended facet \(F^+\) consists of \(Z_F\) and the \(Y_v\) with \(v\in F\), and has size \(e\). The complex of all subsets of the extended facets is flag: a clique without facet atoms lies in an original facet, and a clique with a facet atom has no other facet atom and has vertex atoms in its specified facet.

Choose a distinguished facet \(F_*\) and partition \(F_*^+\) into \(p\) pairs \(P_0,\ldots,P_{p-1}\), with \(Z_{F_*}\in P_0\). Introduce \(p\) new inverse variables \(W_i\), with differentials \(w_i\). In each summand of \(\Phi_\Delta\), for each pair \(P_i=\{A,B\}\) contained in its extended facet \(F^+\), replace its factor \(AB\) by \(AB+W_i^{[2]}\), all such replacements made simultaneously. Call the resulting nonzero divided-power polynomial \(\Phi'\). The pairs are disjoint, so every term after expansion has old atom exponents zero or one and new exponents zero or two. Contraction of a divided power lowers the exponent by one with coefficient one; in particular \(w_i^2\circ W_i^{[2]}=1\) also in characteristic \(2\). The associated algebra is the quotient of the polynomial ring in all differentials by \(\operatorname{Ann}(\Phi')\), and is Artinian Gorenstein of socle degree \(e\).

Use the following quadrics in its apolar ideal.
* Retain all the usual old monomial quadrics: vertex squares, nonedges, every pair of facet differentials including their squares, and \(z_F y_v\) for \(v\notin F\). Decorations never introduce old atoms, so these still annihilate.
* Retain the old ridge binomials \(z_F y_a-z_G y_b\) for \(F\setminus G=\{a\}\), \(G\setminus F=\{b\}\). On the \(F\)-summand \(z_Fy_a\) forces the two removed old atoms \(Z_F,Y_a\) to be retained in the expansion, so the resulting dual polynomial is the product over the common ridge \(F\cap G\), with precisely the pairs contained wholly in that ridge decorated. The same holds for \(z_Gy_b\). It does not matter whether a removed atom itself belongs to a selected pair: its \(W_i^{[2]}\)-term vanishes under the specified contractions.
* For every pair \(P_i\) add \(w_i^2-ab\), where \(a,b\) are the differentials of its two atoms. In any eligible summand, each of these operators deletes the chosen pair factor with coefficient one, and has the same output on all other factors. Add \(w_i v\) for each old differential \(v\) whose atom is an endpoint of \(P_i\), or whose atom does not belong to any extended facet containing \(P_i\). These monomials annihilate because a selected pair replacement removes both endpoints and can only occur in an eligible facet.

Take lex with the \(w_i\)'s first, then facet differentials with later facets in the given shelling greater than earlier ones, and then the original vertex differentials. Hence \(w_i^2-ab\) leads by \(w_i^2\); the older binomial leaders are unchanged. No division by a coefficient other than \(1\) is used.

## 2. Standard monomials and the Hilbert shift

A surviving monomial of this leading system has new-variable factor \(w_J=\prod_{i\in J}w_i\) for a subset \(J\subseteq\{0,\ldots,p-1\}\). Write \(U_J=\bigcup_{i\in J}P_i\). Its old atoms must be disjoint from \(U_J\) and, together with \(U_J\), contained in an extended facet. Indeed, the old monomial rules exclude a nonface among the old atoms, and each old atom is adjacent to both endpoints of each selected pair by the rules for \(w_iv\). The pair atoms are all mutually adjacent inside \(F_*^+\). Flagness of the extended complex now proves the condition, and the condition conversely avoids all the monomial leading quadrics.

If \(0\notin J\), \(U_J\) consists of original vertices, and the compatible old supports come from the link \(\Gamma_J=\operatorname{lk}_{\Delta}(U_J)\) (with \(\Gamma_\varnothing=\Delta\)). The order on facets containing \(U_J\) induces a shelling on that link. In fact the old shelling condition for two such facets \(F,G\) finds an earlier ridge neighbor \(E\) of the later \(F\) with \(F\cap G\subseteq F\cap E\), so \(E\) also contains \(U_J\). Exactly as for the original algebra, the remaining old leading binomials keep one \(z_F y_{F\setminus(U_J\cup S)}\) per link face \(S\): \(F\) must be the first facet containing \(U_J\cup S\). If it is not first, the shelling finds an earlier ridge neighbor containing \(U_J\cup S\), so its leading binomial divides that candidate. If it is first, a dividing leading \(z_Fy_a\) would give an earlier neighbor containing \(F\setminus\{a\}\supseteq U_J\cup S\), impossible. The other monomials are exactly the pure vertex face monomials in the link. If \(0\in J\), the only eligible extended facet is \(F_*^+\), because \(U_J\) contains \(Z_{F_*}\). There are no remaining facet variables and the allowed old monomials are all the squarefree ones on the \(e-2|J|\) remaining atoms, with no older binomial leader dividing them.

These stated standard monomials are independent under contraction on \(\Phi'\). Different \(J\)'s have output monomials with distinct parities of the \(W_i\) exponents, so cannot interfere. For a fixed \(J\), first contract by \(w_J\), then project away all output terms containing a \(W_i\) with \(i\notin J\), and remove the common factor \(\prod_{i\in J}W_i\). This commutes with the remaining old contractions. The surviving dual polynomial is exactly
\[
 \sum_{F\supseteq U_J} Z_F\prod_{v\in F\setminus U_J}Y_v
       \quad\text{if }0\notin J,
 \qquad
 \prod_{A\in F_*^+\setminus U_J}A
       \quad\text{if }0\in J.
\]
Indeed, only the prescribed replacements in \(J\) are selected in the surviving summands. In the first case these are the ordinary link-algebra outputs: the pure face operators give independent outputs distinguished by the facet mark and the complement in that facet, and the first-facet mixed operators give one ordinary vertex monomial per residual face, independent of the pure-face outputs. In the second case the outputs are the distinct monomial complements in a single squarefree product. Thus independence holds in both cases without characteristic assumptions. Since all the listed quadrics annihilate, equality of the resulting dimension bounds in each degree proves that they are a Gröbner basis.

With \(\mathcal H_\Gamma(t)\) the undecorated facet-algebra Hilbert series, we have obtained the exact formula
\[
 \mathcal H_{\Phi'}(t)=\mathcal H_\Delta(t)
  +\sum_{\varnothing\ne J,\ 0\notin J}t^{|J|}\mathcal H_{\Gamma_J}(t)
  +\sum_{0\in J}t^{|J|}(1+t)^{e-2|J|}.                              \tag{1}
\]
The shifted link terms have even midpoint: the link descriptor has socle degree \(e-2|J|\ge2\), and its midpoint is twice its corresponding face number. Among the simplex terms with \(0\in J\), the middle binomial is even whenever \(e-2|J|=2b>0\), because \(\binom{2b}{b}=2\binom{2b-1}{b-1}\). Exactly one term, \(J=\{0,\ldots,p-1\}\), has \(e-2|J|=0\) and contributes one. Thus the original even midpoint has become odd.

## 3. Fixed adapter gives all exact odd midpoints near flatness

Take a fixed complete \((e-1)\)-partite complex \(\Pi\) with two vertices per part. Choose disjoint facets \(F_*\) and \(F_{\mathrm{glue}}\) by taking opposite choices in every part. Glue \(\Pi\) to an arbitrary prior pure shellable flag witness \(\Delta_0\) from the earlier exact theorem by identifying \(F_{\mathrm{glue}}\) with its designated facet (and no other vertices). The union \(\Delta\) is flag and shellable, by a shelling of \(\Delta_0\) first followed by the remaining adapter facets in a partite lex shelling starting at \(F_{\mathrm{glue}}\). Decorate the extended facet \(F_*^+\) in \(\Delta\).

Every nonempty \(U_J\) without the special facet pair lies in \(F_*\), disjoint from the gluing facet. Its link in \(\Delta\) is therefore its link in \(\Pi\), independently of \(\Delta_0\). The other terms of (1) depend only on \(|J|\). Also the undecorated shift upon gluing is \(\mathcal H_\Pi-\mathcal H_{\rm simplex}\), by addition of face vectors and subtraction of the common facet's faces. It follows that the final Hilbert polynomial is
\[
                              \mathcal H_{\Delta_0}(t)+\delta_e(t), 
\]
where \(\delta_e\) is a fixed integral symmetric polynomial with zero endpoint coefficients and odd midpoint, independent of \(\Delta_0\). In degree \(4\) this shift is \(12t+25t^2+12t^3\): the adapter over the common simplex adds \(10,18,10\), the nonspecial pair link adds \(1,4,1\), and the special-pair subsets add \(1,3,1\) in the interior.

For an odd-midpoint target in a sufficiently small flat cone, subtract the fixed \(\delta_e\) on the first half. The resulting integer target has even midpoint and, when \(H_1\) is sufficiently large, remains inside the earlier exact theorem's flat cone (take, for example, half its aperture before subtracting). Use that theorem to obtain \(\Delta_0\), then glue and decorate. Even midpoints and all odd-socle targets were already supplied by the earlier theorem. This proves the claimed all-parity cone.

As one application, in every fixed socle degree \(e\ge4\), for every sufficiently large codimension \(r\), there is an all-field quadratic Gröbner Gorenstein example with \(h_2=h_1=r\), **including odd \(r\) at \(e=4\)**. In particular this removes the remaining parity in the quadratic consequence of the old [Migliore–Nagel \(h_2=r\) discussion, v1 Conjecture 5.1](https://arxiv.org/pdf/1106.2825v1#page=13). It does not conflict with their revised injectivity-conditioned statement.

## 4. Independent concrete replay

The optional [degree-four replay](holleben-nicklasson-g-quadratic-gorenstein-odd-midpoint-replay.js) constructs the dual generator of the decorated \(2\times2\times2\) adapter itself. It has 16 differential variables and 12 expanded inverse-system terms. It tests all 105 quadratic generators by direct divided-power contraction; all 5,460 unordered S-pairs reduce to zero by integer monomial/binomial reductions. Independently of these rules it constructs the raw apolar coefficient matrices on every degree through five and finds integer elimination with only unit pivots. The direct ranks and the standard-monomial counts are both
\[
                            (1,16,31,16,1,0).
\]
The finite check is not needed for the general proof.
