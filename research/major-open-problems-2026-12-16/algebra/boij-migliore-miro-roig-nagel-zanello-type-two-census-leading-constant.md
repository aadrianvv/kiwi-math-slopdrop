# The leading census of type-two pure O-sequences

For every fixed \(r\ge3\), the number \(N_{r,2}(e)\) of distinct codimension-\(r\) type-two pure \(O\)-sequences satisfies
\[
 N_{r,2}(e)=c_r e^{2r-2}+O_r(e^{2r-3}),
\]
where the positive rational constant \(c_r\) is given by the explicit volumes in §3. In particular \(c_3=7/864\). This sharpens the [fixed-codimension census](boij-migliore-miro-roig-nagel-zanello-pure-o-sequence-fixed-rank-census.md) for [BMMNZ Question 9.6(b),(d)](https://arxiv.org/pdf/1003.3825#page=75). In type two the leading coefficient does not vary with residue class. The input is the known BMMNZ Proposition 7.2 inclusion-exclusion formula; the issue is to classify its collisions, rather than count order ideals.

## 1. Recovering two cap profiles from a sparse sum

Write \(E=e+r\), and let \(U=(u_1,\ldots,u_r)\), \(V=(v_1,\ldots,v_r)\) be the two cap vectors with one added to each coordinate. Both have sum \(E\). Their **marked profiles** record the unordered entries of \(U,V\) and select the smaller entry of each matched coordinate, giving a multiset \(L\) of \(r\) lower entries. The actual matching itself is immaterial once \(L\) is known. When all entries are distinct, marking \(k\) members of \(U\) and \(r-k\) of \(V\) is feasible exactly when the sorted marked \(U\)-entries are strictly below the sorted unmarked \(V\)-entries, coordinate by coordinate, and vice versa. Indeed, feasible bijections compare each lower group only with the opposite upper group, and a perfect strict matching of two sorted equal-length lists exists exactly when corresponding entries compare strictly. The latter follows by counting how many lower entries must lie below the \(i\)-th upper one. For feasible generic profiles, \(1\le k\le r-1\), since both total sums are equal.

Throughout, disregard finitely many proper equality hyperplanes on the affine space \(\sum U=\sum V=E\), in the \(2r-2\) free integer coordinates. Thus named exponent expressions coincide only when their linear forms agree on that affine space. All relevant expressions below are from finite lists of sums and differences of subsets and the possible marked entries, for fixed \(r\); also discard the hyperplanes where entries coincide or are \(1\). These exclusions cost \(O_r(E^{2r-3})\) original tuples, even before identifying their Hilbert polynomials. Any additional finite exclusions after the invertible substitutions below have the same bound.

For indeterminate \(z\), put \(Q_U(z)=\prod_i(1-z^{u_i})\) and likewise \(Q_V\). For a generic pair the support of \(Q_U+Q_V\) has size \(2^{r+1}-2\): the two subset-sum lists overlap only at \(0,E\), whose coefficients add, and neither list has internal coincidences. This is the maximum possible support for any two rank-\(r\) products of equal total \(E\). The \(2r\) individual entries are precisely the positive support exponents not decomposable as a sum of two positive support exponents. Every nonsingleton subset sum, including \(E\), decomposes. For singleton nondecomposition, the only linear relation among the \(U,V\) symbols here is equality of their complete sums. Two nonempty subsets of one row cannot sum formally to its singleton; two of the other row cannot produce its lone coefficient; and with one from each row, the full opposite row would be needed to remove all opposite coefficients, which cannot leave a lone coefficient in the first. Finally two distinct individual entries belong to the same row exactly when their sum is in the support: a cross-row pair cannot formally be any one-row subset, since its lone opposite-row coefficient is not constant across that row. Thus the support recovers the unordered pair \(U,V\). This rules out even a nongeneric second decomposition of this sparse sum: it must attain the maximum support, and its singleton list has to include all \(2r\) indecomposable exponents.

## 2. The exact generic marked ambiguity

Let \(q=E-\sum_{w\in L}w\), the deficit in degree of the overlap, so \(q>0\). Include any needed hyperplanes ensuring that \(q\) and the entries in \(L\) are distinct. From the Hilbert polynomial \(H\), its reverse gives
\[
 (1-z)^r\big(z^eH(1/z)-H(z)\big)
      =(1-z^q)\prod_{w\in L}(1-z^w). \tag{1}
\]
The right side determines the multiset of positive exponents \(\{q\}\cup L\): the multiplicity of the cyclotomic polynomial \(\Phi_d\) is the number of exponents divisible by \(d\), and descending subtraction over multiples recovers the frequencies. A different presentation must therefore choose its new deficit \(q'\) from this multiset; once chosen, the complementary list supplies its lower entries. The original correct \(q\) gives the sparse sum in §1, and its lower entries identify the marks uniquely.

Suppose an alternative picks \(q'=u_0\in L\cap U\); write \(L_U=L\cap U,\ L_V=L\cap V\), and \(k=|L_U|\). Its proposed sparse sum \(Q_{U'}+Q_{V'}\) is obtained from \(Q_U+Q_V\) by adding
\[
 (z^{u_0}-z^q)\prod_{w\in L\setminus\{u_0\}}(1-z^w). \tag{2}
\]
In each of the two groups in (2) there are \(2^{r-1}\) exponents. In the first group the \(2^{k-1}\) terms selecting no \(L_V\) cancel their original one-row \(U\)-terms, by parity; other first-group terms are new. In the second group write \(q=\sum_{U\setminus L_U}u-\sum_{L_V}v\). Precisely the \(2^{k-1}\) terms selecting every \(L_V\) cancel their original \(U\)-terms; parity is again opposite because \(|U\setminus L_U|=|L_V|\). All other terms are new. For these assertions, the \(U\)-coefficients in the first group include \(u_0\) but no \(U\setminus L_U\), and in the second include all \(U\setminus L_U\) but not \(u_0\). Thus neither can be a pure \(V\)-term modulo the complete-sum relation, and the two groups cannot collide with each other (their \(U\)-coefficient difference has both signs, hence is not constant). Their \(V\)-coefficients can be canceled against a pure \(U\)-term only by the two selections just described, since \(V\setminus L_V\) is nonempty. Within each group distinct subsets give distinct exponents generically. The canceled original sets are disjoint, since one includes \(u_0\) and the other does not. Consequently the support increases by \(2^r-2^{k+1}\) over its already maximal size. This is impossible if \(k<r-1\). The mirror rule holds for \(q'\) picked from \(V\).

If \(k=r-1\), let \(y\) be the sole marked entry of \(V\), and \(x=q+y\) the sole unmarked entry of \(U\). Formula (2) has a specific factorization: putting \(X=z^{u_0},Y=z^y,T=z^q\), the relevant bracket in the modified \(U\)-product is
\[
 (1-X)(1-TY)+(X-T)(1-Y)=(1-T)(1-XY).
\]
Thus the new pair replaces \(u_0,x\) in \(U\) by \(q,u_0+y\), leaving \(V\) unchanged. This linear replacement is invertible when the entries and the marked \(y\) are specified, with \(q=x-y\), and preserves the row sums. It therefore takes proper exceptional hyperplanes of the subset-sum reconstruction in §1 to proper hyperplanes. By that reconstruction these are the only possible two cap profiles for this candidate deficit, and they give an actual presentation precisely when the new marks can be matched.

In this edge case the invariant data are \(V\), its marked entry \(y\), and the \(r\)-element set \(W=\{q\}\cup L_U\) of sum \(E-y\). A deficit choice \(q_*\in W\) is feasible exactly when the sorted \(W\setminus\{q_*\}\) are coordinatewise below the sorted \(V\setminus\{y\}\); the last pairing, \(y<q_*+y\), is automatic. Removing the largest member of \(W\) makes the remaining list coordinatewise smallest and hence is feasible whenever any choice is. This gives a unique canonical deficit. It applies for all \(r\ge3\); the majority and minority colors are distinct since \(r-1>1\). For \(2\le k\le r-2\) no alternative exists, so we retain the marked profiles with the two sorted rows ordered by \(u_1<v_1\). Thus every generic Hilbert sequence is recovered once, not once for every matching. A sequence not represented by these generic cases comes from one of only \(O_r(E^{2r-3})\) excluded original tuples. Likewise exceptional canonical data cost that order, since their maps back into the sorted two-row coordinates are piecewise invertible linear maps in fixed dimension.

## 3. Rational volumes and the ternary constant

Use normalized simplex coordinates, with each row sum scaled from \(E\) to \(1\). For \(2\le k\le r-2\) take each choice of a \(k\)-subset of positions of \(U\) and an \((r-k)\)-subset of positions of \(V\), and use the polytope cut out by positive strictly sorted rows of sum one, \(u_1<v_1\), and the two sorted matching inequalities of §1. Sum the ordinary volumes in coordinates deleting the last entry of each row. This is the interior contribution to \(c_r\).

The edge contribution is the volume on \(0<y<1\), a strictly increasing positive list \(Y=V\setminus\{y\}\) of length \(r-1\), and a strictly increasing positive list \(W\) of length \(r\), with sums \(|Y|=|W|=1-y\) and \(W_i<Y_i\) for \(i<r\). The coordinates are \(y\), all but the last entry of \(Y\), and all but the last entry of \(W\), again \(2r-2\) coordinates. Both sorts of parameter polytopes are rational and bounded. At scale \(E\) their integer parameters are exactly the usual integer lattices in these coordinates, because the deleted entries are integral affine functions of the retained coordinates and \(E\). Their lattice counts equal volume times \(E^{2r-2}+O_r(E^{2r-3})\) (rational-polytope Ehrhart asymptotics, with strict facets affecting only the error). The finite exclusions in §§1–2 are of that same lower order. Adding the volumes is therefore the desired \(c_r\), explicitly computable by standard rational polytope triangulation. It is positive by the exact degree lower bound of the fixed-codimension census, or by choosing a strict feasible edge profile. Replacing \(E\) by \(e+r\) only changes the lower-order term.

For \(r=3\) only the edge contribution occurs. Write \(s=1-y\) and scale \(Y,W\) by \(s\). The two entries of \(Y/s\) are \(l,1-l\) with \(l<1/2\), and the first two entries of \(W/s\) are \(u,v\) with \(0<u<v<(1-u)/2\). The second matching constraint is automatic (\(v<1/2<1-l\)), while the first is \(u<l\). Hence
\[
 c_3=\left(\int_0^1 s^3\,ds\right)
     \int_0^{1/3}\left(\frac12-u\right)
                    \left(\frac{1-u}{2}-u\right)\,du
     =\frac{7}{864}.
\]
