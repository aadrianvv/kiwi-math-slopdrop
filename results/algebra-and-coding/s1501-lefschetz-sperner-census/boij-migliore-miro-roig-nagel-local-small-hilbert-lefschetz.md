# Sharp local Lefschetz thresholds and equality rigidity

*Research draft. Internally checked; no external peer review.*

## Part I. Linear forms

Let \(A\) be a standard graded Artinian Gorenstein algebra with socle degree \(e\), Hilbert function \(h_j=\dim A_j\), and \(1\le i<e/2\). Assume characteristic zero or characteristic \(p>e-i\). Generic rank is taken after extension to an infinite field if necessary.

**Local bound.** If the generic map \(A_i\xrightarrow{\ \ell\ }A_{i+1}\) is not injective, then \(h_i\ge e+2\). In fact
\[
  \dim\ker(\ell:A_i\to A_{i+1})\le h_i-e-1
\]
whenever the kernel is nonzero. Thus one may replace a global Sperner-number bound by a bound on the single source dimension. The constant \(e+2\) is sharp for every \((e,i)\), by explicit binary-pencil witnesses over every field.

**Low-rank structure and equality.** Suppose \(e\ge2i+2\), so this excludes only the odd central pair, and assume failure and \(h_i<2e-2i+1\). The generic kernel is one-dimensional and its inverse-system contractions describe a dense subset of the \( (e-i)\)-th divided-power Veronese of a binary line \(\mathbf P(U)\). At the sharp threshold \(h_i=e+2\), the concise dual form \(F\) is precisely a partial binary Perazzo form
\[
    F=\sum_{s=1}^{t}Z_s^{[1]} f_s(u,v)+G(u,v),
    \qquad
    k[u,v]_{i-1}\circ\langle f_1,\ldots,f_t\rangle
                      =\mathrm{DP}_{e-i}(\langle u,v\rangle),
    \tag{1}
\]
in suitable coordinates over the algebraic closure. Here \(k[u,v]\) on the left denotes binary contraction operators. In particular the least codimension among equality cases in this range is \(2+\lceil (e-i+1)/i\rceil\). No equality classification is asserted at the odd central pair.

**Prior scope.** [Boij–Migliore–Miró-Roig–Nagel, Theorem 4.1 (2024)](https://arxiv.org/abs/2406.17943) proved the sharp global WLP criterion \(\max_jh_j\le e+1\) in characteristic zero and described the full binary Perazzo witness in Remark 4.2. The point here is the strictly local criterion, quantitative generic kernel bound, and equality structure except at the odd center, not the already-known global theorem or construction. The pencil method extends the companion early-SI-failure argument and the moving-kernel technique from [main R401](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). The full Perazzo flat profile is also given explicitly in [Miró-Roig–Pérez Díez, (3.2) and Corollary 4.7](https://arxiv.org/abs/2402.09188).

## 1. One pencil gives the local estimate

Work over an algebraic closure. Let \(P\in A_1\) be generic, \(M=A_i\), \(W=\ker(P:M\to A_{i+1})\ne0\), \(s=\dim W\), and \(m=e-2i\ge1\). Fix \(w_0\in W\setminus\{0\}\). By the perfect Gorenstein pairing, some degree-\((e-i)\) operator pairs nontrivially with \(w_0\); since \((e-i)!\) is invertible, powers of linear forms span this degree and one may choose \(X\in A_1\) with \(X^{e-i}w_0\ne0\). Then \(X^a w_0\ne0\) for every \(0\le a\le e-i\).

Take a regular rational local section \(w(z)=\sum_{a\ge0}z^a w_a\) through \(w_0\) of the nonzero kernel of \(P+zX\) on \(M\). Such sections exist through any kernel vector at \(z=0\): pick an invertible generic rank minor at the base point, set the free coordinates to their given values, and solve for the pivots. Multiplication yields \(P^a w(z)=(-zX)^a w(z)\). In particular
\[
  P^a w_a=(-X)^a w_0,\qquad P^{a+1}w_a=0.               \tag{2}
\]
The vectors \(w_a\) for \(1\le a\le m-1\) have distinct exact nilpotence lengths \(a+1\) under \(P\) (viewed in the whole algebra); by applying the highest relevant power of \(P\) to a putative dependence, their span is disjoint from \(W\). All are in \(\ker(P^m:M\to A_{e-i})\), proving
\[
 \dim\ker P^m\ge s+m-1.                                 \tag{3}
\]

Identify the pairing \(B=P^m:M\to A_{e-i}=M^*\) using the socle and let \(L\subset M\) be the span of Taylor coefficients of all regular sections along this same pencil. This space is totally isotropic for \(B\): for two such sections \(v(z),\widetilde v(y)\),
\[
 (y-z)^mP^m=\big(y(P+zX)-z(P+yX)\big)^m
\]
shows \((y-z)^m P^m v(z)\widetilde v(y)=0\), since each expanded term contains an operator killing its corresponding section. Formal power series are over a domain and the socle is one-dimensional, so their unmultiplied pairing is zero and every coefficient vanishes. For each \(c=0,\dots,i\), the vector \(P^m w_{m+c}\in B(L)\) has exact \(P\)-nilpotence length \(c+1\) by (2), and these vectors are linearly independent. Thus the image of \(L\) in the radical quotient of the symmetric pairing has dimension at least \(i+1\). A totally isotropic subspace of a nondegenerate pairing has dimension at most half the ambient dimension, hence \(\operatorname{rank} B\ge2i+2\). Adding (3) gives \(h_i\ge e+s+1\), as claimed. This part uses no differentiation of sections; apart from the existence of \(X\) with \(X^{e-i}w_0\ne0\), it works in any characteristic.

By symmetry this recovers the global WLP theorem when the maximum entry is at most \(e+1\). Unlike the global theorem, it gives injectivity in each qualifying degree even if some other Hilbert entry is arbitrarily larger.

## 2. Low-rank rigidity and the equality form

Let \(Q=W\circ F\) be the level inverse system generated by the \(s\) degree-\((e-i)\) forms, and let \(d_j\) be the dimension of its degree-\(j\) piece. For \(a\ge1\) put \(U_a=\ker(P^a:M\to A_{i+a})\) and \(R_a=P^{a-1}U_a\). Work at a point \(P\) generic for all these ranks. Differentiating a local kernel section of \(U_a\) as the base point varies gives
\[
 P^a\partial_Y w=-aYP^{a-1}w,\qquad
 \partial_Yw\in U_{a+1}.
\]
Thus \(A_1 R_a\subset R_{a+1}\) for \(a\le m-1\), since these integers are invertible. The differences \(\dim U_a-\dim U_{a-1}=\dim R_a\) and the inclusions \(WA_{a-1}\subseteq R_a\) imply
\[
 h_i\ge s+\sum_{j=i+1}^{e-i-1}d_j+2i+2.                 \tag{4}
\]
Indeed the sum and \(s\) bound the radical dimension, and §1 bounds the rank. If \(s\ge2\) then all the \(d_j\) in the sum are at least 2 by Macaulay, since an O-sequence cannot rise after reaching 1 at a positive index. If \(s=1\) but \(d_{e-i-1}\ge2\), the cyclic Gorenstein symmetry and the same Macaulay observation again give \(d_j\ge2\) for the full range. Either possibility forces \(h_i\ge 2e-2i+1\). Since \(m\ge2\), exclusion shows that \(Q\) is generically one-dimensional with first derivative space of dimension one. It is consequently generated by a pure divided power \(L_P^{[e-i]}\), as is seen by a linear change taking the hyperplane of first annihilators to coordinate variables.

The direction \([L_P]\) varies, because \(P(L_P)=0\) for generic \(P\) and a fixed nonzero direction cannot satisfy that constraint. Its image closure is irreducible since the generic kernel line and inverse of the divided-power Veronese on its image give a rational map from the irreducible linear-form parameter space. If the image spans more than a line, project onto three independent linear coordinates; the nondegenerate image closure in \(\mathbf P^2\) is a curve of degree at least 2 or the whole plane. Its Hilbert function at \(D=e-i\) is at least \(\binom{D+2}{2}-\binom{D}{2}=2D+1\), since any irreducible plane curve has a principal ideal. This contradicts the existence of its divided-power span in a space of dimension \(h_i<2D+1\). Hence the original closure is all of a projective line \(\mathbf P(U)\).

Let \(W_0\subset A_i\) be the preimage of the full binary divided-power space \(\mathrm{DP}_{e-i}(U)\) under the injective map \(A_i\to\mathrm{DP}_{e-i}\), \(v\mapsto v\circ F\). It has dimension \(e-i+1\). For any independent \(L,M\in U\), choose the preimages \(w_L,w_M\) of \(L^{[e-i]},M^{[e-i]}\). Commuting their degree-\(i\) contractions gives
\[
        w_L(M)M^{[e-2i]}=w_M(L)L^{[e-2i]},
\]
forcing both evaluations to vanish. These evaluations are well defined modulo the annihilator: every degree-\(i\) annihilator of \(F\) annihilates each \(L^{[e-i]}\), hence vanishes on \(U\). Thus restriction to \(U\) descends to a surjective map \(A_i\to \mathrm{Sym}^i(U^*)\), and \(W_0\) lies in its kernel. If \(J_1=U^\perp\subset A_1\) and \(J\) denotes its generated ideal, the kernel is \(J_i\), of dimension \(h_i-(i+1)\); also \(J_1W_0=0\), since its elements contract the binary inverse forms to zero.

At \(h_i=e+2\) the dimensions give \(J_i=W_0\). Hence the product of two \(J_1\)-operators and any \(i-1\) other degree-one operators kills \(F\). In coordinates \(u,v,Z_1,\ldots,Z_t\), this means that every dual monomial containing at least two of the complementary variables, counting multiplicity, has coefficient zero: choose two required complementary contractions and enough remaining exponents from that monomial to make a total order \(i+1\); a fixed monomial contraction cannot cancel two different surviving monomials. Thus \(F\) is linear in the complementary variables. Since \(J_i=W_0\), precisely the fullness condition in (1) holds: the span in degree \(e-i\) obtained from operators with a complementary factor is the span of all order-\((i-1)\) binary contractions of the coefficient forms. This proves necessity.

## 3. Sharpness and the least codimension at equality

Conversely, under (1), the \(e-i+1\) independent contractions involving one \(Z_s\) give the whole binary output space of degree \(e-i\). Independent of that space, all \(i+1\) degree-\(i\) binary operators yield independent contractions modulo it, because a binary operator annihilating all the \(f_s\) would annihilate every binary form of degree \(e-i\) by (1), and hence is zero. So \(h_i=e+2\). The same observation for binary operators of degree one, together with independence of the \(f_s\), verifies conciseness. For any \(P\), choose a nonzero binary direction \(L\) with \(P(L)=0\); \(L^{[e-i]}\) has a nonzero preimage in \(A_i\) by fullness and that preimage lies in the kernel of \(P\). This direction of the proof uses divided powers and works over every field, including at the odd central pair.

Each coefficient form contributes at most \(i\) independent binary contractions of order \(i-1\), so (1) requires \(t\ge\lceil(e-i+1)/i\rceil\). Equality is attained by choosing distinct binary monomial coefficient forms: for each interval \([q,q+i-1]\) of \(u\)-exponents in degree \(e-i\), use \(u^{[q+i-1]}v^{[e-i-q]}\) in degree \(e-1\). Its order-\((i-1)\) binary contractions yield exactly that interval. Taking successive intervals starting at \(0,i,2i,\ldots\), with the last start shifted back if necessary to end at \(e-i\), covers all \(e-i+1\) exponents with the claimed number of intervals. This gives sharp all-field witnesses and completes the minimal-codimension assertion outside the odd center.

## Part II. Powers through the half-gap

Let \(A\) be standard graded Artinian Gorenstein of socle degree \(e\), \(1\le i<e/2\), and \(q\ge1\) with \(2q-1\le e-2i\). In characteristic zero or characteristic \(p>e-i\), the generic map \(A_i\xrightarrow{\ell^q} A_{i+q}\) is injective whenever
\[
                          h_i\le e-q+2 .
\]
This is sharp: for every such \((e,i,q)\) there is an explicit divided-power inverse system over **every** field with \(h_i=e-q+3\) for which that map is not injective. For \(q=1\), this specializes to the local threshold in Part I, an upgrade of the global small-Sperner WLP theorem of [Boij–Migliore–Miró-Roig–Nagel, Theorem 4.1](https://arxiv.org/abs/2406.17943). No claim for powers beyond this half-gap range is made. As usual, generic rank can be interpreted over an infinite extension of the input field.

### 1. Minimal failed power and the socle pairing

Set \(m=e-2i\) and \(M=A_i\). If the assertion fails, take the least \(b\in[1,q]\) for which generic \(P^b\) has nonzero kernel on \(M\), and a generic \(P\) for all these ranks. Pick \(0\ne w_0\in W=\ker P^b\), of dimension \(s\). Minimality ensures \(P^{b-1}w_0\ne0\). The perfect socle pairing and polarization in degree \(e-i-b+1\) give \(X\in A_1\) such that
\[
     X^{e-i-b+1}P^{b-1}w_0\ne0 ;
\]
all smaller nonnegative powers of \(X\) on this same vector are also nonzero. Let \(w(z)=\sum_{t\ge0}z^tw_t\) be a regular rational local section of \(\ker((P+zX)^b:M\to A_{i+b})\) through \(w_0\). Such a section comes from solving on an invertible generic rank minor at the base point.

For \(b-1\le a\le e-i\), expand \(P^a=((P+zX)-zX)^a\) on the section. Terms with \((P+zX)\)-exponent at least \(b\) vanish; the first potentially nonzero coefficient is at \(z^{a-b+1}\) and is
\[
 P^a w_{a-b+1}=\binom{a}{b-1}(-X)^{a-b+1}P^{b-1}w_0\ne0,\qquad
 P^{a+1}w_{a-b+1}=0 .
 \tag{1}
\]
The second statement follows either by multiplying the expression by \(P\) or taking the same coefficient for \(a+1\). The binomial coefficient is nonzero under the characteristic assumption. In particular the \(m-b\) vectors indexed by \(b\le a\le m-1\) have distinct exact \(P\)-nilpotence lengths \(a+1>b\) and lie in \(\ker P^m\). They are independent modulo \(W\) by applying the highest relevant \(P\)-power to any putative relation. Thus the radical of the symmetric pairing \(B=P^m:M\to M^*\) has dimension at least \(s+m-b\).

Let \(L\subset M\) denote the span of all coefficients of sections along this same pencil. This space is totally isotropic for \(B\): for any two sections \(v(z),\widetilde v(y)\), expand
\[
 (y-z)^mP^m=\big(y(P+zX)-z(P+yX)\big)^m.
\]
Every term has at least \(b\) factors of one of the two indicated linear forms, as \(m\ge2b-1\). It therefore annihilates one section in the product \(v(z)\widetilde v(y)\). Dividing off the nonzero scalar formal factor \((y-z)^m\) makes the whole pairing vanish coefficientwise. For each \(c=0,\ldots,i\) the vector \(P^m w_{m+c-b+1}\in B(L)\) has exact \(P\)-nilpotence length \(c+1\) by (1). These \(i+1\) vectors are independent. The radical quotient of \(B\) consequently has a totally isotropic subspace of dimension at least \(i+1\), so its rank is at least \(2i+2\). We obtain
\[
                     h_i\ge s+m-b+2i+2=e-b+s+2\ge e-q+3 .
\]
This is the desired bound, without a Sperner hypothesis.

### 2. Simultaneously sharp examples

Construct \(F=\sum_{\nu} Z_\nu^{[1]} f_\nu(u,v)\), with \(f_\nu\) distinct binary monomials of degree \(e-1\) in divided-power notation. Choose them so that the binary degree-\((e-i)\) forms reached by order-\((i-1)\) contraction span exactly the first \(e-i-q+2\) binary monomials, in the order of increasing \(u\)-exponent. To do so, cover that consecutive integer interval by length-\(i\) subintervals (successive ones with last interval adjusted back as needed); a subinterval \([a,a+i-1]\) is the degree-\((e-i)\) output of \(u^{[a+i-1]}v^{[e-i-a]}\). The number of reachable monomials is at least \(i+1\) under \(2q-1\le m\).

The contractions of \(F\) of order \(i\) containing a \(Z_\nu\) thus span a binary space of dimension \(e-i-q+2\). Independent of that space, the binary operators of order \(i\) span an additional \(i+1\) dimensions of contractions. Indeed an operator producing only binary output would annihilate every \(f_\nu\), hence every one of the chosen degree-\((e-i)\) binary monomials. They include the first \(i+1\) monomials. A degree-\(i\) operator has no nonzero linear combination annihilating them: for each \(u\)-exponent \(a\in[0,i]\) use the chosen monomial of exponent \(a\) and extract the coefficient with output \(u\)-exponent zero. Thus \(h_i=e-q+3\). Finally \(P^q\) on the binary output subspace maps into binary divided forms of degree \(e-i-q\), a space of dimension \(e-i-q+1\), smaller by one than the source. It cannot be injective for any \(P\). This witness uses only contraction and dimensions, with no restriction on the field. 
