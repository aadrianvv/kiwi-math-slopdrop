# Intrinsic lex comparison in positive characteristic with few distinct powers

**Theorem.** Let \(B=k[x_1,\ldots,x_n]/(x_1^{e_1},\ldots,x_n^{e_n})\), \(2\le e_1\le\cdots\le e_n\le\infty\), over any field. Suppose the number of distinct finite values \(e_i>2\) is at most four. Multiplicities, the number of squares and the number of free variables are unrestricted. For any graded ideal \(I\) of \(B\), let \(L\) be the degreewise lex ideal with the same Hilbert function. Then
\[
  \beta^B_{i,j}(B/I)\le\beta^B_{i,j}(B/L)
\]
for all \(i,j\), in fact by consecutive cancellations within each internal degree. These are intrinsic (possibly infinite) resolutions over \(B\), not over the ambient polynomial ring.

This concerns the positive-characteristic extension of [Murai–Peeva, Theorem 4.6.5](https://doi.org/10.1112/S0010437X1100741X), whose paper assumes an algebraically closed field of characteristic zero. It is different from the fixed-length total comparison in the [Caviglia–Sammartano companion](../s0357-caviglia-sammartano-infinite-betti/PROOF.md). We use the characteristic-free pair moves of §1 of that companion.

## 1. Reduction

The lex ideal exists by Clements–Lindström. It suffices to treat ideals of finite colength: in any given internal degree \(j\) replace \(I\) by \(I+B_{\ge N}\) with \(N>j\). This affects neither that internal degree of Tor nor any earlier degree, by the graded bar complex; the lex ideal is truncated in the same way. The moves in the cited §1 reduce to strongly stable monomial ideals over an algebraic closure, preserving the Hilbert function and increasing the Betti numbers by consecutive cancellations in reverse. Indeed at each initial-pair step the increase of a differential's rank from its associated graded value in internal degree \(j\) subtracts that many units in the two adjacent homological positions; all other changes preserve Betti numbers. Strongly stable here means closed under replacing an occurrence of any variable by an earlier one whenever the result is admissible.

## 2. A small cube for each strand

Every strongly stable monomial ideal \(J\) in this range has characteristic-independent multigraded Betti numbers over \(B\). Use the tensor product of the one-variable resolutions of \(k\) tensored with \(J\), in a fixed multidegree. In a finite-cap axis of exponent \(e\), the shifts are \(qe,qe+1\) at positions \(2q,2q+1\). Coefficient exponents available in a positive total degree are \(a-1,a\) for degree \(qe+a\), \(1\le a<e\), or \(0,e-1\) for multiples of \(e\); in total degree zero there is just 0. For a free axis the shifts are 0,1, so at positive total degree \(v\) the choices are \(v-1,v\). Call an axis with two choices active; the **jump** is the upper choice minus the lower. The nonzero terms of the strand correspond to subsets of active indices (those taking the upper choice) for which the coefficient monomial lies in \(J\); this family is an upset. The differential increases a single exponent, with the usual tensor signs.

More precisely take the exterior space with basis \(v_i\) for the active axes. The strand is the span of the exterior monomials of the upset with differential left wedge by \(\sum_i v_i\), up to a degree reversal and shift. Indeed in tensor signs the preceding homological indices at the vertex \(U\) are the indices at the all-lower vertex minus \(\mathbf 1_{i\in U}\). Hence an axis-dependent sign times the exterior wedge sign occurs; rescale the exterior generators to absorb those signs.

Group the active axes by jump length. In each group replace \(v_s\) at its **largest** index \(s\) by the sum of the generators in that group, retaining the others. This basis change and its inverse preserve the upset span: every nonzero replacement term exchanges an upper choice at \(s\) with the upper choice at an earlier index of the same jump, so strong stability applies one letter at a time without exceeding a cap. Now the differential wedges by the sum of the replaced generators only. Fixing the subset of unreplaced generators gives a direct summand, again an upset complex, on at most five indices (jump 1 and at most four distinct larger jumps). Signs from the fixed generators can again be absorbed into the active ones.

The cohomology dimensions of every such complex are characteristic-independent. In fact it is the augmented simplicial cochain complex of a simplex relative to the complementary down-set, up to shift. Simplicial complexes on at most five vertices have torsion-free integral homology: only dimensions \(i\ge1\) need checking, and combinatorial Alexander duality identifies reduced homology in degree \(i\) with reduced cohomology of the dual in degree \(m-i-3\le1\) on \(m\le5\) vertices. These groups are torsion-free by universal coefficients, with trivial/empty cases immediate. The augmented relative cohomology conclusion follows by the long exact sequence and universal coefficients. Hence the Betti numbers of \(J\), and therefore of \(B/J\), agree with those of the same monomial ideals over \(\mathbb C\). The same holds for \(L\), which is strongly stable. Murai–Peeva over \(\mathbb C\) completes the proof.

## 3. Sharp limit of this transfer

Five distinct exponents above two can already give a **strongly stable** ideal with a characteristic-dependent Betti number. This is not a counterexample to the intrinsic lex comparison.

Take \(e_i=1+2^{i-1}\), \(1\le i\le6\), put \(w_i=e_i-1\) and \(p_U=\prod_{i\in U}x_i^{w_i}\). Let \(T\) be the six-vertex triangulation of the real projective plane with facets
\[
 123,\ 124,\ 135,\ 146,\ 156,\ 236,\ 245,\ 256,\ 345,\ 346 .
\]
Indeed each edge is in exactly two triangles, every link is a five-cycle, and the connected closed surface has Euler characteristic \(6-15+10=1\). Generate an ideal by the \(p_U\) with \(U\notin T\), closing under admissible strong stability moves.

Its pure-corner occupancy is exactly the nonface family. Multiplication and all admissible Borel moves can only increase every initial prefix sum of exponents. If \(U\not\subseteq V\), at the least index \(i\in U\setminus V\) we have \(w_i>\sum_{j<i}w_j\), so the \(i\)-prefix at \(p_U\) is larger than at \(p_V\). Thus a corner reachable from a nonface corner remains a nonface. In multidegree \((e_1,\ldots,e_6)\) the tensor complex for the ideal is precisely the relative simplex cochain complex modulo \(T\). Its relative cohomology in degrees 2 and 3 has dimension one over \(\mathbb F_2\) and zero over \(\mathbb Q\), by the reduced cohomology of the projective plane. These yield different Betti numbers at homological positions 9 and 8 for the ideal (a \(t\)-cochain has \(t+1\) upper choices and hence homological degree \(12-(t+1)\)). The discrepancy persists after summing to internal degree 69 by universal coefficients in every strand. Any unrestricted comparison thus needs an argument beyond automatic torsion-freeness of strongly stable ideals.
