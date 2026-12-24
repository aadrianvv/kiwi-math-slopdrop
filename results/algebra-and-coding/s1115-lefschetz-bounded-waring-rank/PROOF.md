# Arbitrary reduced supports and coefficients: uniform high-degree SLP at bounded Waring rank

**Theorem.** Let \(K\) be a field of characteristic zero, and let \(L_1,\ldots,L_s\) be nonzero linear forms with pairwise distinct projective classes, \(w_j\in K^\times\). Put \(F=\sum_{j=1}^s w_j L_j^d\), and \(A=K[\partial]/\operatorname{Ann}(F)\) with differential apolarity. If \(s=1\), \(A\) has the strong Lefschetz property in every degree. For \(s\ge2\) it has SLP whenever
\[
 d\ \ge\ 2(s-1)+N(N-2),\qquad N=\binom{s}{\lfloor s/2\rfloor}.
\]
In particular for each Waring rank bound \(s\), the displayed threshold works uniformly in the number of variables, the locations of the summands, and their nonzero coefficients. Rank at most \(s\) over an extension field is sufficient: apply the theorem there, then descend existence by the nonzero minors in each degree. No positivity, general-position, or compressed hypothesis.

## 1. Independence of high powers of squarefree products

Let \(q_1,\ldots,q_b\) have distinct root sets, each a product of the same number of distinct factors from one fixed finite set of pairwise nonproportional affine linear polynomials. If \(m>0\) and \(m\ge b(b-2)\), their \(m\)-th powers are linearly independent. The claims for \(b=1,2\) follow immediately since the polynomials are nonzero and for \(b=2\) their powers are nonproportional by their root sets. For \(b\ge3\), suppose there is a minimal relation with \(h\) terms, \(3\le h\le b\). Divide out the \(m\)-th power of the squarefree product of the roots common to all these terms. The remaining \(h\) polynomial bases are squarefree of equal degree \(e>0\), with no root common to all.

The Wronskians (derivative orders \(0,\ldots,h-2\)) of the \(m\)-th powers of any \(h-1\) of these remaining bases are nonzero and proportional: the \(h-1\) independent polynomials form a basis of the same span, and Wronskians change by a nonzero constant determinant. (In characteristic zero, a basis with distinct leading degrees shows the Wronskian of independent polynomials is nonzero, by the falling-factorial Vandermonde.) At any root \(a\), choose as the omitted column one of the polynomials not vanishing there. If \(t_a\) bases contain \(a\), every term of this Wronskian vanishes to order at least \(t_a(m-h+2)\); each such column has a common factor \((T-a)^{m-h+2}\). The common Wronskian therefore has degree at least
\[
 (m-h+2)\sum_a t_a=h e(m-h+2).
\]
Its degree is at most \((h-1)me-\binom{h-1}{2}\), by the derivative orders of its rows. These inequalities are incompatible since \(m\ge b(b-2)\ge h(h-2)\). This proves the claimed independence.

Consequently the same independence holds for any \(b\) distinct equal-cardinality products of the projectively distinct homogeneous forms \(L_j\): restrict to a generic affine line in their argument space. Concretely, choose direction \(v\) with all \(L_j(v)\ne0\), and offset \(u\) avoiding the finitely many proper hyperplanes \(L_j(u)L_k(v)-L_k(u)L_j(v)=0\), so the affine restrictions have distinct roots. When \(s\ge2\), the existence of projectively distinct forms guarantees argument dimension at least two.

## 2. Centered pairings

Write \(P_j\) for the nonzero coordinate vector of \(L_j\). Let \(E_i\) be the matrix whose columns are evaluations at \(P_j\) of a basis of differential forms of degree \(i\). For all \(i\ge s-1\) it has column rank \(s\). Indeed, for each \(j\) multiply \(s-1\) linear forms vanishing at the other respective points but not at \(P_j\), and for greater degrees multiply by a power of a common linear form nonvanishing at all points. In particular \(F\ne0\) for the indicated \(d\), by independence of the degree-\(d\) powers tested against these separators. For \(i\le d/2\), complementary degree \(d-i\ge s-1\); the catalectic pairing
\[
 (p,q)\longmapsto p q(\partial)F=d!\sum_j w_j p(P_j)q(P_j)
\]
has rank \(\operatorname{rank}E_i\). Its kernel on the degree-\(i\) side is exactly \(\operatorname{Ann}(F)_i\), either by complementary differentiation or by the full column rank of the complementary evaluation matrix and the formula.

Let \(r=\operatorname{rank}E_i\), and choose \(r\) independent rows to form \(E\). Their monomials/forms are an apolar basis of \(A_i\). Set \(m=d-2i\). The pairing centered with a differential linear form \(\ell\), \((p,q)\mapsto pq\ell^m(\partial)F\), has matrix up to \(d!\)
\[
 E\,\operatorname{diag}\big(w_j\ell(P_j)^m\big) E^{\mathsf T}.
\]
If \(i\ge s-1\), then \(r=s\), and this matrix is invertible for every \(\ell\) nonvanishing at all \(P_j\) (or for every \(\ell\) if \(m=0\)). If \(i<s-1\), then \(m\ge N(N-2)+2>0\). Its determinant is, by Cauchy–Binet,
\[
 \sum_{\substack{B\subseteq[s]\\ |B|=r}}
 (\det E_B)^2\prod_{j\in B}w_j\,\left(\prod_{j\in B} L_j(\ell)\right)^m,
\]
where \(L_j(\ell)\) denotes the evaluation in the coefficient-vector coordinates of \(\ell\). At least one coefficient is nonzero, and at most \(\binom{s}{r}\le N\) summands appear. Their powers are independent by Section 1. Thus the determinant is not the zero polynomial.

The finitely many determinants have a simultaneous nonvanishing point over the infinite field \(K\). The apolar perfect pairing identifies their invertibility with isomorphism \(A_i\to A_{d-i}\) via multiplication by \(\ell^{d-2i}\), at all \(i\le d/2\). These centered isomorphisms imply strong Lefschetz for the same \(\ell\): the map \(A_i\to A_j\) for \(i\le j\) is injective when \(i+j\le d\), by factoring the centered map through \(A_j\), and surjective when \(i+j\ge d\), by duality with the first case.

## 3. Exact literature and project scope

Martins and Miró-Roig, [*Artinian Gorenstein algebras with Macaulay dual generator with fixed Waring rank*, Theorem 5.4](https://link.springer.com/article/10.1007/s13163-026-00596-2), [arXiv:2608.12621](https://arxiv.org/abs/2608.12621), prove SLP in all degrees for **general** choices of the summand forms. The present theorem is an arbitrary-support result at high degree, and does not replace their all-degree theorem. The determinant criterion is standard apolarity, as in [Maeno–Watanabe](https://doi.org/10.1215/ijm/1266934795).

The high-power principle is not new: Alexandru Crăciun, [*Linear independence of powers for polynomials*, arXiv:2507.10163](https://arxiv.org/abs/2507.10163), gives a general cubic-in-\(b\) degree-independent bound \(m>\max\{b\binom{b-1}{2},2\}\) without our equal-degree squarefree hypothesis. It could be substituted in Section 2 for a weaker quantitative threshold. The displayed quadratic cutoff is itself an older consequence of [de Bondt, *Another generalization of Mason’s ABC-theorem*, arXiv:0707.0434](https://arxiv.org/abs/0707.0434), even for arbitrary polynomials. To apply it, take a minimal linear relation among the powers, absorb nonzero coefficients by taking roots over an algebraic closure, and divide out the common polynomial gcd of the bases. Their Fermat–Catalan relation contradicts the equal-exponent threshold $m\ge b(b-2)$ (or the threshold for its smaller number of terms). Section 1 gives a direct proof in the special case used here. No claim of priority for the power-independence principle or its quadratic cutoff. A targeted search did not find the arbitrary-support bounded-rank application itself; this is provisional, not completion of the codimension-three conjecture or a statement about nonreduced apolar schemes.

For completeness, for \(s=1\) the algebra is a one-variable truncated polynomial ring, or \(K\) if \(d=0\). A list with repetitions combines over the field first, cancels zero weights, and uses the resulting support size \(s'\le s\); the numeric threshold is nondecreasing. Over an infinite characteristic-zero ground field, proof over a splitting extension descends because each centered determinant on a ground-field basis is a nonzero polynomial there if nonzero after extension.
