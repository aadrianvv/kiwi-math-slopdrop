# Face bounds for sections obtained by coupling two-level directions

Research draft. The relative factor-three statement extends the known Hanner hyperplane result in a different direction, allowing arbitrary centrally symmetric factors with the designated two-level normals; there is also a reduction for cuts of any codimension to sparse coordinate subcuts of a cube. Neither result asserts the original Kalai conjecture or a general cube multicut bound.

Write s(P) for the number of nonempty faces, including P. A **two-level direction** of a full-dimensional origin-symmetric polytope P is a nonzero linear functional t, normalized by scale, such that every vertex has t=+1 or t=−1. Only this one direction needs to be two-level; P need not be a two-level polytope. The two opposite level faces have dimension dim P−1: P is their convex hull and they are negatives, so its dimension is one more than their common dimension.

## 1. An exact polynomial formula and a cube transfer theorem

Let P_i be origin-symmetric polytopes of dimensions d_i≥1, 1≤i≤m, with two-level directions t_i. Put P=∏P_i and t(x)=(t_1(x_1),…,t_m(x_m)). For any linear L⊂R^m put P_L=P∩t^{-1}(L) and C_L=[−1,1]^m∩L. For J⊂[m] also put C_{L,J}=C_L∩{z_j=0:j∈J}.

**Theorem.** If s(C_{L,J})≥3^{dim C_{L,J}} for every J⊂[m], then
\[
 s(P_L)\ \ge\ 3^{-\operatorname{codim} L}\prod_i s(P_i).
\]
In particular if the factors satisfy Kalai's inequality, so does P_L. The hypothesis on the cube sections holds automatically if codim L≤1; no genericity of the cut or the factors' directions is needed.

**Face correspondence.** For a polytope R intersected with an affine subspace A, the nonempty faces of R∩A correspond bijectively to the faces F of R with relint F∩A nonempty, by intersection. A relative-interior point of G⊂R∩A has a definite set of active inequalities of R, and G is exactly the set on which all these are tight. This follows by viewing the inequality description of R restricted to A, with redundant rows allowed: the minimal face at a point is the common tight-inequality face. The same active set at the point determines F in the ambient R. This includes R itself and cuts containing entire faces, and proves both directions and uniqueness.

**The height counts of one factor.** Put A_i=P_i∩{t_i=1}, a_i=s(A_i), and b_i=s(P_i∩ker t_i). Since P_i is the convex hull of A_i and −A_i, the middle section is (A_i−A_i)/2. After translating A_i into the kernel, the normal fan of this section refines the normal fan of A_i: a maximizer face of the Minkowski sum is the sum of the maximizer faces of the summands. In particular b_i≥a_i. For explicit face-count justification, choose a relative-interior point of each cone in the normal fan of A_i. The cone of the refinement containing that point in its relative interior cannot have its relative interior in a different original cone. This picks distinct refined cones for distinct original cones.

The only possibilities for the relative-interior height image of a face of P_i are the singletons {+1},{−1}, or the open interval (−1,1); all vertices at one extreme give the first two, otherwise both extremes occur and the third applies. Their multiplicities are a_i,a_i,b_i, the latter by face correspondence at level zero. Thus s(P_i)=2a_i+b_i. Setting r_i=b_i/a_i≥1 gives the exact formula
\[
 s(P_L)=\left(\prod_i a_i\right)
 \sum_{\substack{F\text{ face of }[-1,1]^m\\ \operatorname{relint} F\cap L\ne\varnothing}}
       \prod_{i\text{ free in }F} r_i. \tag{1}
\]
Indeed each product face projects in relative interior precisely to the relative interior of one coordinate face F, and uses the stated 1-dimensional height multiplicities. Apply face correspondence to P_L.

**Coefficientwise lower bound.** Write r_i=1+u_i with u_i≥0 and expand the sum in (1). The coefficient of ∏_{j∈J}u_j is the number N_J of viable cube faces free in all coordinates of J. Every face of C_{L,J} is assigned by face correspondence to one such cube face, because z_j=0 lies strictly between −1 and 1. Hence N_J≥s(C_{L,J}). The section contains a relative ball about 0 in L∩{z_j=0:j∈J}; writing ℓ=dim L, its dimension is at least ℓ−|J|. By the hypothesis,
\[
 s(P_L)\ge 3^\ell\left(\prod_i a_i\right)\prod_i(1+u_i/3)
       =3^{\ell-m}\prod_i(2a_i+b_i).
\]
Also P_L contains a relative ball in t^{-1}(L), and t is onto, so dim P_L=∑d_i−codim L as claimed.

**One equation.** After fixing the coordinates in J to zero a central cube hyperplane is still a central cube hyperplane or a full cube. The cube lower bound, including ties, is Kitamura's Lemma 4.1 as cited by [Wu–Peng, §1](https://hexagonmath.org/pdf/2611.01416v1#page=1). Here is the short cyclic proof for completeness. Orient the coordinates so their coefficients are nonnegative. Label a cube face by −,0,+, with 0 meaning free. Rotate the three labels in every coordinate simultaneously. Each orbit of three faces contributes at least one: let A≥B≥C be the three total coefficient weights (in decreasing order, not necessarily cyclic order). The face with A free works if |B−C|<A; in the only positive exceptional case A=B>0=C, use the face with C free, whose two fixed sums cancel exactly. Zero weights in the free set do not affect a constant height. With no remaining nonzero coefficient the cube itself is uncut. This proves s(C)≥3^{dim C}, covering arbitrary coefficient scaling and vertex hits.

Line projections of the polar parent enjoy the dual conclusion by polarity, with the factor hypothesis imposed on the polar factors in the relevant directions.

## 2. Matched products and iteration

For two factors matched along t_1=t_2, (1) gives exactly 2a_1 a_2+b_1b_2. Its excess over s(P_1)s(P_2)/3 is 2(b_1−a_1)(b_2−a_2)/3. In particular equality in the relative estimate is exactly when one b_i=a_i, without any equality classification for the original conjecture.

This matched product is a genuinely reusable operation if each factor has several available two-level directions. Every section vertex has common t=±1: if t is in (−1,1), its minimal factor faces both have nonconstant height and hence dimension at least one; their product meets the matching hyperplane transversely in dimension at least one, so the resulting point is not a vertex. At t=±1 the corresponding face is a product of the two like-signed end facets. Its vertices are pairs of original vertices, so every original two-level direction on either factor is still two-level. Thus the bound survives arbitrary repeated binary matchings along such directions, when performed on factors in complementary spaces. It does not assert arbitrary cyclic constraints on multiple directions of a *single* factor.

As a test family, let \(D(A)=\operatorname{conv}((A,1)\cup(-A,-1))\). Matching the heights in \(D(A_1)\times D(A_2)\) gives \(D(A_1\times A_2)\). The input \(D(\Delta_k)\) is a (k+1)-crosspolytope since the lifted simplex vertices are independent. In particular \(D((\Delta_2)^r)\) is obtained from r octahedra by repeated matching, satisfying Kalai in dimension 2r+1. Its count is \(2\cdot 7^r+13^r\) (the base triangle has 7 faces, and its difference body is a hexagon with 13); for r=3 this is 2883, and the construction takes two cuts, not the single Hanner-parent cut. No novelty is claimed for any individual elementary family that another direct count may already cover.

## 3. Mixed product/free-sum expressions with Hanner factors

**Theorem.** Construct an origin-symmetric polytope P by products and free sums of positive-dimensional origin-symmetric factors in complementary spaces. On each leaf choose either (i) an arbitrary linear functional on a Hanner polytope or (ii) a nonzero two-level direction on an arbitrary origin-symmetric polytope, with any scale; zero restrictions on either kind are also permitted. Let t be the sum of these leaf restrictions, assumed nonzero. Then s(P∩ker t)≥s(P)/3. In particular the section satisfies Kalai if the leaf factors do, since both operations multiply s.

For clarity, this extends the exact height-triangle mechanism in [Wu–Peng, §§2–3](https://hexagonmath.org/pdf/2611.01416v1#page=2) by allowing symmetric-height singleton leftovers. Write the closed range of a face F as [m(F),M(F)] and W as the parent maximum. A triangle is an ordered cyclic triple of distinct faces with m(F_j)=−M(F_{j+1}). It is normalized when the triple containing the whole parent consists of that face followed by faces of constant heights +W,−W. A **mixed decomposition** is a normalized set of triangles and singleton faces whose ranges are symmetric about 0 (radius may be zero), partitioning all nonempty faces.

The Hanner factors have normalized triangle decompositions by Wu–Peng Theorem 3.6. For a scaled two-level direction, each spanning face has full symmetric range [−W,W]. By §1 there are at least as many spanning faces as faces at positive height. Pair each positive and negative opposite-face pair with a different spanning face; reserve the whole parent for any one pair. This produces the normalized triangle plus ordinary triangles in order (spanning,+,−); all remaining faces are symmetric-range singletons. For a zero functional use whole parent and any two distinct proper faces as the normalized triangle; every other face is a symmetric singleton.

In a product, ranges add. Pairs of triangles split into three triangles by cyclic offsets just as in Wu–Peng Lemma 3.4. One triangle against a fixed symmetric singleton gives a triangle (since its min is minus its max); two symmetric singletons give a symmetric singleton. The whole-product triangle stays normalized.

For a free sum R=R₁⊕R₂ label a proper face as [A,B], where A and B are proper faces or empty, not both empty. The lower end is the minimum and upper end the maximum of the two nonempty components' respective ends. Order the parents so W₁≤W₂, and write G_i⁺,G_i⁻ for the two special constant-height faces.
* The normalized triple of R and all joins [A,B] with B∈{∅,G₂⁺,G₂⁻} are accounted for by Wu–Peng Lemma 3.5(a,b): the whole-face triple is (R,[∅,G₂⁺],[∅,G₂⁻]); for every proper nonempty A of R₁ use ([−A,G₂⁺],[A,∅],[−A,G₂⁻]). This still uses all such A, including old singleton faces.
* If the two components are from ordinary blocks (neither special nor empty), use their cyclic offsets when both blocks are triples. If one is a singleton with symmetric range, hold it fixed while cycling the other triple: taking min of lower ends commutes with negation of the corresponding max of upper ends. If both are singletons, the join range is symmetric.
* For B in an ordinary triangle and A∈{∅,G₁⁺,G₁⁻}, use the exact three-triangle construction of Wu–Peng Lemma 3.5(d); it only uses B's own cyclic range identities and the constants ±W₁, not the absence of other singletons.
* For B a singleton with range [−r,r] and the same three A choices, if r≥W₁ all three joins have symmetric range [−r,r]. If r<W₁ the three ranges in order A=∅,G₁⁻,G₁⁺ are [−r,r],[−W₁,r],[−r,W₁], forming a triangle.

These cases are disjoint and exhaustive, so the construction iterates. In a triangle at most one face has m≥0 and M>0: it forces the subsequent face's upper end ≤0 and the previous face's lower end <0. No symmetric singleton has that property. Central symmetry pairs these noncontributing positive faces with the noncontributing negative ones. All remaining faces meet the section in relative interior by the open range test (or are contained in the kernel). Thus at least a third contribute, by face correspondence.

## 4. Scope and priority

Wu–Peng, [Hexagon 2611.01416v1](https://hexagonmath.org/2611.01416v1), prove arbitrary central hyperplanes for Hanner parents and credit Kitamura on cube hyperplanes. The cyclic arithmetic and the original product/free-sum triangle cases are theirs. Our additions are the arbitrary two-level factors via the difference fan with surplus, the extension of their triangle recursion by symmetric singleton ranges, and the exact nonnegative coefficient transfer to all codimensions with the stated cube-subcut hypothesis. [Aprile et al., arXiv:2106.12829, §2](https://arxiv.org/abs/2106.12829) study the matching operation (a simplicial glued 2-product after rescaling); we do not claim priority for the operation. [Kozachok–Magazinov, arXiv:1405.7954](https://arxiv.org/abs/1405.7954) concern perfect prismatoids (every facet direction two-level), not the one-direction sectional factor bound.

The cube-subcut condition is not cosmetic: taking every factor to be a segment makes the unrestricted multicut assertion equivalent to the original conjecture, since all origin-symmetric polytopes embed linearly as central cube sections via their paired facet slacks.
