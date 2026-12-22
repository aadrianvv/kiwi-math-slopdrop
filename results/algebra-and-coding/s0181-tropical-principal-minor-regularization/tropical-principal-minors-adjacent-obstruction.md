# Adjacent lifts do not assemble: the open question after Theorem 4.1

This note answers **negatively** the representable analogue of Proposition 2.3(4) asked just after Theorem 4.1 of Al Ahmadieh–Rincón–Vinzant–Yu, [*Tropicalizing Principal Minors of Positive Definite Matrices*, arXiv:2410.11220v2](https://arxiv.org/pdf/2410.11220#page=12). The six-label example is finite at **every** coordinate, submodular, and each required adjacent homogenization lies in a genuine tropical Grassmannian over the same real Puiseux field. No jointly representing flag exists over **any** valued field. Six is minimal in the real and complex settings. Throughout ν=−val as in the paper.

## 1. Six-point Gale test and residue lifting obstruction

Take six distinct simple projective points of rank three with a prescribed matching into three pairs. Assume a transversal choosing one point per pair is a projective basis. Normalize their matrix to [I|A] with the mates in corresponding order. The three pair lines concur iff
\[
      a_{21}a_{32}a_{13}=a_{31}a_{12}a_{23}.
\tag{1}
\]
Indeed use the three line covectors (0,−a31,a21), (a32,0,−a12), (−a23,a13,0); concurrence is their determinant zero. There are no divisions by entries. Gale duality replaces the matrix by [−A^t|I]; the determinant equation just swaps the two triple products and is equivalent. This known Gale concurrence invariant is in [Libgober–Settepanella (2018), Proposition 4.4](https://www.journalofsingularities.com/volume18/libgober-settepanella.pdf#page=12); the calculation records the fixed-pair and field details used here.

If a rank-two row subspace L₂⊂L₃ projects the projective columns of L₃ into a rank-two matroid with a prescribed parallel pair and no loop, the projective line through that pair passes through the projection center (kernel of the surjective coefficient map K³→K²). Conversely if the center belongs to the line of two nonloop points, their images are parallel. For an upper rank-four L₄ containing L₃ on six labels, take orthogonal complements in K⁶: L₄^⊥ has dimension two and projects the rank-three Gale configuration of L₃ (row space L₃^⊥). Thus prescribing three parallel pairs in the dual of the upper ordinary matroid imposes ordinary primal concurrence by (1).

A finite multirank weight vector with central layer maxima zero can lift only if its zero-height supports lift as a joint ordinary flag over the residue field. In a hypothetical joint lift take scalar representatives of the prescribed height vectors (or normalize each considered layer to have maximum zero). All central Plücker coordinates then lie in the valuation ring and each considered layer has a unit. Reduce the Plücker and incidence polynomials; the surviving rank-two, rank-three and rank-four subspaces are nested, with bases exactly the zero-height sets. This also excludes closure-based tropical membership: over fields with full real value group any finite tropical point has an actual lift (the original paper’s §2.1 / fundamental theorem); alternatively use the real-valued ultraproduct residue of the companion top-heavy note on an approximating sequence to obtain an exact-valued flag before reducing its zero-height supports.

## 2. Explicit six-label obstruction and separate actual lifts

Define the rank-two support M₂ by its only nonbases 12 and 34 (labels 5 and 6 are separate singleton parallel classes). Define M₃ = U_(3,6). Define M₄ by its only nonbases 1234,1256,3456. Its dual has exactly the three parallel pairs 12,34,56. Here are simultaneous integer witnesses for each *separate* central adjacent pair:
\[
  L=
  \begin{pmatrix}
  1&2&0&0&4&-4\\
  0&0&1&3&4&-3\\
  1&1&1&1&1&1
  \end{pmatrix},\qquad
  U=
  \begin{pmatrix}
  1&2&0&0&4&5\\
  0&0&1&3&4&5\\
  1&1&1&1&1&1\\
  0&4&0&8&0&1
  \end{pmatrix}.
\tag{2}
\]
The first two rows and all rows of L realize ranks 2,3. The first three rows and all rows of U realize ranks 3,4. The determinant check is reproducible with:

    from itertools import combinations
    L = [[1,2,0,0,4,-4],[0,0,1,3,4,-3],[1,1,1,1,1,1]]
    U = [[1,2,0,0,4,5],[0,0,1,3,4,5],[1,1,1,1,1,1],[0,4,0,8,0,1]]
    def det(A):
        if not A: return 1
        return sum((-1)**i*x*det([a[:i]+a[i+1:] for a in A[1:]])
                   for i,x in enumerate(A[0]))
    def zero(A):
        return {''.join(str(j+1) for j in S)
                for S in combinations(range(6),len(A))
                if not det([[row[j] for j in S] for row in A])}
    assert zero(L[:2]) == {'12','34'}
    assert not zero(L) and not zero(U[:3])
    assert zero(U) == {'1234','1256','3456'}

There is no simultaneous ordinary flag over any field. A lower projection must have as center the unique intersection of primal lines 12 and 34. Since 5 and 6 are nonloops and not parallel in its image, primal line 56 does not contain that center. But the Gale argument for the upper matroid forces primal lines 12,34,56 concurrent. This is a contradiction. The three matroids are separately pairwise compatible in the intended adjacent sense; the differing conditions at the shared middle are precisely the obstruction.

Now define explicit **finite** heights:
\[
F(S)=
\begin{cases}
 -2(2-|S|), & |S|\le 1,\\
 0, & |S|\in\{2,3,4\},\ S\text{ a basis of }M_{|S|},\\
 -1, & |S|\in\{2,3,4\},\ S\text{ not a basis},\\
 -2(|S|-4), & |S|\ge 5.
\end{cases}
\tag{3}
\]
These are submodular: in the consecutive-size diamond F(S)+F(Sij)≤F(Si)+F(Sj), the upper bounds on the left and lower bounds on the right, for |S|=0,1,2,3,4, are both respectively −4,−2,0,−2,−4. All entries are finite, so diamonds imply full submodularity, as in the original Proposition 2.1.

To lift each adjacent pair over the same real Puiseux field, apply a generic right column operation I+tG separately to each of L and U. Every old nonzero prefix minor stays a unit. Every zero central minor has a one-column exchange to a basis: either rank-two pair does, and the rank-four nonbases are sparse paving (any two share exactly two labels). For such a missing minor its first-order coefficient contains a nonzero original exchanged minor attached to a distinct G entry; avoid finitely many residue hyperplanes. Thus every previously zero central minor has valuation order 1, while rank three stays uniform. For the lower matrix choose a generic linear combination of its first two rows: each column has at least one unit in its first two entries, so the combination has unit at every coordinate. Scale it by t² for the desired rank-one Plücker vector inside rank two. For the upper matrix append two generic constant rows times t², successively. Every set S of size k≥5 contains a four-element basis of the ordinary upper matroid (already among any five labels at most one four-subset is a nonbasis). In the Laplace expansion across the fixed first four rows the minimum order is therefore 2(k−4), attained for generic new rows because the leading polynomial has a nonzero coefficient at such a basis; complementary column choices give distinct residue monomials. This supplies all higher rank layers. Scalar rank-zero and rank-n coordinates cause no compatibility issue. Taken together these are each desired adjacent pair, and hence each one-marker homogenization lies in the required Grassmannian by the classical graph construction in the original §3 (or BEZ Remark 5.1.3). By the residue argument and the impossible ordinary flag, (3) has no joint realization.

## 3. Minimality at finite coordinates and prior

For finite weights, n≤5 admits no such obstruction over the real or complex field. At n=5 choose a lift of the only central adjacent pair, ranks 2 and 3. A prescribed rank-one valuation from its separate pair with rank 2 is a point in the tropical linear space of the chosen rank-two lift, which depends only on its Plücker heights. It therefore lifts inside that *chosen* plane. Dually the prescribed enclosing rank-four space lifts above the already chosen rank-three space, independently. The top and bottom have only scalars. At n=4 use any realizing rank-two plane and extend analogously on both ends; smaller n are immediate. For exact real linear-point lifting here, scale coordinates by elements of the prescribed values, normalize at a minimum Plücker basis, and reduce: membership means the initial matroid has no loops, so the reduced row space contains a vector with every coordinate nonzero over the infinite real residue field, and a lift gives the desired values. One can always work over the full real-exponent fields in finite tropicalization, as in the original §2.1. Thus six is minimal for both of the settings in their theorem.

The exact question asks whether *separately representable neighboring pairs* may replace the joint flag in the principal-minor criterion, while the weights are already submodular. This is stronger than ordinary failure of the flag Dressian to equal the tropical flag variety: Brandt–Eur–Zhang Example 5.2.4 instead has a single nonrealizable adjacent pair over the prescribed field, and even separate representability of its two members is not joint representability of that pair. The mixed-characteristic synchronization note similarly concerns a single pair, not a counterexample to the adjacent-lift criterion. Eur [arXiv:2611.23785](https://arxiv.org/abs/2611.23785) treats existence of a middle tropical subspace for a gap-two pair, another different seam. The six-point Gale concurrence identity itself has the primary prior cited in §1. The specific counterexample to the 2024 question was not located by the present search; keep priority provisional.

The three ordinary layers with respectively two, one, and zero selected dummy labels are exactly the corresponding layers of the classical Vámos matroid V₈ on pairs 12,34,56,de: its missing four-sets are the five pair-unions other than 56de. So the ordinary negative obstruction is also classical Vámos nonrepresentability, with the Gale proof above recording precisely why it appears in the shared middle. The new ingredient for the posed principal-minor criterion is the full finite shared coefficient table with submodularity and actual separate adjacent lifts, not nonrepresentability of Vámos. See the [Vámos companion](tropical-vamos-local.md) for the split height version and the stable-polynomial realization of this same finite table.