# The quintic for triangle-free binary rank seven, without a size bound

4 December 2026. Working proof. Let P be a connected triangle-free binary rank-seven matroid (in particular simple, with girth at least four). Then g₅(P)≥0 for every ground-set size. The proof uses the earlier independent-terminal aggregate geometry lemma, not the finite residual computation.

Orient as M=P*. The rank-seven quartic/quintic reduction shows that the only potentially negative g₅ terminal is an independent flat F with P|(E−F) equal to a direct sum A⊕B of an affine cube AG(3,2) and a 4-circuit. On the M/F side the two blocks have ranks four and one, each with top coefficient 1 (the cube is self-dual and its top is 1; the other block is U_(1,4)). Every negative occurrence is therefore a unit; aggregate over the singleton-prefix orders of F. Connectedness rules out an empty F in this case.

## Both sides are attached at every prefix point

Every point b∈F lies outside both span_P(A) and span_P(B). The only nonzero vectors in the four-dimensional affine-cube span not already in A are the seven nonzero differences of cube vertices; including any would form a triangle. The only other nonzero vectors in the three-dimensional span of the 4-circuit are similarly its pair sums. Thus triangle-freeness and simplicity give the stated exclusions.

Dual rank translates this into double attachment in M: for C=A or B and D the other block,

```math
r_M(F+C)-r_M((F-b)+C) = 1+r_P(D)-r_P(D+b) = 0.
```

In particular b is not a coloop of the candidate local receiver Y=(M|(F+C))/(F−b), and Y/b is the specified exterior block.

## Either geometric receiver has enough local capacity

By the independent-terminal aggregate geometry lemma, at most one unit survives over all prefix orders at F, and any unit has at least one available receiver flag at F+C for one of the two shores; its singleton prefix is F−b for some b∈F. The receiver's final ordinary factor is the rank-top coefficient of Y with a free extension, and its terminal top factor is 1. Both possibilities for Y give at least one unit:

- If the promoted block is the cube, Y/b is the strictly balanced affine cube (every proper nonempty subset has positive deficit 2r−|S|). The whole cube in Y has rank five since b is spanned by it, and size eight. Every proper subset avoiding b either lies properly in the cube, preserving its positive deficit, or is the whole cube, of deficit two. A subset containing b has one more deficit than its image in the cube. Therefore Y has rank five, size nine, and positive deficit on every proper nonempty subset. Its free extension has rank five, size ten and is strictly balanced: a proper spanning subset of Y without the free point has at most eight points and deficit at least two, and for a nonspanning subset adjoining that point raises rank by one. The established top formula for strictly balanced matroids gives a unit (as for the cube).
- If the promoted block is the parallel rank-one 4-set, Y is binary rank two and b is not parallel to a shore point (otherwise that point would be a loop in Y/b). Since b is not a coloop, the shore uses the other two binary directions. Thus Y simplifies to U_(2,3); its free extension simplifies to U_(2,4), with top coefficient 1.

## No receiver reuse

Fix a receiving flat R, its actual preceding singleton-prefix flag terminating at L, and its geometric occurrence. A source routed here has F=L+b with b∈R−L and external block D=E−R. Every source b is in the span of D in M/L by double attachment (apply the rank equality on the D-side). If distinct b,b' were sources, then b' would be a nonloop in M/(L+b) since F is a flat, and would lie in the span of D there. But b' is in the promoted side R−F, which is rank-additive against D in that contraction; this is impossible. Hence a receiver is used at most once. Different actual occurrences have separate capacities. This proves the sign of the entire coefficient.

## The parallel quartic narrowing

For g₄ the only exceptional spanning terminal is Fano-dual plus a 4-circuit. Exactly the same attachment calculation works unless an extra point is the missing eighth cube point: every nonzero vector in the cube span outside the affine hyperplane is still a pair sum after removing one vertex. When the missing point does not occur, both attachments hold. One receiver has ordinary capacity 1 times the Fano terminal top 3; the other, which promotes the Fano block in M/F, has ordinary capacity at least its top 3 by the excess-one local-capacity lemma, times terminal top 1. Uniqueness holds exactly as above. Thus g₄≥0 for every triangle-free binary rank-seven matroid **without** AG(3,2)⊕U_(3,4) as a restriction, regardless of ground size. If this restriction occurs, the missing-point case still needs payment or a separate proof. The proof of g₅ above already includes such matroids.
