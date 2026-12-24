# Arbitrarily many common-height cuts of Hanner and mixed factors

This is a genuine multicut extension, including exact coincident critical heights. It is not a claim for arbitrary codimension-two cube sections or the full Kalai conjecture.

## 1. Statement

For each i=1,…,r let K_i be a full-dimensional origin-symmetric polytope, with a linear height t_i. Assume that (K_i,t_i) admits the *mixed height decomposition* from [the two-level section paper](kalai-two-level-section-product.md): its nonempty faces are partitioned into cyclic triples (F_0,F_1,F_2) with
\[
 m(F_j)=-M(F_{j+1})\quad(j\bmod 3),
\]
and singleton faces with symmetric height ranges. Here m,M are the extreme t_i heights of a face. Normalization of the triple containing K_i is not needed in this argument. Wu–Peng prove such triples with no leftovers for any height on any Hanner polytope. The mixed extension permits arbitrary two-level directions, and products/free sums mixing those with Hanner factors, with any scales and silent factors.

If every t_i is nonzero, the common-height section
\[
 K=\{(x_i)\in\prod_i K_i:t_1(x_1)=\cdots=t_r(x_r)\}
\]
has dimension \(\sum_i\dim K_i-r+1\) and at least \(3^{1-r}\prod_i s(K_i)\) nonempty faces, where s includes the whole face. In particular it satisfies Kalai if the input factors do. If some heights vanish identically, K is instead the product of the nonzero factors' central hyperplane sections and the unchanged silent factors. The one-cut bound then gives \(s(K)\ge 3^{-a}\prod_i s(K_i)\), with a the number of nonzero heights and the actual codimension.

## 2. Reduction to finite interval ensembles

To each face F attach \(I(F)=t_i(\operatorname{relint}F)\). This is (m(F),M(F)) if the endpoints differ, and their singleton otherwise. The product face ∏F_i meets the common-height section in its relative interior exactly when \(\bigcap_i I(F_i)\ne\varnothing\). This gives a bijection onto the nonempty section faces: restricting an ambient inequality description to the section identifies the minimal face at a point by its active inequalities, including redundant equalities. Thus every section face comes from the unique ambient face whose relative interior contains any point in its relative interior. Dimension is as stated since the joint height map is onto R^r and the section contains 0 in its relative interior.

Take for each triple T the six-labelled ensemble \(T\sqcup(-T)\) at weight 1/2, and for each leftover S take two singleton groups \(\{S\}\), \(\{-S\}\), each at weight 1/2. This is the average of the original partition with its antipodal image. Each actual face has total weight one, even if T contains its own antipodes and even if the set of leftover faces is not antipodally invariant. The ranges of singleton groups are symmetric and contain zero.

Put \(q_j=-M(F_j)\), so that \(m(F_j)=q_{j+1}\) and \(q_j+q_{j+1}\le0\). The six-labelled ensemble's closed intervals are exactly
\[
 [q_j,-q_k]\quad (j\ne k),
\]
with each taken open unless a singleton. This multiset is symmetric under sign. In particular \(q_j+q_k\le0\) for distinct indices. The following count concerns labelled choices, including repetitions of ranges.

We prove per fixed choice of one weighted ensemble for each factor that at least \(3^{1-r}\) of its Cartesian product of range labels have common intersection. If at least one group is a singleton, let m be the number of six-groups and b=r−m≥1. Each six-group has at least two intervals containing zero, as is also seen explicitly below. Thus at least \(2^m\) choices intersect at zero, enough since the target is \(3^{1-r}6^m=3^{1-b}2^m\). It remains to show at least \(3\cdot2^r\) choices for r six-groups.

## 3. Sharp common-intersection count for symmetric triangle pairs

If all q in some group are strictly negative, all six of its intervals contain 0, and the other groups each have at least two at 0. This immediately gives \(3\cdot2^r\). Likewise if all q in some group are zero, all its six singleton intervals are {0}.

If at least one group has a zero q but not all zero, the other q's there are nonpositive. If precisely one q is zero, the group supplies two intervals across zero, two strictly on the positive side starting at zero, and two strictly on the negative side ending at zero. If precisely two q's are zero, replace the two across-zero intervals by two singleton {0}'s. In either case these are three pairwise disjoint two-label lists at heights 0,+ε,−ε, for all sufficiently small ε>0. Every other group under consideration has at least two intervals at all three heights: this is immediate in these zero cases, and if a group's q's have one strictly positive entry the two across-zero intervals have a genuine open neighbourhood of 0. The previously treated all-zero and all-negative groups can be excluded first. Thus the three heights give disjoint collections of at least \(2^r\) tuples each.

In the remaining case every group has one positive and two negative q's, so write \(q=(a,-b,-c)\) with \(b,c\ge a>0\). Its two across-zero intervals are \((-b,c),(-c,b)\); the positive intervals have closed endpoints \([a,b],[a,c]\) (open unless the endpoints coincide), and the negative intervals are their opposites. Put \(a_*=\min_i a_i\). Nonminimal groups have both across-zero intervals at both heights \(a_*\) and \(a_*+\varepsilon\) when ε is sufficiently small.

Classify the groups with \(a=a_*\): k have both b,c>a, m have exactly one of b,c equal to a, and z have b=c=a. At height a_* all three types have exactly two options: two across-zero, one across-zero plus one singleton, or two singletons, respectively. If z>0, every tuple so obtained is outside the \(2^r\) all-across-zero tuples, and gives \(2^r\) extra positive tuples; reflect for negative.

If z=0, ignore the common factor of 2 choices per nonminimal group. At a_* the minimal groups give \(2^{k+m}\) choices, of which \(2^k\) are all-across-zero. At \(a_*+\varepsilon\), the k groups offer four choices each (two across-zero, two strictly positive), and the m groups offer two each (one across-zero, one strictly positive), for \(4^k 2^m\) choices, again \(2^k\) all-across-zero. Noncentral choices from the two heights are disjoint: at a_* they use a singleton at a_*, while at \(a_*+\varepsilon\) they use a strictly positive interval and no such singleton. Thus there are at least
\[
 (2^{k+m}-2^k)+(4^k 2^m-2^k)\ \ge\ 2^{k+m},
\]
because \(k+m\ge1\). Restoring the nonminimal factors yields \(2^r\) new positive tuples. These cannot occur at a negative height, so reflection gives \(2^r\) additional negative tuples. Along with the \(2^r\) central tuples this proves the required count.

Summing the labelled estimate with the ensemble weights proves the theorem, with no genericity, no perturbation, and no counting of endpoints of nonconstant face heights as relative interior points.

## 4. Cube-matrix interpretation and prior

Write a cube slice as \(A x=0\) using its coefficient columns. Suppose its nonzero columns lie on r distinct lines, and the r representative vectors form one linear circuit: they have rank r−1 and their unique dependence has all coefficients nonzero (equivalently every r−1 are independent). Group cube coordinates by line, and absorb the coefficients of the circuit into the block heights. Then \(A x=0\) says precisely that the r block heights are equal. The factors are cubes, with arbitrary height inside each block; arbitrary zero columns are free segment factors. Thus the conjectured count holds for this entire class of cube slices. The independent-line case is the product of the one-equation cube theorem. In particular every rank-two cube slice with at most three projective nonzero column directions is covered, including arbitrary ties and repetitions within a direction.

Every coordinate-zero subcut of these cube slices stays in the same class or becomes a product of independent one-equation cuts (if one or more full blocks vanish). Hence the coefficientwise transfer of [the two-level section paper](kalai-two-level-section-product.md) also gives the corresponding cuts of products of arbitrary known Kalai factors in designated two-level directions. Equivalently, group those factors inside each height block and apply the mixed decomposition directly.

[Wu–Peng, Hexagon 2611.01416v1, Lemma 3.2 and Theorem 3.6](https://hexagonmath.org/pdf/2611.01416v1#page=5) use the normalized triples for a single linear equation, not an arbitrary number of common-height equations. The use of their triangle decomposition as an input is essential. The new combinatorial component is the antipodal six-ensemble common-height estimate (the simple local product over unsymmetrized triples fails already for two weighted squares and a segment). No exact prior multicut statement of this scope was located in the targeted search. Arbitrary codimension-two coefficient columns can have more than three projective directions, so do not fall under this theorem.
