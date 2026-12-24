# Sparse weighted lines, arbitrary doubled classes, corank three

Independently reviewed. Companion to the [one-double weighted theorem](stanley-corank-three-weighted-triangle-packing.md), but exact hypotheses differ: we treat arbitrarily many doubles and require sparse total long-line weight, not the exceptional three-line cap cases outside that bound.

**Theorem.** Let N be a finite simple rank-three matroid, and replace any subset of its points by parallel pairs, leaving all other points singleton, to obtain Q. Let n be the number of physical elements. Give N's points weights 1 or 2. Call a line long if its total weight L_i is at least 4, and put a_i=L_i−1 and S=Σ_i a_i. If S≤n−1, then h(Q*) is a pure O-sequence. In the one-double subcase with at most three long lines, the companion theorem can also cover S>n−1.

**Priority.** [Liu, Zenodo 23569812 v1.0.0, Theorem 1.1](https://doi.org/10.5281/zenodo.23569812) claims the complete unweighted (= simple Q) case; no unweighted scope is claimed as new. [Pullagurla, Zenodo 24908685 v1, December 6, 2026](https://doi.org/10.5281/zenodo.24908685), Theorems 5C, 7, 8 and stated abstract, covers weighted cores with at most seven parallel classes, uniform cores, disjoint-line configurations, and cores consisting of two intersecting lines. The present sparse criterion is not subsumed by those families. For example choose any p≥3 ordinary geometric points in general position, all to be doubled, and pick two distinct lines through one of them avoiding every other doubled point. On each chosen line add two ordinary points. Generic choices avoid any other triple incidences; add as many generic ordinary points as needed to have n≥3 binom(p,2)+7. Then exactly the binom(p,2) doubled-pair lines and those two intersecting lines are long, each of weight 4. Hence S=3 binom(p,2)+6. The unweighted core is nonuniform, has two intersecting nontrivial lines but also points outside their union, and the number of classes and doubles are both unbounded. No claim of exhaustively certified priority beyond comparison to these primary sources.

## 1. Geometry and the exact pair correction

Let r=n−3, p be the number of doubled points, and p_i the number of doubled points on long line i. Use P=binom(n,2)−Σ_i binom(L_i,2), w=n−1−S≥0, and A=P−w=binom(n−1,2)−Σ_i binom(a_i,2). Let T be the number of weighted 3-lines, T21 those with one double and one single. As in the one-double proof, a weighted line of size L contributes the principal-exclusion shift n−L through degree r, because after the spanning-set argument the only overcounts are empty or rank-one class occupations, of degree at least n−2. Difference from the simple-dual case does not require a new geometric argument here.

Stack the long-line exclusion triangles along the xy bottom row with a one-site gap. Their interval lengths are a_i−1, total interval-and-gap usage S−1≤r+1. Thus their pairwise least common multiple has degree ≥r+2, giving exact counts below and at degree r before deleting the T further allowed top monomials. Delete those T from the larger parity of z-rows, if T≤ceil(A/2). Each allowed lower monomial reaches degree r−1 by increasing z. At that degree the z-successor is never originally forbidden, and at most one successor is originally forbidden (gcd within one exclusion and the LCM separation between two). If the current z parity is chosen for removal use the z-successor; if not use a surviving x or y successor. This is precisely the companion purity argument.

The weighted cross-class pair budget is
3T ≤ P − p + Σ_i p_i + T21.
In fact the total cross-class pair weight is binom(n,2)−p; long line i uses binom(L_i,2)−p_i; a weighted 3-line uses 3 or 2 pairs according to type, while a weighted 2-line may also use a pair. Thus the inequality allows the unused 2-line pairs. Denote by m_i=L_i−2p_i the number of single points on line i. Counting each double-single pair gives exactly
T21=p(n−2p)−Σ_i p_i m_i.
Each double-double pair lies on one long line, so Σ_i p_i(p_i−1)=p(p−1). Therefore, defining G as the pair correction, we have
G=−p+Σ_i p_i+T21=p(n−3)−Σ_i p_i(a_i−2),          3T≤P+G.                 (1)
Write
A=Σ_{i<j}a_i a_j+w S+binom(w,2).
A sufficient bound for parity capacity is A≥2w+2G. Its margin is
F + w(S−2p−2)+binom(w,2), where
F = Σ_{i<j}a_i a_j − 2Σ_i (p−p_i)a_i − 4Σ_i p_i +4p.                      (2)
We prove the bound except for explicitly counted small-profile shapes, where we show T≤ceil(A/2) directly.

For p=0, the same sparse packing gives the unweighted result (already covered by Liu): if q≥1 then A≥wS≥3w, and if q=0 there are no principal exclusions but T ordinary 3-line top holes are still removed. Here T≤n(n−1)/6, while A=binom(n−1,2), so T≤A/2 for n≥6. For n=4,5 the rounded half-capacity suffices by the integer pair bound, and for n=3 rank three gives T=0. For p=1 use the already established one-double companion, §2. Assume p≥2.

## 2. Doubled points not all on one line

Now p≥3. Let the heavy-core lines be those containing at least two doubled points. Restricted to the doubled points these form the line system of a simple noncollinear rank-three matroid. With their minimal a_i=2p_i−1, let S₂=Σ(2p_i−1) and q₂ be their number. Then
S₂≥5p−6.
Indeed if its longest line has a≥3 doubled points, the lines meeting it in one doubled point group the p−a external doubles separately for each point on it. For each of those a points their contribution totals at least 2(p−a)+1. None of these lines is counted at a different point of the longest line. Including its 2a−1 gives 2a(p−a)+3a−1; the minimum on 3≤a≤p−1 is at an endpoint, and both give at least 5p−6. If no line has three doubled points, S₂=3 binom(p,2)≥5p−6 for p≥3.

To lower-bound F in (2) first reduce to these heavy-core lines and their minimal a_i. For a given core line i, pick any double on it: the lines from that point to external doubles partition the p−p_i external doubles, each line contributing ≥2 times the group size to Σ_{j≠i}a_j at their minimal degrees. Consequently increasing a_i from its minimum cannot decrease F, whose derivative in this variable is Σ_{j≠i}a_j−2(p−p_i)≥0. Adding a line with p_i=0 increases F by a_i(S_prev−2p), and adding one with p_i=1 increases it by a_i(S_prev−2p+2)−4; both nonnegative, since S_prev≥S₂≥5p−6 and p≥3. Thus the reductions preserve a lower bound.

For the minimal core, putting D=S₂−2p, expansion using Σ p_i(p_i−1)=p(p−1) gives
F_core=(D²−2D−3q₂)/2.
Since each 2p_i−1≥3, q₂≤S₂/3 and this is at least (D²−3D−2p)/2. For p≥4, D≥3p−6 and
(3p−6)²−3(3p−6)−2p=9p²−47p+54>0.
Also S≥S₂≥2p+2 so the w-term in (2) is nonnegative. This settles p≥4.

For p=3 noncollinear the minimal core has three a_i=3 and F_core=−3. The first extra ordinary weight on a core line increases F by 6−2=4; the first extra long line with p_i≤1 increases F by at least 9. So only the exact three minimal lines remain. There S=9 and w≥3 clears the deficit by (2). If w=0,1,2 then n=10,11,12 and m=n−6=4,5,6 ordinary points respectively. No ordinary point lies on a core long line and no other long lines exist, hence T21=3m. The ordinary triples number at most 1,2,4 for m=4,5,6: on 4 points two triples share a pair; on 5 any three triples with pairwise intersection ≤1 would use at least six points; on 6 each point is in at most two triples. Therefore T≤13,17,22 respectively. The values A=27,36,46 give capacities ceil(A/2)=14,18,23. This closes the only deficit.

## 3. All doubled points on one line

Let H be that line (the line of any two doubled points), and let m=L_H−2p be its ordinary point count. Its a_H=2p+m−1. All other points are ordinary. Let B=Σ_{i≠H}a_i and E=Σ_{i≠H}p_i(a_i−2), with each other p_i at most one. Formula (1) gives G=p(B+w)−E. Subtracting 2w+2G from A gives
(m−1) B + Σ_{i<j, i,j≠H}a_i a_j + w(m−1+B−2) + binom(w,2) +2E.             (3)

If there is at least one other long line and m≥1 then B≥3 and (3) is nonnegative. If there are at least two other long lines and m=0, their pair products total at least B (each a_i≥3), and again (3) is nonnegative.

For exactly one other long line J with a_J=b≥3 and m=0 there are two cases. If J contains a double then E=b−2, making the margin b−4+w(b−3)+binom(w,2), nonnegative except possibly b=3,w=0,1. In those cases J contains two ordinary points, the total number of ordinary points is 3+w, and T21=p(3+w)−2. There are zero ordinary 3-lines when w=0 (the only ordinary triple includes the two points on J and a point off J), and at most one when w=1. The A values are 6p−3 and 8p−1, whose rounded-up half-capacities suffice. If J has no double then E=0 and the margin is −b+w(b−3)+binom(w,2), nonnegative for w≥3. The two lines are then disjoint, so n≥ΣL_i=S+2 and w≥1. For w=1,2 all ordinary points lie on J except possibly one; no weighted 3-line among ordinary points occurs. Thus T=T21=p(b+w), and A−2T=(w−1)b−w+binom(w,2) is −1 at w=1 (round up) and nonnegative at w=2.

Finally suppose H is the only long line. Here A=w(2p+m−1)+binom(w,2), T21=pw, and w counts ordinary points outside H. Equation (3) is nonnegative if m≥3, or w≥7−2m. For the exceptional small w:
- m=2, w=1,2: every ordinary 3-line outside H uses at least two outside points, so at most binom(w,2) such lines, below the capacity in addition to pw.
- m=1, 1≤w≤4: lines through the one ordinary point of H use disjoint outside pairs, at most floor(w/2); triples entirely outside occur only when w≥3 and number at most one. These bounds fit the capacity ceil(A/2) in addition to pw.
- m=0, 1≤w≤6: ordinary triples use only the w outside points. At w=1,2 there are none, at w=4 at most one, at w=5 at most three by counting pairs, and at w=6 at most five. The corresponding capacities are pw, pw, pw+1, pw+3, pw+5. At w=3, r=2p and the only excluded principal triangle is x≥3; the z-even counts in the three allowed x-rows are p+1,p,p, totaling 3p+1. This is enough for T21=3p plus the possible outside triple.
The case w=0 with H the only line is excluded by rank 3. All cases are closed.