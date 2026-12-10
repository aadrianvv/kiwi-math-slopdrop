> **ID:** `Wave 2.3` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2019
> **Target / Source:** [Hopkins (2019), Conjecture 4.9 (arXiv:1902.07301)](https://arxiv.org/abs/1902.07301)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/03b-rowmotion-near-square.md`](supporting/03b-rowmotion-near-square.md), [`supporting/03c-rowmotion-side-gap-two.md`](supporting/03c-rowmotion-side-gap-two.md)
> **Scope & Prior-Work Credit:** Answers Hopkins (2019) Conj. 4.9 (arXiv:1902.07301) for all a,b at discrete height 1; credits Dao et al. (a=3,4) separately.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The discrete trapezoid antichain homomesy: complete proof draft

For every 1≤a≤b, each rowmotion orbit on order ideals of the trapezoid
T(a,b) has mean maximal-antichain size ab/(a+b). This is the ordinary
height-one antichain-size clause of
[Hopkins's 2019 Conjecture 4.9](https://arxiv.org/abs/1902.07301)
for trapezoids. No piecewise-linear or birational assertion or priority
claim is made. Square shapes are a known type B case (Hopkins, Theorem
3.8); 03b proves the case b=a+1 via type A. It remains to prove b≥a+2.

## 1. Root model and matching

Set N=a+b and r=b−a≥2. Model the roots of type A_(N−1) as intervals
(i,j), 1≤i<j≤N, ordered by inclusion. Let c=(a+1,b), and let F be
the filter left after removing the downset of c. The reversal σ fixes
c. The dual of F/σ is T(a,b): set (u,v)=(N−i,j−1), then take sorted
coordinates u≤v, u+v≥N, v≥b. Comparing sorted pairs is exactly the
quotient order by monotonicity of the minimum and maximum. The
order-reversing map from T(a,b) in the model
1≤i≤a, i≤j≤N−i is (i,j)↦(N−j,N−i).

An ideal of the quotient lifts to a reversal-invariant ideal of F.
Adjoin all roots below or equal to c to view it as an ideal I in the
full root poset with c∈I. The rowmotion update on these I is full
rowmotion followed by forcing all of the downset of c back in.
Indeed, full rowmotion toggles in reverse linear-extension order,
and the downset can be toggled last. All other toggles are exactly
those of F with the removed roots held present. Let A=max I,
f(A) its count of σ-fixed roots, and g(A)=1_{c∈A}. The fixed roots
form a chain, so f∈{0,1} and f≡|A| modulo 2. Because all roots of
the removed downset are below c, at most c itself can be in A.
The quotient-filter statistic is therefore
                 (|A|+f(A))/2 − g(A).                    (1)
Duality preserves this orbit average since taking complements
inverts rowmotion on the dual and exchanges maximal elements of an
ideal with minimal elements of the complementary ideal's outside
set, the maxima after a further rowmotion step.

We use the
[Armstrong–Stump–Thomas (AST) bijection](https://arxiv.org/abs/1101.1277),
Proposition 2.1, Theorem 3.2 and §3.1 inverse marking rule. Use the
circle labeled 1(0),...,N(0),N(1),...,1(1) clockwise. The two
semicircles of label types 0 and 1 will be called top and bottom,
respectively. An edge marks its larger numerical label, with ties
marking the bottom vertex. The right endpoints of A are the
increasing list of marked top labels, and its left endpoints are
the increasing list of bottom labels *not* marked. The two lists
are paired in order. AST Theorem 1.2(ii) and Theorem 3.2 identify
σ with a half-turn, and full rowmotion with clockwise rotation
by one slot.

## 2. Construct and rotate the matching

Use a circular word U of length N, with a opens '(' and b closes ')',
and fix a seam so that U is also a linear word. Cyclic parentheses
pairing matches each opening to the first closing that returns to
its starting height, traversing clockwise. Such a return exists
within one turn since b>a. The result is a noncrossing system of
directed arcs, whose interiors are completely paired; there remain
r unmatched closings. Equivalently, do ordinary linear stack pairing
and then match suffix-unmatched opens backwards to the earliest of
the prefix-unmatched closes. This description shows there are exactly
r unmatched closes, all arcs avoid any unmatched points in their
interiors, and each arc has odd slot span (its intervening points
are fully paired). All of this is equivariant under rotation.

Place these N positions on the first *seam block* P, starting just
before the vertex b(0); Q is the opposite seam block, starting just
before (a+1)(1). Number positions in either seam block 0,...,N−1.
Each ordinary cyclic pair (s,t) is drawn in the doubled circle as
an edge from P-position s to the first copy of position t following
it clockwise, and its antipode. If u_1<...<u_r are the unmatched
positions in P, add a final family of r edges joining
     P-position u_i to Q-position u_(r+1−i),  i=1,...,r.
The result is a half-turn-symmetric noncrossing perfect matching:
each ordinary arc lies between successive unmatched vertices,
and the added connections among unmatched vertices are nested.
Apply AST inverse to obtain A.

We prove exactly how that construction behaves under clockwise word
rotation. In standard labels, for a seam position u in P:
- if u<a+1, its vertex is top with numerical label b+u;
- if u≥a+1, its vertex is bottom with numerical label N+a+1−u.
The opposite in Q has complementary numerical label, summing to
N+1 with the P label, and opposite top/bottom type.
Let M_Q be the number of marked vertices in Q. By the inverse rule,
the number of left endpoints ≤a+1 minus the number of right endpoints
<b is a+1−M_Q: Q consists exactly of the bottom labels ≤a+1 and
the top labels <b. Therefore the ideal generated by A contains c
if and only if a+1−M_Q≥1, since the endpoints are paired in order.

**Marking claims.** Every added connection marks its P vertex.
Every ordinary edge across the seam blocks also marks its P vertex;
an ordinary antipodal pair internal to the blocks contributes one mark
to each block. Here is a check of both assertions. When both seam
positions are early (<a+1), the P vertex has label ≥b, larger than
the Q label ≤a+1 since r≥2. With one early and one late, the comparison
is within the same top/bottom type, and P's top label ≥b beats Q's
top label ≤b−1, or P's bottom label ≥a+2 beats Q's bottom label ≤a+1.
When both positions u,v are late, the P label (bottom) wins if
u+v≤N+2a+1, including a tie. For added edges use
u_i≤i−1+2a (there are only 2a paired positions) and i+j=r+1.
For an ordinary across-seam pair, the earlier endpoint index u must
precede the first unmatched position (the arc crosses the seam but
cannot contain any unmatched vertex). Thus u≤2a−1 and v≤N−1,
which suffices. These checks yield M_Q≤a; hence c is present in
all constructed ideals.

If rotation does not move an unmatched point through the seam,
the ordered unmatched list merely shifts, so all edges rotate and
c stays present. If an unmatched point crosses, it is the new
first position u_1=0. The ordinary edges still rotate, and all lie
inside the seam blocks now because no ordinary arc crosses an
unmatched vertex. But before replacing the old nested pairing, the
two formerly outermost endpoints across the cut now give internal
edges (u_1,u_2) in P and in Q. The remaining cross-block special
edges pair indices i,j≥3 with i+j=r+3; the bound
u_i+u_j≤r+1+4a=N+2a+1 shows these still mark P. In the two internal
special edges, the P mark is u_2: if its position is early its label
exceeds b, and otherwise its label is at least b by u_2≤2a+1,
with ties marking the bottom (u_2). Its mate in Q marks opposite
u_1, also in the tie case. Thus M_Q=a+1 and the ideal before
repair lacks c. Replacing the pairs by the specified nested pairing
has exactly the effect on marks of replacing (a+1)(1) by b(0).
The old left list lacks a+1, the old right list lacks b, and the
insertion ranks agree because a+1−M_Q=0. Hence exactly c is added
to the maximal antichain; the old roots cannot lie below c because
their endpoints occur on the same side of both insertion ranks.
This is forcing its entire downset into the ideal. This proves
equivariance.

Surjectivity of this equivariant construction is proved in Section 4.

## 3. Statistics over N rotations

Each ordinary pair has a fixed odd directed span d<N in the doubled
circle, and rotates with U. Over N rotations this pair and its
antipode yield N−1 top marks. If the opening is at standard top
position z∈[0,N−1] and z+d<N, the pair has one top mark (N−d cases).
Otherwise the top endpoint has numerical label z+1 and the paired
bottom endpoint label 2N−z−d, so both edges mark top in exactly
(d−1)/2 cases; in the rest they mark bottom (a tie marks bottom).
Every special P-position is marked, so special pairs contribute
exactly the number of unmatched positions among the a+1 top
positions of P. They give r(a+1) over one full rotation. Thus
              ∑|A| = a(N−1)+r(a+1).                      (2)

The root c is maximal precisely when position 0 of P is unmatched.
In that case all ordinary arcs lie within the seam blocks and
M_Q=a; b(0) is marked and (a+1)(1) unmarked, so endpoint ranks
align. If position 0 instead starts an ordinary arc, its partner
at distance at most 2a−1 has larger numerical label within P, so
b(0) is not marked. If position 0 ends an ordinary arc, at least
one ordinary pair crosses the seam, so M_Q<a; although the two
required endpoint labels occur, their ranks do not align:
the number of left endpoints strictly before a+1 minus right
endpoints strictly before b is a−M_Q>0. Hence ∑g(A)=r.

The parity of the ordinary top marks is the parity of the number
of ordinary internal top edges. At each rotation step this flips
if the vertex exchanged with its antipode at the top/bottom cut
is ordinary, by simple internal-edge counting. It does not flip
if that vertex is unmatched. The special top marks are unmatched
positions 0,...,a of P: their parity flips for an unmatched crossing
at the top/bottom cut, and also at an unmatched crossing through
the seam from position N−1 to 0. Thus the parity of all top marks,
which is f(A), flips at each step except through a seam crossing
at an unmatched point. At each such state position 0 is unmatched,
so c is maximal and f(A)=1. The gaps between such states are odd,
because the intervening paired positions are even in number.
The segment of length d starting at each such state therefore has
(d+1)/2 ones in the fixed-root indicator. It follows that
              ∑f(A) = (N+r)/2 = b.                        (3)

Substituting (2), (3), and ∑g=r in (1) gives total
[a(N−1)+r(a+1)+b]/2−r = ab over N steps. Shorter orbits are simply
traversed more than once. We finish by proving that the word model
covers *all* ideals, as needed for this calculation.

## 4. Surjectivity via rowmotion and a forced seam state

At a state with position 0 unmatched, there are exactly r
cross-block edges: all ordinary arcs are internal and precisely
the r special arcs cross. The special endpoints are therefore
recoverable, as are all ordinary arcs. More generally, recover
the word by advancing the matching by the proven rowmotion map
until it has c maximal. Every word reaches such a state because
a circular unmatched position must reach the seam within N
steps. At that common future state (if two words had produced
the same initial matching), both words recover identically:
the r cross-block P vertices are its unmatched closes; the P
internal edges supply their earlier opening and later closing.
Then invert word rotation. This proves injectivity, without
assuming any property of ideals outside the image. Number of
words is binom(N,a), equal to the number of trapezoid order
ideals by the known rectangle–trapezoid order polynomial
equality, reviewed in [Dao et al., §1](https://arxiv.org/abs/2002.04810).
The injective map is consequently onto. This completes the proof.
