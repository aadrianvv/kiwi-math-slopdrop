# Trapezoid rowmotion for all T(a,a+2): proof draft

For every a≥1, the average maximal-antichain size on each rowmotion orbit
of T(a,a+2) is a(a+2)/(2a+2). The proof is at discrete height one.
Together with 03b it handles side gaps one and two, not gaps ≥3.
No priority claim. Sources: [Hopkins, Conj. 4.9](https://arxiv.org/abs/1902.07301);
[Armstrong–Stump–Thomas (AST), §3.1, Prop. 3.3](https://arxiv.org/abs/1101.1277).

## Folded roots and a seam

Put k=a+1, N=2k. A positive root of type A_(N−1) is an interval
(i,j), 1≤i<j≤N, ordered by inclusion. In the coordinate model
(u,v)=(N−i,j−1) it is the region u+v≥N on [N−1]^2. Reversal
σ swaps coordinates. Remove the single simple root c=(k,k+1).
Sorted representatives in the quotient of the remaining filter
are exactly u≤v, u+v≥N, v≥k+1. Reflection (i,j)↦(N−j,N−i)
identifies their dual with the coordinate trapezoid T(k−1,k+1).
The quotient lifts to σ-invariant ideals of the filter; adjoining
c embeds these as σ-invariant ideals of the full root poset
containing c. Maximal antichains of the full ideals will be called A.

The rowmotion update on these embedded ideals is full rowmotion,
then force c to be present if it is absent. This follows by the
top-to-bottom toggle order: c is minimal so its toggle can be
last, and the other toggles are exactly those for the filter
while c is present. If full rowmotion drops c, forcing it back
adds c to the new maximal antichain, since that ideal has no
root above c. Thus if f(A) counts fixed roots (zero or one,
because they form a chain), the quotient filter statistic is
 (|A|+f(A))/2 − 1_{c∈A}.
Duality preserves its average as in 03b.

AST encodes the σ-invariant antichains by half-turn-symmetric
noncrossing perfect matchings on 2N positions; full rowmotion is
one clockwise slot of rotation. The label order around the
circle is 1(0),...,N(0),N(1),...,1(1). Since N is even, there
are no diameters: at most one could occur, but the number of
edges fixed by the half-turn must be even. In each antipodal
edge pair orient both edges along their shorter clockwise arcs,
writing '(' at the initial endpoint and ')' at the terminal
one. The orientations repeat after N positions. Read one
N-letter period W starting at the seam just before (k+1)(0);
its opposite seam is just before k(1). A short arc can contain
only internally paired vertices (*noncrossing*), and the
noncrossing nesting uniquely matches the circular parentheses:
an opening takes its first closing at equal height along the
clockwise arc. Conversely a balanced N-letter word gives this
matching by circular cancellation of adjacent '()': each
opening matches within N−1 steps and its mate is unique.
AST Prop. 3.3 says that the ideal contains c iff the two
semicircular blocks from seam to seam are not internally
matched. Equivalently W is not a Dyck word (linear balanced word
whose prefix heights are all nonnegative).

## Repair and a rotation model with two unmatched closes

If a rotation produces a Dyck word D, take the first opening
of D and its partner, as well as their opposites. Switch these
two edges to the other noncrossing pairing of their endpoints.
Concretely, at seam-relative positions 0 and r in the first
block, the old pairs (0,r),(N,N+r) become (r,N),(N+r,0).
In parenthesis notation, flip the first opening and its partner.
This is forcing c into the ideal: the first block starts at
(k+1)(0), whose old partner is marked in the inverse AST map,
and the other starts at k(1), which is marked in its old pair.
After the switch the old partner of (k+1)(0) is still marked
and the mark k(1) moves to (k+1)(0); all others are unchanged.
The inverse AST map therefore adds just the root (k,k+1)
(inserting the consecutive endpoints at the same rank in the
two ordered endpoint lists). No other root is altered.

For a non-Dyck W, pair parentheses in linear order by the usual
stack. Unmatched closes precede unmatched opens. Change the
first unmatched opening to a close, producing U with k−1 opens
and k+1 closes. Inversion changes the last unmatched close of
U back to an opening, since no other linear pairs are affected.
This map conjugates rotation-with-repair to right rotation on U.
To verify, move the last W letter to the front. If it is a
closing, it was paired, and opening that pair frees an opening
after all earlier unmatched openings; the first unmatched
opening is unchanged. If it is an opening, it pairs with the
first unmatched close after the move. When there were at least
two unmatched opens, the one changed by the map is unchanged.
When there was exactly one, the result is Dyck. In the repaired
word the first unmatched opening is the former partner of the
first letter of that Dyck word; changing it to a close cancels
that half of the repair. This is precisely the rotation of U.

Pair U circularly by matching each opening to its first
equal-height closing. Equivalently, start from linear stack
pairs and match suffix-unmatched opens to the earliest of
the prefix-unmatched closes (from the last open backwards).
Exactly two closes remain unmatched, the last two unmatched
closes in the linear list. These two positions are invariant
as marked positions under whole-word rotation, and the two
clockwise distances between them are odd: the letters strictly
between consecutive unmatched positions match internally.
The balanced W recovered from U has all these cyclic pairs,
and one extra pair, connecting the later unmatched close
(new opening) to the earlier one across the seam. Indeed the
new opening does not cancel any original pair: the earlier
linear-unmatched closes continue to service the previous
suffix-unmatched opens in the same order. Lift each cyclic
pair to an antipodal pair of edges on 2N positions.

## Counts over N steps

Work over N rotations of U, even if its true orbit is shorter.
Each of its k−1 original cyclic edges has fixed directed span
d with d odd (the interior is fully paired). Across N slots
it and its antipode yield N−1 markings in the semicircle
1(0),...,N(0) under the inverse AST map. To see the count,
place its opening at position z∈[0,N−1] of that semicircle
with standard 0-based circle positions. If z+d<N, the top
edge is internal and has one mark there (N−d cases).
Otherwise the top endpoint has numerical label z+1 and the
paired bottom endpoint has numerical label 2N−z−d, so the
top is marked iff 2z>2N−d−1; a tie marks the bottom. Exactly
(d−1)/2 of these d positions yield two top marks from the
antipodal pair, and the others give zero. This proves the
N−1 count. Each top mark corresponds to one root of A.

For the extra pair, if the unmatched positions are u<v
in seam coordinates [0,N−1], the edges join v to u+N and
its antipode. Its top-mark contribution is
1_{u<k}+1_{v<k}: if both are <k, the top endpoint of v's edge
has a larger label than its bottom endpoint, and the antipodal
edge also marks the top; if both are ≥k neither top is marked;
if they straddle k the two edges lie in opposite semicircles.
This also follows by adding k to convert seam coordinates to
the standard label positions. Over N rotations this totals N.
Hence ∑|A|=(k−1)(N−1)+N.

The indicator 1_{c∈A} equals one precisely on repair states:
deleting c from such an antichain removes c from the ideal
(since c is maximal there) and gives an internally matched
seam; the switching rule is invertible. In U these states are
exactly when the seam starts at one of its two cyclic unmatched
closes. In one direction this follows from the rotation rule:
when the rotated word starts at a cyclic unmatched close,
before rotation it was the last linear unmatched close and
there were no suffix-unmatched opens (otherwise that last
letter could not be cyclic unmatched in the original window).
Thus the inverse balanced word had exactly one unmatched open
at the end and rotation triggered repair. Conversely a repair
changes that last unmatched open to a cyclic unmatched close
in U, by the stack description above. Thus ∑1_{c∈A}=2.

Finally f(A)≡|A| modulo 2. In a plain rotation (no repair),
the parity of |A| flips: each pair of antipodal crossing edges
contributes an even number of top marks, each pair of internal
edges contributes one, and the number of internal top edges
changes by ±1 as a boundary vertex is exchanged for its
opposite, as in 03b (there is no diameter). At both repair
states f(A)=1 because c is fixed. The gaps between repair
states are odd, so in each segment of length d starting at a
repair, f alternates 1,0,...,1 and has (d+1)/2 ones.
Therefore ∑f(A)=(N+2)/2=k+1.

The quotient statistic over N steps thus sums to
 [(k−1)(N−1)+N+(k+1)]/2−2 = k²−1.
Its average is (k²−1)/(2k)=a(a+2)/(2a+2), as claimed.
