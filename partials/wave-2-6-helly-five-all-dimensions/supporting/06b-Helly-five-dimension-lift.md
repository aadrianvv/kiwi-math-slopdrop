# A dimension lift for seven points, and why it fails for five

> **Verification campaign (2026-12) note:** superseded and not used by the proof. The
> main [`PROOF.md`](../PROOF.md) carries out the repair requested at the end of this file:
> it replaces the unimodular cubes by two lattice-empty 16-vertex subpolytopes of P with
> no common vertex of P, which gives exactly five nonvertex points in every d ≥ 5.

The argument below gives a valid 2^(d+1)+3 lower bound for g_d(7) for d≥5. It does not lift the five-point theorem: two old vertices become nonvertices.

## Two cubes inside the 4D witness

Use the same H (sum coordinates 1), P and notation as 06. For each of the
following path orders pi, take the cube with base e_{pi[0]} and the four
root-lattice edge vectors e_{pi[j+1]}−e_{pi[j]}, j=0,...,3:

  Q+ order (0,1,2,3,4);
  Q− order (1,0,3,4,2).

The edge vectors of a spanning tree give an integer basis of the
sum-zero lattice: this follows by successively removing a leaf and
using the incident edge to cancel its coordinate. Thus these are
unimodular cubes; each has precisely 16 lattice points, all vertices.
For a path order, these consist of the five e_i, ten G-vectors with
negative coordinate the middle vertex of its three indices in the order,
and one ±1 vector with negatives on the second and fourth indices.
Indeed the binary pattern of choices along the edges gives coordinates
equal to successive differences of the chosen bits, with a starting
1 and ending 0. Its nonzero signs alternate starting and ending at +1.
The only five-sign case has negative positions two and four. The
negative pairs above are {1,3} and {0,4}; they are disjoint.

06 used {0,1} and {2,3} for its two ±1 vectors. Use {1,3} and {0,4}
instead in P for this lift; the proof in 06 works for any disjoint pairs.
Then Q+,Q− lie in P, and exactly two vertices of P lie in both cubes:
the G-vectors for the triples {0,3,4} and {1,3,4}, in both cases negative
at coordinate 3. This follows by comparing the order middles of each
of the ten triples; the cubes share the five e_i, but those are not
vertices of P.

## Attach cubes in opposite orthants

Put r=d−4≥1 and let L be the convex hull of P×{0}, Q+×[0,1]^r,
and Q−×[−1,0]^r. Its lattice layers have last coordinates z only in
{0,1}^r∪{−1,0}^r: any convex combination giving z_i=1 must use only
points with z_i=1, and those cannot have a negative last coordinate.
Similarly for z_i=−1. For z≠0 the entire corresponding section is exactly
Q+ or Q−, by the same extremal-coordinate argument. In the zero layer
it is P since both cubes are contained in P.

Every nonzero z in those orthants is an exposed vertex of the projection
of L: after switching signs if necessary, give the positive coordinates
weight 1 and the zero coordinates weight −1/(2r), which exposes z on
the positive cube and beats the negative cube. Therefore all 16 lattice
points over each such z are vertices. If x is a vertex of P, a convex
representation of (x,0) can involve only points projecting to x in H.
Thus it is a vertex unless x belongs to both Q+ and Q−, in which case
it is a midpoint of two points with opposite nonzero last coordinates.
All five original e_i stay nonvertices. This appears to yield seven
nonvertices, not five, because of the two shared G-vectors.

## Repair needed

The preceding construction as written yields **seven**, not five,
nonvertex lattice points. The resulting valid bound is
`g_d(7)≥35+16·2(2^r−1)=2^(d+1)+3`, not a five-point bound.
The proposed lift of the five-point theorem is therefore a failed route. A repair must use cubes with disjoint old P-vertices
or redesign the zero layer to subtract the original nonvertices or
shared G-vectors without losing enough exterior vertices.
The exact search in 06-find-width-lift.py found two common old vertices
to be the minimum for the tested root-edge cubes. Thus simple product
lifting does not settle higher dimensions. The dimension-four result
in 06 is unaffected.
