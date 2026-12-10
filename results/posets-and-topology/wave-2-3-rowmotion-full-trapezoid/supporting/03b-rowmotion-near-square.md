# Hopkins's trapezoid rowmotion conjecture for all adjacent side lengths

**Theorem (proof draft).** On every rowmotion orbit of T(n,n+1),
the mean number of maximal elements in an ideal is n(n+1)/(2n+1),
for every n≥1. This is a whole diagonal family, not a bound on n,
but it does not address b≥a+2. No priority claim is made.

Let N=2n+1. The coordinate model of the type A_(2n) root poset is
1≤u,v≤2n, u+v≥N, with coordinate order. The Dynkin involution
σ swaps u,v. The order on the orbit space is coordinate order on
its sorted representatives u≤v: comparison of some members of
two orbits implies comparison of their sorted pairs, by
monotonicity of the minimum and maximum. Conversely comparison
of sorted pairs suffices. The dual of this orbit space is the
usual coordinate model of T(n,n+1), via (i,j)↦(N−j,N−i).
(An alternative convention takes the dual coordinate model
directly; see [Defant–Hopkins–Poznanović–Propp, §3.6.3](https://escholarship.org/uc/item/53j5m46g).)

The antichains of the orbit space lift to the σ-invariant antichains
A in the root poset; maximal ideal elements and minimal complement
elements lift too, so rowmotion commutes with the lift.
Each nonfixed root comes paired and the fixed roots form a chain.
If f(A) counts fixed roots, f(A)∈{0,1} and f(A)≡|A| mod 2.
The size of the quotient antichain is (|A|+f(A))/2.
Duality does not change this orbit average: complement takes
rowmotion to inverse rowmotion on the dual, and the number of
maximal elements becomes the number of minimal complement
elements, i.e. the next ideal's maximal-element count.

[Armstrong–Stump–Thomas](https://arxiv.org/abs/1101.1277),
Theorem 1.2(ii) and (iii), give Pan^N=σ and mean |A|=n, respectively.
Their §3.1 bijection sends Pan to rotation by one slot in a
noncrossing perfect matching on a circle with 2N vertices
(Theorem 3.2 and Proposition 2.1). Thus a σ-invariant antichain
corresponds to a half-turn invariant matching. Such a matching
has a unique diameter: N is odd, so some edge is fixed by the
half-turn, and two diameters would cross. Under the N rotations
in an invariant orbit the diameter visits all N positions.
In particular the orbit has exactly N members.

## The fixed-root statistic from the diameter position

Use the nonnesting labels of AST §3.1: place
1(0),...,N(0),N(1),...,1(1) consecutively around the circle.
Call the vertices with superscript 0 the top semicircle.
The inverse bijection marks the larger numerical label from
each matching edge (a tie marks the superscript-1 vertex).
There is precisely one positive root per marked top vertex.
Write s for the position of the top endpoint of the diameter
on that semicircle, numbered 0,...,N−1. Let k be the number of
edges entirely inside the top semicircle.

An internal top edge contributes one mark in the top, and its
half-turn mate is entirely in the bottom. For each half-turn pair
of nondiameter crossing edges, the number of top marks is even:
the half-turn switches halves and reverses the numerical order,
so that either both tops or neither top are marked (also true
for equal labels, when both marks are on the bottom). The
diameter alone contributes a top mark exactly when its top
label s+1 is greater than its bottom label N−s, i.e. s>n.
Thus
  f(A) ≡ k + 1_{s>n} (mod 2).

At s=0 all N−1 other top vertices are matched within that half
since their edges cannot cross the diameter, so k=n. On rotating
one slot so that s increases from 0 to N−1, exactly one vertex
leaves the top semicircle and its antipode enters. Before the
wrap neither is a diameter endpoint. If the leaving vertex
was matched inside the semicircle one internal edge is lost
and none gained, and if it was matched outside, the converse
holds by symmetry. Thus the parity of k flips every time,
giving k≡n+s mod 2. There are exactly n ones among the N values
of (n+s+1_{s>n}) mod 2: the values alternate separately on
0≤s≤n and n+1≤s≤2n, with both boundary values at s=n,n+1
equal to zero.

Consequently the mean of f(A) is n/N, and the mean of the
quotient antichain size is (n+n/N)/2=n(n+1)/(2n+1), as claimed.
