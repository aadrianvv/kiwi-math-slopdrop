# The five-point quantitative lattice Helly number in dimension three is 18

Write g_d(5) for the largest number of vertices of a lattice polytope in
ℝ^d with exactly five nonvertex lattice points. Then g_3(5)=18, so by
Averkov et al.'s recurrence c(ℤ³,5)=max(c(ℤ³,4)−1,g_3(5))=18.
The inputs c(ℤ³,4)=16 and the recurrence are Theorems 5 and 2 in
https://arxiv.org/abs/1602.07839. This is separate from the dimension-four
value 37 established in 06.

## Upper bound

Use the notation of 06: X is the set of five nonvertex lattice points,
h its number of parity classes, Q=conv(X), and V_r comprises the vertices
in each parity r. Every same-parity pair of points in P has a lattice
midpoint; when the points are distinct their midpoint is in X. The
five-point parity facts proved in 06 imply that no class has more than
four vertices, a size-four class requires X to be the four vertices
and center of a parallelogram and h≤3, and a class of size three requires
a noncollinear midpoint triple in X. In dimension three there are eight
classes, so the baseline (two vertices per class) is 16.

**Explicit check for $`h \le 2`$.** For any three vertices in the same parity class, the XOR of their three midpoint parity signatures equals the vertices' own parity. When $`X`$ occupies at most two parity classes ($`h \le 2`$), that XOR must equal one of those two signatures, so at most two parity classes can contain three vertices. Moreover, a four-vertex class forces $`X`$ to consist of the four side midpoints and center of a parallelogram, which necessarily uses **three** parity classes: if the center and an adjacent pair of side midpoints did not have pairwise distinct parities, an additional lattice midpoint would belong to $`X`$, contradicting $`|X|=5`$. Hence when $`h \le 2`$, no class has size four and at most two classes have size three (surplus at most $`2`$, giving at most $`16 + 2 = 18`$ vertices in $`\mathbb{R}^3`$ and at most $`2^{d+1}+2 \le 2^{d+1}+5`$ in general).

**If $`h \le 3`$, $`X`$ is planar with at most four convex vertices.** If X contains
three same-parity points they must be collinear: otherwise their three
distinct edge midpoints would give six points of X. A lattice line
containing three same-parity points contains at least five lattice points
in their span; all are in X by lattice convexity. Then X is collinear.
The remaining possibility when h≤3 is parity multiplicities 2,2,1.
The midpoint of a repeated pair has a different parity: if it had the
same parity, the two additional midpoints on either side would give
five collinear points. Thus each midpoint belongs to the other pair
or is the singleton. If the two midpoints both equal the singleton,
the pairs define two intersecting lines, so are planar. Otherwise
rename so a repeated pair a,b has its midpoint d in the other pair d,e.
If (d+e)/2 is a or b, all four a,b,d,e are collinear, so with the
singleton X is planar. If (d+e)/2 is the singleton, X is in the plane
of a,b,e (or a line). These cases have at most four convex vertices
because one of the five points is a midpoint. For a planar Q,
Lemma 9 of Averkov et al. bounds vertex count by
2(8−4)+4(4−2)=16. For collinear Q it gives at most 14.

**If h=4**, write X={a,b,c,d,e} with same-parity a,b, their midpoint c,
and three distinct new parities for c,d,e. The points d,e are off the
line of a,b, since a lattice line has only two parities. If X is planar,
Q has at most four convex vertices and we have the same bound as above.
Otherwise a,b,c is the unique dependent subset of size three and the
unique affine dependence on X is supported there. In particular there
is no parallelogram.

The parity class of a,b contains at most one vertex. An on-line vertex
would lie outside [a,b] and its midpoint with the closer endpoint would
be a new point of X on that line, impossible. An off-line vertex has
its distinct midpoints with a,b in {d,e}, and their order is forced by
the vector (b−a)/2, determining at most one vertex. The classes of d
and e also have at most one vertex each. Indeed two vertices u,v
congruent to w∈{d,e} would either make a parallelogram with the three
pairwise midpoints of u,v,w and w (if noncollinear), or give three
distinct collinear points in X along a line through w. Both are
impossible: the only dependent triple is a,b,c, and w is off its line.
Similarly if the class of c contained three vertices, every pair would
have to be collinear with c (a noncollinear pair yields a parallelogram).
This would put the three vertices on a line, impossible. Thus the
four classes represented by X have total capacity 1+2+1+1. The other
four classes have at most three each because size four is impossible
when h=4. This yields at most 17.

**If h=5**, X has no collinear triple: lattice convexity would give
three consecutive points of the line and a repeated parity. In the
absence of a parallelogram, as in 06 each of the five parities of X
admits at most one vertex, so the total is at most 5+3·3=14. If
there is a parallelogram, the four participating points are unique:
any two zero-XOR four-subsets of X would force two omitted parities
to agree. For one of its points w, any pair of vertices of parity w
must have its midpoint at the point opposite w in the unique
parallelogram. Thus those four classes have at most two vertices each,
and the fifth class at most one. Since no class can have size four
when h=5, the total is at most 4·2+1+3·3=18.

## Matching lattice construction

Take the convex hull of the following 18 points:

```text
(-1,-1,1) (-1,0,0) (-1,0,1) (-1,1,0)
(0,-1,0)  (0,-1,1) (0,0,-1) (0,1,-1) (0,1,1) (0,2,0)
(1,-1,0)  (1,0,-1) (1,0,1)  (1,1,-1) (1,1,1) (1,2,0)
(2,0,0)   (2,1,0)
```

The five nonvertex lattice points are precisely (0,0,0), (1,0,0),
(0,1,0), (1,1,0), (0,0,1). The accompanying short certificate ([`../checks/06h-Helly-five-dimension-three-replay.py`](../checks/06h-Helly-five-dimension-three-replay.py)) computes
all supporting facet planes from triples of the 18 integer generators,
enumerates the 48 integer points of the bounding box using exact
integer inequalities, and checks that every generator is exposed.
This is a finite **lower-bound** certificate only; the general **upper
bound** is the argument above, not a bounded-box extrapolation.
