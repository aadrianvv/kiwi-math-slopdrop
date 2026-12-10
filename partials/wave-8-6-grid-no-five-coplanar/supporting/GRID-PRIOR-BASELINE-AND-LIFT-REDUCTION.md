# Prior random lower bound and a modular lifting reduction for Green 74

**Scope.** Status of the original all-dimensional no-five-coplanar problem.
The construction in dimension four still proves its sharp order. This note
does not claim a new best lower bound in dimension five or higher.

## Published baseline missed by the launch note

Ghosal, Goenka and Keevash, [On Subsets of Lattice Cubes Avoiding Affine and Spherical Degeneracies](https://link.springer.com/article/10.1007/s00454-026-00853-7), July 2026, Theorem 1.1 and Proposition 1.8 apply directly with k=2, r=5, d>=5. In that range the number of ordered coplanar quintuples is O_d(N^(3d)); random deletion gives Omega_d(N^(d/2)). This is already stronger than our product exponent in some dimensions and should be the general-dimensional baseline, not an advance credited to this project. In d=4 their general result gives Omega(N^2/(log N)^(1/4)); the saved quartic construction removes that loss, matching the fiber bound in order. For d=3 the elementary modular moment curve and parallel-plane upper bound already give Theta(N). Green also explicitly asks about N^(d-100), which the N^(d/2) baseline does not provide in arbitrary dimension.

The same exponent d/2 for simultaneous no-three-collinear and
no-five-coplanar follows immediately from their Proposition 1.8:
the three-point collinear count for d>=5 is O_d(N^(2d)).
Sample each point with probability c N^(-d/2) for small c>0. The expected
number of chosen points minus the numbers of forbidden triples and
quintuples is Omega_d(N^(d/2)), so delete one point per remaining edge.
This observation is a direct consequence of prior counts, not a novelty claim.

## What an anisotropic pencil can still do for integer lifts

Use the nonsplit pencil in dimension five from GRID-TWO-QUADRIC-BARRIER.md.
Its finite-field projective zero locus X is partitioned into lines. In
fact these are ALL projective lines contained in X: restricting both
quadrics to a rational projective plane gives two independent quadrics
(as every pencil member is nonsplit and has no totally isotropic vector
3-space). If a plane contained two distinct lines from X, both restrictions
would be proportional to their product. Therefore no two X-lines are
coplanar. If another X-line met a partition line it would be coplanar with
it; since the partition covers X, there are no other lines.

On any rational plane the restrictions are either coprime (at most four
points by Bezout) or share exactly one rational line, with at most one
additional point from the two residual lines. The common line is rational
by uniqueness and Galois invariance. Consequently **a real coplanar
quintuple in an integer lift injective mod p must include four points from
one of the designated modular line fibers**. In the case that all five
residues span only a line, the whole line is in X because both quadrics
have more than two zeros along it.

Take P to be their affine span if it has rank two, or any rational plane containing their span otherwise. Set D=dir(P) intersect Z^5.
This is a primitive rank-two lattice, and D/pD injects into F_p^5:
if w in D has every coordinate divisible by p then w/p is integral and
in dir(P), so w/p is in D. After translating by one of the four witnesses,
their difference vectors reduce into one line in D/pD. Hence they lie
within an index-p sublattice of D (since their nonzero residues span that
line). If they already span P over the reals, every integral
parallelogram formed from those differences has area at least
p times the covolume of D. If one fifth point lies outside the modular line
then the full five-point difference module has rank two modulo p; it is
not subject to that same index-p condition.

This is why the finite-field barrier does not immediately transfer to the
integer problem: integer lift can turn modular lines into high-rank sets.
It also limits which real rank-two events an integer-lift method would
need to rule out. No estimate controlling those remaining four-plus-one
events at a density improving the published baseline is proved.
