# The 25-block directed-cycle construction resists any single extra type

Take two balanced levels of the directed 5-cycle, making 25 original
types. Add one new type, with arbitrary orientation or nonadjacency
to each original type. Give the original types equal weights with
combined mass 1−e, and the added type mass e. If the subgraphs
inside *all* cells have asymptotic induced directed P4 density ≤6/31,
then the whole construction has density ≤6/31, for every e∈[0,1].
This is a larger special construction, not an unrestricted upper
bound. Baseline: [Choi–Lidický–Pfender (2018)](https://arxiv.org/abs/1811.03747).

**Exact rooted count.** There are 51 rotationally inequivalent
assignments of the extra vertex's three possible adjacency states on
the five fine types inside a given top group, by cyclic symmetry.
These rotations can be made independently across the five top
groups. The exact C++ check scans the 51^5 combinations. It counts
a rooted P4 by taking three distinct original fine types, split
among top groups as (3), (2,1) or (1,1,1). The (3) contribution uses
only the state's internal type; (2,1) uses the internal type of the
repeated group and the histogram of the singleton group; (1,1,1)
uses only the three histograms. Precomputed tables count each case
by degree/edge tests on the four-vertex orientations. The maximum
is exactly 504 rooted copies. All 15 maximizers after quotienting
by the within-group rotations are the genuine leaf clones, with
any relation to the leaf they clone (that relation cannot occur
in a maximizing rooted path). This rules out the suggested
one-new-type route to a counterexample.

For the measure-level inequality let δ=6/31. A directed P4 cannot
meet a single cell twice and other cells at least once, since the
underlying path P4 has no nontrivial module. The old 25 blocks
on their own contribute at most δ(1−e)^4; their weighted outer
template has 3150 directed P4's on distinct types and, recursively,
their internal contribution is at most δ/25³ at total mass one.
The new cell contributes at most δe^4 internally, and mixed
copies at most 24(504/25³)e(1−e)^3. Since 504/25³<1/31, this is
bounded above by δ times (1−e)^4+4e(1−e)^3+e^4, which is ≤1
by the binomial theorem. No hypothesis about closeness of e to
zero is needed.

Reproduce with g++ -O3 -std=c++17 04m-directed-p4-invasion-exact.cpp
and run the resulting program. This verifies the rooted
count; the measure-level calculation above is exact. The open
case includes arbitrary unequal weights across the original 25
types or adding several new types at once.
