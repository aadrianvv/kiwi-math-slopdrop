# Wave 32.6: exact PSD zero forcing for Steiner triple systems

Replay: `bash formalization/replays/check-wave32-6-steiner-psd.sh`.

`TripleSystem.psd_exact` answers Deaett–Hall Question 5.1: every
Steiner triple system on v ≥ 3 points has PSD zero forcing number v−2
for its point–block incidence graph. The definition of white-component
reachability is proved equivalent to Mathlib's reachability on the
graph induced by the white vertices.

The lower bound uses the verified W32.6 monotone component choice
(haven), including the exceptional three-survivor case and the
exclusion of four isolated survivors. Instead of routing through a
treewidth inequality, the Lean proof proves a direct invariant:
maintain a cut of the initial size protecting an all-white haven
component. If a legal PSD move hits that component, replace its forcer
in the cut by its target. The one-neighbour rule prevents the
newly restored forcer from connecting the next protected component
back to the blue set. Some white vertex therefore always remains.

The upper bound checks the all-but-two-points start for every system:
force the common block, use pair uniqueness in the remaining
components, and finish the two point vertices. No external graph
theorem or finite search is used.

## Treewidth companion

`TripleSystem.treewidth_exact` checks that the same graph also has
finite treewidth exactly v−2. The definition uses actual Mathlib trees,
bags covering vertices and edges, and connected support for each
vertex. The lower bound orients each decomposition edge toward its
adhesion's haven component; opposite directions are impossible, and a
sink follows by counting the edges of a finite tree. The upper bound
builds the decomposition explicitly with three core bags and a leaf
bag for each block. Bag sizes, graph-edge coverage, and connected
support are all checked. This proof does not assume a treewidth versus
zero-forcing inequality.

The neighbouring minimum-rank questions are not formalized. No ranking
or badge changes.
