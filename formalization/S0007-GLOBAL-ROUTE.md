# S0007 global shape: finite proof route, not a verified endpoint

Ten local Lean files have strict passes: ElectricalNetwork, EdgeUpdate,
KemenyWalk, ShortEdges, NetworkBounds, BridgeResistance, BridgeSeries,
ExtraAttachment, SpanningSwitch, ComponentResistances. No badge: the
arbitrary-maximizer theorem does not follow from these alone.

## Eliminate the quotient path-lifting layer

For threshold h≥1, cluster heavy vertices by intersection of their closed
neighborhoods as in the manuscript. The disjoint unions C have total size s,
number k≤s/h, and sum of the intrinsic graph diameters ≤4s/h by the alternating
disjoint closed-neighborhood argument. In each cluster choose a BFS spanning
tree rooted inside it: each nonroot vertex chooses one adjacent vertex
of distance-to-root one smaller. Distances to root are preserved; the
resulting tree has diameter ≤2 diam(C). The cluster trees' union is a forest.
Extend it to a spanning tree T of the original connected G; mathlib offers
Connected.exists_isTree_le_of_le_of_isAcyclic. Each cluster tree is then
a convex subtree of T. There are exactly t=n−s+k−1 other tree edges.
Deleting any of these external edges keeps every cluster on one side.

R_G(i,j)≤dist_G(i,j)≤dist_T(i,j). For heavy i,j, summing over external edges
of T that separate i,j counts every edge of the T-path except intra-cluster
segments. The sum of lengths of those segments is at most 8s/h, including
the two endpoint clusters: convex subtrees cannot be revisited. For each
external edge e put u_e = W_L W_R/M using the heavy masses of its two
sides and total graph degree M. Since light degree mass is at most n h and
all pair resistances < n, the random-target identity now yields

    K ≤ Σ_e u_e + E,   E=n²h+4n³/h.

(The original quotient construction gives 2 rather than 4 in the second
term; this constant does not affect the result.) If a,b are the total sizes
of clusters on the two sides, W_L≤a², W_R≤b², a+b=s, so u_e≤B=s²/8.
Therefore K≤(n−s)s²/8+n²h+33n³/(8h). No quotient graph lift required.
Existing ShapeComparisons and new TreeCuts draft handle the independent
cross-mass algebra. Forest assembly and heavy cluster construction are not
yet in Lean.

## Replace slack/compactness by finite quantitative estimates

Suppose K≥n³/54−L; the balanced barbell gives L=O(n²) for maximizers.
Set Δ=L+n²h+33n³/(8h). Exact identity:

    n³/54−(n−s)s²/8 = (3s−2n)²(3s+n)/216.

Thus |s−2n/3| ≤ sqrt(24Δ/n). Also tB−K≤L+n³/(8h), since k≤s/h.
As K≤Σu_e+E, the sum of all individual nonnegative deficits B−u_e is
at most Δ. At a best edge u, with t>0, g=B−u≤Δ/t.
For a+b=s the second exact identity is

    B − a²b²/(a²+b²) = (a−b)²(a²+4ab+b²)/(8(a²+b²)).

Consequently |a−b|≤sqrt(8g). Further, the monotone function f(x,y)=xy/(x+y)
has defect f(A,y)−f(x,y)=y²(A−x)/((A+y)(x+y)). Since W_L,W_R≥u, if u>0 then

    a²−W_L ≤ g(1+n²/u)²,    b²−W_R ≤ g(1+n²/u)².

Other-than-largest cluster size X_L on the left satisfies W_L≤a(a−X_L),
and similarly on the right, so X_L≤(a²−W_L)/a. Put X=X_L+X_R;
the other clusters have combined heavy mass ≤X². The two large clusters
miss no more than (a²−W_L+X_L²)/2 and (b²−W_R+X_R²)/2 edges respectively.

Let D be the graph distance between the two large vertex sets. Their
internal graph diameters have sum ≤4s/h. The discarded vertices now
have degree mass at most nh+X² (light + small clusters' heavy vertices).
Splitting the random-target sum across its surviving two clusters gives

    K ≤ D B + E',   E' = n²h+nX²+2n³/h.
    t−D ≤ (L+n³/(8h)+E')/B.

The count r of vertices outside those two clusters and a shortest joining
path therefore satisfies r≤X+2+(L+n³/(8h)+E')/B. With h comparable to
sqrt(n) for a maximizer: Δ=O(n^{5/2}), s=2n/3+O(n^{3/4}), and t≍n.
Then u≍n², g=O(n^{3/2}), both cluster-size imbalances are O(n^{3/4}),
a²−W_L and b²−W_R are O(n^{3/2}), X=O(sqrt(n)), E'=O(n^{5/2}),
r=O(sqrt(n)). This is enough for the subsequent strict inequalities.
These rates are derived on paper; no novel global solve or Lean badge
is asserted.

## Two exceptional layers per omitted vertex, no components

For any shortest walk p from C1 to C2, set ell(v)=min(D,dist(C1,v)).
On adjacent vertices ell differs by at most 1; ell=0 on C1, ell=D
on C2, and ell(p_i)=i by the prefix/suffix shortest-path inequality. Every
interior level is the single corridor vertex unless some exceptional vertex
lies there. For 1≤k<D−1, if neither level k nor k+1 contains an exceptional
vertex, the unique edge crossing the cut {ell≤k} is p_k p_{k+1}.
At most 2r indices are spoiled. Hence R_G(s,t)≥max(0,D−2−2r) for
every s∈C1,t∈C2 by the kernel-checked separated_by_many_edges. No
component decomposition/attachment-span argument. This is drafted in
LayerBridges.lean, not yet replayed.

## Other draft state
EmbeddedMass: arbitrary nonspanning graph-core upper comparison passed the
kernel with standard axioms, first strict run rejected two unused-variable
lint warnings. Those unnecessary variables were removed but strict replay
not yet completed; no compiled credit. BridgeInsertion, GraphRealization,
CorridorCertificate, CorridorGeometry, TreeCuts, LayerBridges are drafts;
do not include them among strict passes until replayed. Compiler is reserved
for the higher-priority #27 until the orchestrator reopens capacity.
