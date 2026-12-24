> **ID:** `Wave 57.6` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** Self-posed research target
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/inverse-gray-sequence-graph-replay.py`](checks/inverse-gray-sequence-graph-replay.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-57-6.md)

---

# Every inverse-Gray sequence graph is planar, with treewidth at most three

Korssjoen–Li–Steinerberger–Tripathi–Zhang study the sequence graph of the inverse binary-reflected Gray permutation in [*Finding structure in sequences of real numbers via graph theory: a problem list*, §2.12](https://arxiv.org/abs/2012.04625). The paper shows its visual structure but does not state this exact planarity or width question. **Classified as a self-posed exact structural result**, not as a solution of a previously stated numerical conjecture. The result holds for every prefix, not just powers of two.

Let I(j) be the inverse of `g(j)=j XOR floor(j/2)` on the nonnegative integers. On vertices 0 through N−1, join consecutive terms in chronological order and in increasing order of I(j), and close both paths to cycles. Suppress loops and parallel edges for treewidth. The graph is planar, with exact treewidth `min(N−1,3)` for N≥1. Parallel edges, if retained as in the source, can use adjacent parallel tracks and do not affect either result.

## Recursive gluing of the two open paths

Let H_N contain both paths but not their closing edges. Its ports, in order of names, are chronological first 0, last in I-value order p_N, and chronological last N−1. For N>1 choose the largest L<N that is a power of two and let R=N−L. Write ports of the left copy H_L as a,b,c and ports of the right translated copy H_R as d,e,f.

The reflected Gray recurrence says

```math
I(L+j)=2L-1-I(j) \quad (0 \le j<L),
```

while values in the left copy are all less than L. (This is standard: $`I`$ is XOR-linear, $`I(m\oplus n)=I(m)\oplus I(n)`$ (OEIS [A006068](https://oeis.org/A006068)), and $`I(L)=2L-1`$, so $`I(L+j)=(2L-1)\oplus I(j)=2L-1-I(j)`$ for $`I(j)<L`$.) This follows, for example, by taking the cumulative XOR parities of the binary digits: adding the leading bit complements each lower inverse-Gray bit and places a one in the leading position. Restriction to j<R preserves the reversal of lower-value order. Chronological order joins c to d, and value order joins b to e; the right-value path then runs in its reversed direction, ending at d. Thus the open graph is exactly the union of the two copies with bridges cd and be. Its new ports are a,d,f.

## A planar width-three completion

Use a planar host with a distinguished triangular face for the ports. For N=1 use a triangle whose three vertices will later be identified with the single actual vertex. At an inductive step make a K4 on a,d,e,f with outer face adf. Insert b inside face ade joined to its three corners, then insert c inside face adb joined to its three corners. This plane graph contains the bridge edges cd and be, the outer triangle adf, and disjoint facial triangles abc and def for the two child hosts; the triangles have disjoint vertex sets. Glue each child into its corresponding face by matching all three ports (reflect its drawing if needed). The result remains planar and retains outer triangle adf.

Every central graph has a width-three tree decomposition with bags `{a,d,e,f}`, `{a,d,e,b}`, `{a,d,b,c}` in a path. Attach the left child's distinguished bag containing a,b,c to the last central bag, and the right child's distinguished bag containing d,e,f to the first. The inductive tree-decomposition conditions follow: all central and child edges are covered, and the attached subtrees for a shared vertex meet at a bag containing that vertex. The first central bag furnishes the next distinguished bag. The singleton host has one bag.

The actual graph is a minor of this host: delete the added fill edges other than the two top closing edges ad and af and the singleton triangles, then contract each singleton triangle. At each join the two retained bridge endpoints project to exactly the required actual ports. Triangles that collapse to repeat ports cause no problem; loops and parallel copies may be dropped. This proves planarity and the width-three bound.

## Lower bound

H_9 has a K4 minor with branch sets `{0,1,2,3,4,8}, {5}, {6}, {7}`. H_9 is a minor of every later H_N: delete the chronological tail, then restrict the value path by contracting the pieces between consecutive retained vertices and deleting any leftover tail. One can first keep the two kinds of edges as colored copies, so deleting chronological edges does not delete the value-path copies. Thus every full graph with N≥9 has width at least three. At N=4,5,6,7,8 the K4 branch sets are respectively

```math
\begin{aligned} &\{0\},\{1\},\{2\},\{3\}\\ &\{0,1\},\{2\},\{3\},\{4\}\\ &\{0,1\},\{2,3\},\{4\},\{5\}\\ &\{0,1\},\{2,3\},\{4,5\},\{6\}\\ &\{0,1,2,3,4\},\{5\},\{6\},\{7\}. \end{aligned}
```

At N≤3 the underlying simple graph is K_N.

## Prior work and what is new

The graph is the 4-regular "sequence graph" of Korssjoen, Li, Steinerberger, Tripathi and Zhang (arXiv:2012.04625, §1.2), applied to the inverse Gray sequence A006068 that they draw in §2.12 (Figure 12) without stating a conjecture about it. Chowdhury, Clement and Horwitz ([arXiv:2511.00311](https://arxiv.org/abs/2511.00311)) embed the sequence graphs of Kronecker sequences in the torus and of the van der Corput sequence in the Chamanara surface; they do not treat the Gray sequence. The recurrence $`I(L+j)=2L-1-I(j)`$ is standard. No earlier statement of planarity or of the treewidth of the inverse-Gray sequence graph was found (searches in the review report). New here: planarity of every prefix graph and its exact treewidth $`\min(N-1,3)`$.

## Reproducibility

The planarity and the upper bound are proved by the facial gluing argument; the six $`K_4`$ branch-set certificates for the lower bound are small finite checks (hand-checkable) that the script also verifies. Run `python3 checks/inverse-gray-sequence-graph-replay.py` (Python 3, standard library; about 10–15 s). Expected last line, exit 0: `All 300 exact graph and width certificates plus six K4 minor certificates passed.`

`python checks/inverse-gray-sequence-graph-replay.py` independently sorts literal values and compares 300 prefixes to the gluing recursion, then checks the corresponding tree-decomposition bags and the six K4 certificates. The planarity proof is the facial gluing above, not a heuristic layout. Novelty checks found prior inverse-Gray recurrences (including a Lean dossier) and sequence-graph embeddings for Kronecker and van der Corput orderings, but no matching planarity or width result for this inverse-Gray graph. No previous wave target overlapped.
