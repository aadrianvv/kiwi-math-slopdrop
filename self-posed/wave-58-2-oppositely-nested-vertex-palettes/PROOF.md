> **ID:** `Wave 58.2` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/516673)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Oppositely nested palettes minimize bipartite list-edge-coloring counts

**Result (self-posed extension).** Let $`G=(X,Y;E)`$ be a finite bipartite
multigraph, and fix a common palette $`[K]`$ and a size $`s_v\in[0,K]`$
at every vertex. At each vertex choose a set $`L_v\subseteq[K]`$ of that
size. An edge $`xy`$ must take a color in $`L_x\cap L_y`$, and incident
edges must have distinct colors. The number of valid edge colorings is
minimized by taking initial segments on $`X`$ and final segments on $`Y`$:

```math
L_x=[s_x],\qquad L_y=\{K-s_y+1,\ldots,K\}.
```

There is no equality-of-size-and-degree hypothesis. Parallel edges
are distinguished. This is a sharp extremal result, not a claim that
the minimum is always positive.

## Opposite compression

Fix colors $`a<b`$. Replace a singleton $`\{b\}`$ among $`a,b`$ by
$`\{a\}`$ at vertices of $`X`$, and replace a singleton $`\{a\}`$ by
$`\{b\}`$ at vertices of $`Y`$. Empty and full intersections with the
pair remain unchanged. Other colors are unchanged.

Partition all completions into fibers using the same fixed coloring
of a specified subset of edges by colors outside $`\{a,b\}`$. The
uncolored edges have to be completed with the two special colors.
If some vertex meets three or more uncolored edges, neither fiber
has a completion. Otherwise each nonempty component is a path or a
cycle (including a digon of parallel edges). A degree-two vertex in the
uncolored graph requires both colors before and after compression.
A cycle has either two choices (every vertex palette contains both),
or none, and is unaffected.

A path with empty endpoint palette has zero options. With both
endpoints free it has two, and with one endpoint free and the other
forced it has one; these counts do not change. If both endpoints
are forced, the count after compression is zero: endpoints on the
same side must have opposite incident edge colors (their path has
even length) but are now forced to the same color. Endpoints on
different sides must have equal incident edge colors (odd length)
but are now forced to opposite colors. In all cases compression never
increases the component's count. The product over components and
sum over fibers prove monotonicity.

This also gives an equality test for a single compression: it is
strict exactly when some valid coloring has a two-color path whose
two endpoints have singleton $`a,b`$-palettes. An injection back to
the original assignments is obtained by changing the unique forced
end of each singly forced path back to its original color and
alternating along the path; on free paths and cycles keep the coloring.
A path with two forced endpoints never occurs in a compressed valid
coloring. This injection preserves the full assignments outside the pair.

The nonnegative integer potential

```math
\sum_{x\in X}\sum_{c\in L_x}c+
\sum_{y\in Y}\sum_{c\in L_y}(K+1-c)
```

strictly decreases whenever a compression changes a palette. Applying
any available nontrivial compression until no such pair remains gives
initial and final segments as stated, independent of the order used.

## Prior-work boundary

[Tague's MathOverflow question MO516673](https://mathoverflow.net/q/516673)
states the exact-degree, one-sided theorem with a proof linked, and
[his companion Lean repository](https://github.com/DMDTague/ExactListEdgeLabelings)
formalizes one-sided uncrossing and nested minimizers. The elementary
two-color reconfiguration technique is classical. Our scope is the
simultaneous two-sided minimization at fixed palette size, with arbitrary
local sizes; we neither claim the posted one-sided theorem as new nor
answer its priority question. Indexed searches for two-sided or opposite
vertex-palette compression did not locate the same extremal statement.
