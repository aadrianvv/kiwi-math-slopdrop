> **ID:** `Wave 58.2` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/516673)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Two-sided extension of D. Tague's nested-minimizer theorem for one-sided exact lists (Zenodo 10.5281/zenodo.23018085, 28 Sep 2026, Thm. 1.1 and Cor. 4.4; MO 516673). The compression and its fiber argument are Tague's uncrossing applied on both sides, and the statement also follows from Tague's theorem by a pendant-vertex reduction (see Prior work).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (the statement is a short consequence of Tague's 2026 theorem, see Prior work) — [report](../../review/reports/wave-58-2.md)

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

## Prior work and what is new

- **Tague's theorem.** D. Tague, *Exact list-edge labelings of bipartite
  multigraphs: uncrossing, nested minimizers, and a 2-factor criterion for
  equality*, Zenodo [10.5281/zenodo.23018085](https://doi.org/10.5281/zenodo.23018085)
  (v1.0.0, created 28 Sep 2026), Theorem 1.1: with lists only on the left,
  $`|L_x|=\deg x`$, the count is minimized by nested lists; Corollary 4.4
  extends uncrossing monotonicity to lists of size $`\ge\deg x`$ ("slack").
  His uncrossing of the supports of two labels $`a,b`$ into $`A\cup B`$ and
  $`A\cap B`$ is exactly the $`X`$-side compression above, and his Lemma 4.1
  (paths, even cycles, the left–left path with counts $`0`$ or $`1`$ versus
  $`0`$) is the fiber argument above restricted to one side. The question
  is posted as [MathOverflow 516673](https://mathoverflow.net/q/516673)
  (4 Nov 2026), and the Lean formalization as Zenodo
  [10.5281/zenodo.23017269](https://doi.org/10.5281/zenodo.23017269).
- **Reduction to Tague's theorem.** The two-sided statement also follows
  from Tague's Theorem 1.1 with Corollary 4.4. If some $`s_x<\deg x`$ every
  count is zero. Otherwise, for each $`y\in Y`$ add a new left vertex
  $`z_y`$ joined to $`y`$ by $`K-s_y`$ parallel edges, with exact list
  $`[K]\setminus L_y`$. These edges use up exactly the colors outside
  $`L_y`$ at $`y`$, so every two-sided assignment $`L`$ has
  $`N(L)\prod_y(K-s_y)!`$ admissible one-sided labelings of the enlarged
  graph (left lists $`L_x`$ with slack, and $`[K]\setminus L_y`$). Tague's
  minimizer for the enlarged graph is the nested system determined by the
  list sizes $`s_x`$ and $`K-s_y`$: final segments of $`[K]`$; reversing
  the colors, this is $`L_x=[s_x]`$ and $`L_y=\{K-s_y+1,\ldots,K\}`$,
  i.e. the oppositely nested assignment.
- **What this writeup adds.** The explicit two-sided statement with a
  common palette $`[K]`$ and arbitrary sizes, a direct proof by two-sided
  compression, and the single-step equality criterion. The elementary
two-color reconfiguration technique is classical. Our scope is the
simultaneous two-sided minimization at fixed palette size, with arbitrary
local sizes; we neither claim the posted one-sided theorem as new nor
answer its priority question. Indexed searches for two-sided or opposite
vertex-palette compression did not locate the same extremal statement.
