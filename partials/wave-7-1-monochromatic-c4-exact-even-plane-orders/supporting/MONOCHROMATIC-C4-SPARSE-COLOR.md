> **Historical supporting lemma:** Restored as a proof input for [`MONOCHROMATIC-C4-PARITY-REDUCTION.md`](MONOCHROMATIC-C4-PARITY-REDUCTION.md) and [`../PROOF.md`](../PROOF.md). Any older open/weaker status lines in this file are superseded by [`../PROOF.md`](../PROOF.md).

# Monochromatic C4 packings when one color is sparse

**Wave 7 #1, partial.** [The 2020 Barbados question](https://sites.google.com/site/sophiespirkl/open-problems/2020-open-problems-for-the-barbados-graph-theory-workshop) asks the unrestricted minimum of $`\eta_{C_4}(G)+\eta_{C_4}(\bar G)`$, with $`\eta`$ counting a maximum edge-disjoint packing.

Write $`L(G)=\binom n2-4(\eta_{C_4}(G)+\eta_{C_4}(\bar G))`$ for the least total leftover. Let $`X`$ be the set of vertices with degree greater than $`n/4`$ in $`G`$, and $`h=|X|`$. For $`h\le n/1000`$ and all sufficiently large $`n`$,

```math
L(G)\le \mathrm{ex}(n,C_4)+\mathrm{ex}(h,C_4)+O(n).
```

Hence in any sequence of colorings with one color having $`o(n^2)`$ edges, the worst second-order leftover is $`(1/2+o(1))n^{3/2}`$, in the sense that all such sequences satisfy the upper bound and some attain the lower bound. This is not a claim for arbitrary balanced colorings.

## Proof

Use red for $`G`$ and blue for its complement. A maximal red packing leaves at most $`\mathrm{ex}(n,C_4)`$ edges; blue is unaffected. First take a maximal blue packing inside $`X`$, leaving at most $`\mathrm{ex}(h,C_4)`$ blue edges there. Put $`Y=V\setminus X`$. Initially blue on $`Y`$ has minimum degree at least $`|Y|-1-n/4`$.

For each $`x\in X`$ pair up its blue edges into $`Y`$ arbitrarily, leaving at most one. For each pair $`xu,xv`$, use a blue common neighbor $`w`$ in $`Y`$ on as-yet unused internal edges to make $`xuwvx`$. Maintain the bound that each $`w`$ serves as the intermediate at most $`8h`$ times (if $`h=0`$ this phase is empty). At most $`hn/2`$ cycles are ever needed, so at most $`n/16`$ vertices have attained the cap. A vertex of $`Y`$ loses at most $`h`$ internal edges as an endpoint and at most $`16h`$ as intermediate. Throughout, the remaining blue graph on $`Y`$ therefore has minimum degree at least $`|Y|-1-n/4-17h`$. Every pair in $`Y`$ has at least $`|Y|-2-n/2-34h>n/3`$ common neighbors when $`h\le n/1000`$ and $`n`$ is large. Thus there is an available unsaturated $`w`$ at every step. This argument uses no red regularity assumption.

The remaining graph on $`Y`$ has minimum degree greater than $`(2/3+\epsilon)|Y|`$ for some absolute $`\epsilon>0`$. Make it $`C_4`$-divisible while deleting $`O(n)`$ edges and preserving a fixed margin above $`2|Y|/3`$. For this, pair its odd-degree vertices and delete a two-edge path for each pair, using unused edges and choosing intermediates with a bounded load (e.g. at most eight). There are at most $`n/2`$ pairs, so this forbids at most $`n/16`$ vertices by load; candidate common neighborhoods have linear size greater than $`n/3-O(1)`$, since each vertex loses at most one edge as a terminal and sixteen as intermediate. Deleting these paths corrects degree parity. Delete at most three edge-disjoint triangles to correct the total edge count modulo four (a triangle changes it by three); triangles exist by the maintained minimum degree greater than half the order. The resulting graph has all degrees even, edge count divisible by four, and minimum degree above the [Taylor exact $`C_4`$ decomposition threshold](https://arxiv.org/abs/1607.06315). Decompose it into $`C_4`$'s. Blue leftovers thus total at most $`\mathrm{ex}(h,C_4)+h+O(n)`$.

When red is $`o(n^2)`$, $`h=o(n)`$ and $`\mathrm{ex}(h,C_4)=o(n^{3/2})`$ by the standard codegree bound. Conversely coloring an extremal $`C_4`$-free graph red forces every red edge to be left, regardless of the blue packing, and $`\mathrm{ex}(n,C_4)=(1/2+o(1))n^{3/2}`$. The extremal-order statement follows. In general the immediate estimates are $`\mathrm{ex}(n,C_4)\le\max_G L(G)\le2\,\mathrm{ex}(n,C_4)`$; the unrestricted factor-two gap remains.

## Prior and scope

The standard extremal estimates, dense decomposition theorem and greedy maximal-packing arguments are prior. The new candidate step is the simultaneous routing of all but $`O(n)`$ blue edges incident to exceptional high-red-degree vertices while preserving the dense core. The known theorem on **edges not contained in any monochromatic copy** is a different problem from packing copies edge-disjointly. A focused search found no matching sparse-color second-order statement; do not claim priority.
