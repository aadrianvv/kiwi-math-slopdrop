> **ID:** `Wave 18.2` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [Lauri (2026)](https://arxiv.org/abs/2608.14517)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_equitable_block.py`](checks/replay_equitable_block.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A 4/3 obstruction to multiplicative equitable coloring

**Theorem.** For every integer $`b\ge2`$ there is a connected block graph $`G_b`$ with $`L(G_b)=3b+3`$ and equitable chromatic number $`4b+2`$. Thus any universal constant $`C`$ in $`\chi_=(G)\le C L(G)`$ must be at least $`4/3`$, improving the $`5/4`$ obstruction in [Lauri, 2026](https://arxiv.org/html/2608.14517v1). Whether any finite universal constant exists remains open here.

Let $`k=3b+3`$. Take a central clique $`Q=K_k`$ with distinct vertices $`v,w,c`$. Attach $`2b`$ copies of $`K_k`$ at each of $`v,w`$, using disjoint private vertices. Add $`2b`$ leaves attached at $`c`$. Its order is $`n=(4b+1)k-2b=(4b+3)(3b+1)`$, and $`\omega=k`$.

The anchors each lie in an independent set of maximum size $`4b+1`$ (opposite private cliques and all leaves); at $`c`$ one takes a representative of every private clique and no leaves, again giving $`4b+1`$. Any other central vertex admits all private clique representatives. For a private vertex choose one representative from each of the $`4b`$ private cliques, including the vertex itself, then add a central vertex different from $`v,w,c`$. For a leaf choose all private representatives plus the leaf. Hence $`\alpha_{\min}=4b+1`$ and $`L=\max(k,\lceil(n+1)/(4b+2)\rceil)=k`$.

In any proper coloring the distinct classes of $`v,w`$ can each take at most $`2b`$ private vertices. Only $`2b`$ leaves exist, so one of those classes takes at most $`b`$ leaves and has size at most $`3b+1`$. Thus any equitable coloring has $`q>n/(3b+2)`$, equivalent to $`q\ge4b+2`$. Here $`(4b+1)(3b+2)\le n<(4b+2)(3b+2)`$.

For equality set $`q=4b+2`$. Prescribe $`3b+1`$ or $`3b+2`$ vertices in each color, with exactly $`b+1`$ classes of the smaller size. Color the central clique distinctly, putting $`v,w`$ in two smaller classes. Give $`b`$ leaves to each anchor's color. Each anchor color now needs $`a=2b`$ private vertices, all from the opposite side, and these two equal demands cancel when balancing the sides.

Every other color has a private demand $`0\le r\le 3b+2\le2a`$. It may draw between $`\max(0,r-a)`$ and $`\min(a,r)`$ from the $`v`$-side; the midpoint is $`r/2`$. The sum of the allowed intervals contains half their total demand. This is an integer because the demand total is $`2a(k-2)`$, after subtracting the equally allocated anchor colors. Sums of consecutive-integer intervals contain every integer between their extreme sums, so choose demands giving exactly $`a(k-1)`$ private vertices on each side including anchors.

Each side has $`a`$ private cliques of order $`k-1`$; its assigned count of each color is at most $`a`$. In a list concatenate all successive runs of those colors and distribute the list cyclically through the $`a`$ cliques. Each clique receives exactly $`k-1`$ colors with no repetition because each run has length at most $`a`$, and the side's anchor color is absent. This realizes the prescribed equitable coloring.

**Scope and prior work.** This uses Lauri's two-anchor obstruction rather than claiming that mechanism as new. Scaling the shared leaf resource (not just adding more copies of the original graph) and a balanced routing of private colors give an exact family and the higher limiting lower bound. Search by author/title, $`4/3`$, and public GitHub/agent archives found no same published ratio. This gives no universal upper bound, so it is only a partial toward the published problem.
