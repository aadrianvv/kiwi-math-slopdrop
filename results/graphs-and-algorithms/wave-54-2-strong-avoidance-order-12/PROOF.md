> **ID:** `Wave 54.2` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2019
> **Target / Source:** [arXiv:1907.09451](https://arxiv.org/abs/1907.09451)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/strong_avoidance_lift.py`](checks/strong_avoidance_lift.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits source §7 for k=2 order-12 example 53827614; retained scope is the all-k extension.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 54.02 | Order 12 for every size in Burcroff–Defant Question 7.1

**Theorem.** For every $`k\ge2`$ there is a permutation $`\pi`$ of
$`[k^3]`$ of order exactly $`12`$ such that both $`\pi`$ and $`\pi^2`$
avoid the increasing pattern of length $`k+1`$.

This answers the first sentence of [Burcroff and Defant, Question 7.1
(2020)](https://arxiv.org/html/1907.09451v2#S7) affirmatively.
It does not classify the full order spectrum asked for in the second
sentence. The order-12 seed at $`k=2`$, and the underlying signed
coordinate cycle (their $`\zeta_k`$), are from the source.

**Seed.** The listed permutation $`53827614`$ has disjoint cycles
$`(1\,5\,7)(2\,3\,8\,4)(6)`$, and square $`78431652`$.
For the seed a partition into decreasing subsequences is
$`5,3,2,1`$ and $`8,7,6,4`$. For the square it is $`7,4,3,1`$
and $`8,6,5,2`$. Thus both LIS lengths are 2.

## Weighted cyclic lift

Take $`k>2`$, $`w(0)=2`$, $`w(1)=k-2`$. Use as the underlying
linearly ordered set the tuples $`(a,b,c,i,j,h)`$ in lexicographic
order, where the exterior digits $`a,b,c`$ belong to $`\{0,1\}`$
and the interior digits range over

```math
0\le i<w(a),\quad 0\le j<w(1-b),\quad 0\le h<w(c).
```

Its cardinality is $`k^3`$. A block is given by the three exterior
digits. Use the same signed cyclic map on its block indices as
the source's order-three construction:

```math
(a,b,c)\longmapsto(c,1-a,1-b).
```

Except in the fixed block $`(0,1,0)`$, use the interior map

```math
(i,j,h)\longmapsto(h,w(a)-1-i,w(1-b)-1-j).
```

It maps bijectively to the target block with the correct shape.
Both macro- and micro-maps return to the start in three steps
away from the exceptional fixed block. The fixed block has all
three side lengths 2, hence eight points. On it use the order-12
seed in its lexicographic ordering. The lifted permutation
therefore has order exactly 12.

**The first power.** Fix the exterior digit $`c`$. As the source
blocks in this slice increase by $`(a,b)`$, their target blocks
decrease by $`(1-a,1-b)`$. Thus an increasing subsequence can
use points from at most one block with this value of $`c`$.
Inside an ordinary block, with interior $`h`$ fixed, the image
decreases as $`(i,j)`$ increases; hence the internal LIS is at most
$`w(c)`$. The exceptional block also has LIS at most $`2=w(0)`$.
The contributions from the slices $`c=0,1`$ total at most $`k`$.

**The second power.** The exterior map for $`\pi^2`$ is
$`(a,b,c)\mapsto(1-b,1-c,a)`$. For fixed $`a`$, distinct source
blocks increase by $`(b,c)`$ and their target blocks decrease by
$`(1-b,1-c)`$; again an increasing subsequence meets at most one.
Inside an ordinary block the second-power interior map is
$`(i,j,h)\mapsto(w(1-b)-1-j,w(c)-1-h,i)`$.
With $`i`$ fixed it decreases as $`(j,h)`$ increases, so the
internal LIS is at most $`w(a)`$. The exceptional block has
square LIS at most $`2=w(0)`$. Summing over $`a`$ gives the same
bound $`k`$, proving the claim.

The identical argument lets an arbitrary seed of side $`q`$ and
order $`r`$ be lifted to every $`k>q`$ with order
$`\mathrm{lcm}(3,r)`$: put $`w(0)=q`$ in place of 2. At
least one exterior three-cycle exists and its blocks are nonempty.
This corollary is part of the proof, not another counted question.
