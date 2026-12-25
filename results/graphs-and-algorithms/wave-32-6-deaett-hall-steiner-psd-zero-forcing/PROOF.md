> **ID:** `Wave 32.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2017
> **Target / Source:** [Discrete Mathematics, DOI 10.1016/j.disc.2017.07.009, Q5.1](https://doi.org/10.1016/j.disc.2017.07.009)
> **Verification Status:** ✅ `wave32_6_ranked_closure` proves the complete ranked claim in Lean 4: minimum PSD forcing number and exact finite treewidth are both `v−2` for every finite Steiner triple system on `v≥3` points. [Full scope and strict ten-module replay](../../../formalization/WAVE32-6-STEINER-PSD-SCOPE.md), with 10 allowed-axiom reports.
> **Scope & Prior-Work Credit:** General tw = Z+ = v-2 classification (general inequality is prior and credited; this is not a minimum-rank theorem). Explicit deduction /S/ <= v-3 => h <= t-3 added.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-32-6.md)

---

# The PSD zero forcing number of a Steiner triple system incidence graph

**Published question answered in full.** Deaett–Hall, [Question 5.1 (2017)](https://arxiv.org/abs/1708.07741), asks whether the point–block incidence graph G of every Steiner triple system on v points has positive semidefinite zero forcing number Z+(G)=v−2. Yes. In fact its treewidth also equals v−2. No claim is made about Questions 5.2–5.4 concerning minimum semidefinite rank.

**Theorem.** For every Steiner triple system on v≥3 points, its incidence graph G satisfies tw(G)=Z+(G)=v−2.

**Setup and notation.** A Steiner triple system of order $`v`$ is a set of $`v`$ *points* with a family of $`b=v(v-1)/6`$ three-element *blocks* such that every pair of points lies in exactly one block (so $`v\equiv1,3 \pmod 6`$). Its incidence graph $`G`$ is bipartite on the $`v+b`$ points and blocks, a point adjacent to the blocks containing it. *PSD zero forcing* (Barioli et al., LAA 433 (2010)): starting from a set of blue vertices, repeatedly let $`W_1,\dots,W_k`$ be the vertex sets of the components of the subgraph induced by the white vertices; if a blue vertex $`u`$ has exactly one white neighbour $`w`$ in some $`W_i`$, colour $`w`$ blue. A set is PSD forcing if this process colours every vertex; $`Z_+(G)`$ is the minimum size of a PSD forcing set. $`\mathrm{tw}(G)`$ is the treewidth (minimum over tree decompositions of the largest bag size minus one). A *haven of order $`k`$* (Seymour–Thomas, JCTB 58 (1993)) is a choice, for each $`S\subseteq V(G)`$ with $`|S|<k`$, of a component $`\beta(S)`$ of $`G-S`$ with $`\beta(T)\subseteq\beta(S)`$ whenever $`S\subseteq T`$; the next paragraph proves the needed direction "haven of order $`k`$ $`\Rightarrow`$ $`\mathrm{tw}(G)\ge k-1`$" directly.

We use the standard inequality tw(G)≤Z+(G) (Barioli, Barrett, Fallat, Hall, Hogben, Shader, van den Driessche and van der Holst, [Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity of a Graph](https://doi.org/10.1002/jgt.21637), J. Graph Theory 72 (2013) 146–177; the verification campaign could not open this paper and did not confirm the theorem number — the inequality is quoted from secondary sources, and for $`v=7,9`$ the bundled check confirms $`Z_+(G)=v-2`$ without it). The only treewidth certificate we need is a monotone component choice: select β(S) of G−S for each |S|<k with β(T)⊆β(S) for S⊆T. To see directly that this implies tw(G)≥k−1, suppose all bags of a tree decomposition have size <k. Orient each decomposition edge towards the side containing β(A), where A is the intersection of its two bags. Such a component lies on exactly one side because A separates the two sides. At a sink with bag B, the nonempty component β(B) lies entirely in one of the branches off the sink (otherwise it meets B or crosses between branches without B). For that branch's adhesion A⊆B, monotonicity β(B)⊆β(A) forces the edge to point away from the sink, a contradiction.

## Lower bound: a haven of order v−1

Let S delete v−t point vertices and h block vertices, so t points survive. If a partition A∪B of all t surviving points has no component meeting both sides, the unique block covering each of the |A||B| crossing pairs has been deleted. Each deleted block covers at most two crossing pairs. In particular, if both sides have size at least 2, then
    h ≥ |A||B|/2 ≥ |A|+|B|−2 = t−2,
the second inequality following from (|A|−2)(|B|−2)≥0.

Since $`|S| = (v-t) + h`$, the hypothesis $`|S| \le v-3`$ gives $`h \le t-3`$ directly (and $`h \ge 0`$ forces $`t \ge 3`$). If t=3 then h=0, so all three points share one component (their pair paths are intact). For t≥4, no split with both sides of size at least two is possible. Hence one component contains at least t−1 surviving points: if the largest part has size 2 through t−2, use it as one side; if all point parts are singletons, group two on one side. This dominant component is unique and we select it.

For |S|=v−2, we have h=t−2. Unless all surviving points lie in distinct components, select any component containing at least two points. For every proper subset S' of S, that component must lie in β(S'): restoring vertices can only merge components, and at most one surviving point of G−S' is outside β(S').

In the exceptional case of t surviving points all in distinct components, every one of the C(t,2) pairs lies in a deleted block. Thus C(t,2)≤3(t−2), requiring t=3 or 4. For t=4, two 3-subsets would have to cover all six pairs without repetition, but any two 3-subsets of four points share a pair. For t=3, the one deleted block is precisely their triple. Select a component containing any one of these three points. Restoring the deleted block joins all three; restoring instead any deleted point joins it to all three via intact pair blocks. Therefore, for every S' obtained by restoring one vertex, the selected component lies in β(S'). The same holds for any proper S' by nesting among sets of size at most v−3, since all their chosen components contain at least two points and at most one surviving point of an earlier graph is outside the earlier chosen component. This proves the haven axiom and tw(G)≥v−2.

## Upper bound: all but two points are enough

Initially color every point other than x,y blue. PSD forcing allows a blue vertex to force its unique white neighbor in a connected component of the white induced subgraph. Let B be the triple containing x,y and let z be its third point. White blocks incident to neither x nor y are isolated in the white induced subgraph and can be forced by any of their blue points. In the component containing x,y, the only block incident with z is B, by pair uniqueness, so z forces B. Now x and y are in different white components. Each other block incident with x has a blue point p; by uniqueness of the pair p,x it is the only white neighbor of p in the x component, so p forces it. The same holds for y. The now-blue B forces x and y separately, completing the process (including v=3). Thus Z+(G)≤v−2, as required.

## Audit

The source computes the same value for all 84 systems at v=7,9,13,15 and leaves the general question explicitly open. The proof above is uniform, requires no enumeration, and certifies a stronger treewidth equality. Targeted searches by author, source identifier, theorem wording, and GitHub/agent formalizations found the original source and related zero forcing inequalities, not a prior general answer. Priority is not guaranteed. The internal search found no previous instance of this target. The minimum semidefinite nullity need not equal Z+, and none of the neighboring minimum-rank questions is implied.

> **Scope note:** This establishes $`\mathrm{tw}(G) = Z_+(G) = v - 2`$; it is not a minimum-rank theorem.

## Prior work and what is new

- Question 5.1 and the values $`Z_+(G)=v-2`$ for all 84 systems with $`v\in\{7,9,13,15\}`$ (Table 5.1, computed) are from Deaett–Hall, *Orthogonal representations of Steiner triple system incidence graphs*, Discrete Math. (2017), arXiv:1708.07741, §5.
- The inequality $`\mathrm{tw}(G)\le Z_+(G)`$ is Barioli et al. (JGT 2013); havens and their duality with treewidth are Seymour–Thomas (1993) (only the easy direction is used, and it is proved above).
- New here: the haven of order $`v-1`$ built from the pair-covering count $`h\ge|A||B|/2\ge t-2`$, the explicit PSD forcing set of all but two points, and hence $`\mathrm{tw}(G)=Z_+(G)=v-2`$ for every STS. The verification campaign (2026-12) found no earlier general answer to Question 5.1 (queries in the review report); a negative search result, not a priority certificate. Questions 5.2–5.4 (minimum semidefinite rank) are untouched.

## Reproducibility

The proof is pure. [`checks/sanity_sts_psd_haven.py`](checks/sanity_sts_psd_haven.py) is a **SANITY-ONLY** independent check (standard library, about 25 s): on seeded random Steiner triple systems of orders 7, 9, 13, 15, 19, 21 every "all points but two" set is PSD forcing; for $`v=7,9`$ no set of at most $`v-3`$ vertices is PSD forcing (so $`Z_+=v-2`$ there, independently of the cited inequality) and the haven of the proof is verified on every $`S`$ with $`|S|\le v-2`$; for $`v=13,15`$ it is spot-checked on 4000 random sets. Command and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).
