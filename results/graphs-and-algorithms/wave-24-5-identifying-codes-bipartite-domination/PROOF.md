> **ID:** `Wave 24.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [Discrete Mathematics, DOI 10.1016/j.disc.2025.114826, Problem 3](https://doi.org/10.1016/j.disc.2025.114826)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_05_bipartite_identifying_codes.py`](checks/check_05_bipartite_identifying_codes.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A domination bound for identifying codes beyond trees

**Target.** [Chakraborty–Foucaud–Henning–Lehtilä (2026), Problem 3](https://perso.limos.fr/ffoucaud/Publications/Papers/J59_IDcodes-maxdegree_trees_DM_2026.pdf#page=19) asks for classes beyond trees satisfying $`\gamma_{\mathrm{ID}}(G)\le |V(G)|-\gamma(G)`$, and specifically asks for a bipartite class containing all trees. Their Theorem 8 proves the tree bound except for $`P_4`$. The theorem here gives an infinite larger class, including bipartite graphs of minimum degree at least two with distinct open neighborhoods, and also permits pendant twins.

The stated existence request is answered: every tree has no open twins of degree at least two (two independent common neighbors would form a cycle), the inherited P4 exception is unchanged, and the class contains nontrees such as C6. The paper asks for a larger class, not an unrestricted bipartite characterization.

**Theorem.** Let G be a finite connected bipartite graph on $`n\ge3`$, other than $`P_4`$. Suppose no two vertices of degree at least two have identical open neighborhoods. Then

```math
\gamma_{\mathrm{ID}}(G)+\gamma(G)\le n .
```

In fact the neighborhood hypothesis is needed only for a particular interior set Z in the construction below. The unrestricted bipartite statement with $`P_4`$ alone excluded is false (also $`C_4`$ fails); no classification beyond the displayed hypothesis is claimed.

**Proof.** Write $`L`$ for the leaves and $`S`$ for their support vertices. Since $`n\ge3`$, these are disjoint, and the core $`H=G-L`$ is nonempty and connected. If H has one vertex, G is a star; all leaves are an identifying code and the center is a dominating set. Assume $`|V(H)|\ge2`$.

Let $`W`$ be the vertices of H outside S with no neighbor in S. In each nontrivial component of the bipartite graph $`G[W]`$, select either one whole side; select every isolated vertex of $`G[W]`$. The selected set Z is independent, its complement in W is independent, and Z dominates W. In particular $`S\cup Z`$ dominates G, so $`\gamma(G)\le |S|+|Z|`$.

As a provisional code $`C_0`$, take all vertices except Z and one chosen leaf at each support. This leaves $`n-|S|-|Z|`$ vertices. Every vertex of Z has at least two neighbors, all within $`C_0`$: by definition it has no support neighbor or leaf neighbor, and Z is independent. For a support, every core neighbor is in $`C_0`$, because core neighbors of supports cannot be in W. Thus a support is in the code and has a code neighbor in the connected core. A leaf outside the code has its support as its unique code neighbor and there is only one such leaf per support.

We first describe isolated edges of $`G[C_0]`$. A code leaf cannot be incident to one, since its support also has a code neighbor in the core. An isolated edge with two supports would have them as the entire core (all of their core neighbors are still in the code and the core is connected), and each would have only its one omitted leaf. This gives the excluded $`P_4`$. An isolated edge between two nonsupport core vertices would have both vertices in W, since any neighbor in S would be another code neighbor. But $`W\setminus Z`$ is independent. Hence every isolated edge has precisely one support u and one nonsupport v. The support has exactly one leaf l (the omitted one), since any further leaf would be in the code; v is its only core neighbor. For each of these disjoint edges, exchange u out of the code for l. The size is unchanged. This destroys the isolated edge and introduces no new code edge, since l has sole neighbor u. Write C for the final set.

Check all signatures $`N[x]\cap C`$ as follows.
- An omitted leaf is still dominated, with a unique singleton signature (its support). Every remaining supporter of an omitted leaf has a second code vertex in its own signature: it retained a core code neighbor, since any removed support was joined in the core only to its nonsupport partner.
- A vertex of Z still has all its neighbors in the code, at least two; none of those neighbors were exchanged because Z has no neighbors in S. The no-twins hypothesis ensures distinct signatures for Z. In fact it suffices to assume distinct open neighborhoods only within Z, or only within W before choosing Z.
- A support exchanged out of the code has both its own leaf and its core neighbor in its signature. Its code leaf is adjacent to no other non-code vertex; hence such signatures are distinct from each other and from other non-code signatures.

These facts show all non-code vertices are dominated, and that on either side of the bipartition their signatures are distinct. Within one side a code vertex's signature has itself in that side, and no other vertex on the side has that entry. Across sides a pair of non-code vertices has nonempty signatures on opposite sides, so these cannot coincide. A pair with one non-code vertex and one code vertex on opposite sides could share a signature only if the former had a singleton signature and the latter saw no other code vertex. This is excluded by the omitted-leaf check. Finally opposite-side code vertices could share a signature only if they formed a component edge of $`G[C]`$, which the exchanges removed. Thus C is an identifying code, and

```math
\gamma_{\mathrm{ID}}(G)\le |C|=n-|S|-|Z|\le n-\gamma(G).
```

The case $`C_4`$ illustrates why the hypothesis cannot just be ignored: its two open-twin pairs cannot both be separated by any two-vertex code, and a three-vertex code works, while $`\gamma(C_4)=2`$. ∎

**Scope and prior-art check.** The same paper cites the earlier bounds $`n-s`$ (where s is the number of supports) and $`(n+\ell)/2`$ for the stated bipartite class; neither gives $`n-\gamma`$ when the domination number exceeds both s and $`(n-\ell)/2`$. E.g. paths show the former comparison can be strict; the proof above uses the interior bipartition plus local exchanges. Earlier exact corona formulas are separate examples, and a fully general twin-permitting classification has not been established here. An exhaustive small screen found $`P_4,C_4`$ as the only exceptions on the tested bipartite sizes, but it does not certify the conjecture that there are no others. A targeted publication and indexed public repository search did not surface this class theorem; priority remains provisional.
