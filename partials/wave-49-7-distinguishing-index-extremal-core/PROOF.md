> **ID:** `Wave 49.7` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2022
> **Target / Source:** [Kalinowski–Pilśniak Conjecture 5.1](https://home.agh.edu.pl/~pilsniak/46.pdf#page=10)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/check-distinguishing-core.py`](checks/check-distinguishing-core.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-49-7.md)

---

# Finite extremal obstructions for the distinguishing index

**49.07, substantial partial to Kalinowski–Pilśniak, Discrete Mathematics 345 (2022), 112905, [Conjecture 5.1](https://home.agh.edu.pl/~pilsniak/46.pdf#page=10).** For fixed $`d,\delta\ge2`$, the exact eventual extremal size for connected graphs of minimum degree at least $`\delta`$ with $`D'(G)>d`$, including all equality cases, reduces to an explicitly finite catalogue on at most $`c=d^\delta+1`$ vertices. For $`d=\delta=2`$, this gives exactly the conjectured connected extremizer for $`n\ge216000`$. We do not settle the conjectured formula for every order and all parameters.

Scope: the displayed definition of $`g`$ includes disconnected admissible graphs. In that scope, the proposed formula already fails by the source's Theorem 1.3. For $`d=\delta=2,\ n\ge9`$, $`K_{n-3}\sqcup K_3`$ has distinguishing index at least three, minimum degree two, and $`\binom{n-3}{2}+3>\binom{n-5}{2}+10`$. Theorem 1.3 gives the matching upper bound. This consequence of prior work is not the scored contribution; we address the connected scope emphasized by the authors.

## Finite catalogue

A motif on $`1\le k\le c`$ outer vertices is a simple graph $`F`$, a partition of $`V(F)`$ into classes, and a nonnegative dimension $`t_A`$ for each class $`A`$. All vertices in $`A`$ have exactly the same neighbours in a fixed core, a set of size $`t_A`$; distinct classes have different such neighbour sets. At most one class has dimension zero. Require $`\deg_F(v)+t_{A(v)}\ge\delta`$, and every component of $`F`$ to have some vertex of positive dimension. These specifications can be realized using a clique core with enough vertices by choosing disjoint root sets for positive dimensions.

Assign colours from $`[d]`$ to the edges of $`F`$, and assign each $`v\in A`$ a word in $`[d]^{t_A}`$ for its edges to the core (in a fixed order of the class's anchors). A motif is bad if every assignment admits a nonidentity, class-preserving automorphism of $`F`$ preserving every word and internal edge colour. This is equivalent to saying that no d-colouring destroys every automorphism of the whole graph fixing its core pointwise. Overlaps among different classes' neighbour sets are irrelevant for this assertion.

In checking badness on at most c vertices, any $`t_A>\delta+1`$ can be capped at $`\delta+1`$: since $`d^{\delta+1}\ge c`$, such a class can be given distinct words, disabling every permutation moving one of its vertices. Replacing the words on that class imposes no constraints on different classes or internal edges. The degree and component conditions survive capping. Thus the catalogue is finite and checks all possible rooted cases.

Let $`\tau`$ be the least k of any bad motif. The independent motif of c vertices, one class of dimension $`\delta`$, is bad by pigeonhole, so $`\tau\le c`$. In a bad motif with k=$`\tau`$, every class $`A`$ must have $`|A|>d^{t_A}`$: otherwise move $`A`$ into the fixed core and distinguish its vertices by distinct original-anchor words. In the remaining motif keep the original and the newly added anchors as neighbours; degrees are preserved and each remaining component still touches a core vertex, since a component that is newly split off must have had an edge to $`A`$. The smaller motif would admit a distinguishing assignment, which extends by giving the moved class distinct original-anchor words. This also applies if no vertices remain after the move. Contradiction. Consequently $`t_A\le\delta`$ on every minimum bad motif. Define

```math
\sigma=\max_{F\text{ bad of order }\tau}
\left(|E(F)|+\sum_A |A|t_A\right).
```

These integers and all maximizing motifs are computable by finite graph and colouring enumeration depending only on $`d,\delta`$.

## Exact connected extremal formula

For $`n\ge1000(c+1)^3`$, the connected extremal value is $`\binom{n-\tau}{2}+\sigma`$. Every attaining graph is obtained by taking a clique core and adjoining a $`\tau`$-vertex bad motif attaining $`\sigma`$, with arbitrary feasible placements of its distinct root sets in the clique. Conversely all such graphs attain it. There are enough core vertices to choose even disjoint root sets, since $`\tau\delta\le c\delta<n-\tau`$. Every such graph is connected, meets the min-degree constraint, and has $`D'>d`$ by the bad motif property fixing the core pointwise.

For the upper bound consider any connected graph G with at least the claimed number of edges. Let $`M=\binom n2-|E(G)|`$ be its number of missing edges. Then $`M\le\tau n\le cn`$. Put $`\epsilon=1/[4(c+1)]`$, let $`L=\{v:\deg_G(v)<\epsilon n\}`$, and put $`H=G[V(G)\setminus L]`$. Then $`|L|\le\tau`$: if $`U\subset L`$ had $`\tau+1`$ vertices, the number of missing edges incident to U would exceed

```math
(\tau+1)((1-\epsilon)n-1)-\binom{\tau+1}{2}
\ \ge\  (\tau+3/4)n-(c+1)(c+2)/2 \ > \ \tau n.
```

Write $`B=\{v:\deg_G(v)<(1-\epsilon/2)n\}`$, so $`|B|\le8c/\epsilon`$ by summing missing degrees (each element contributes at least $`\epsilon n/4`$ for the stated n). Every vertex of $`H`$ has degree at least $`\epsilon n-|B|`$ in $`H`$, and every vertex outside $`B`$ has degree at least $`(1-\epsilon/2)n-|B|`$ there, since $`L\subseteq B`$. The sum of the two lower bounds is at least $`|V(H)|-1`$: $`n\ge4|B|/\epsilon`$. In the traceability closure, add every absent pair with at least one endpoint outside B. The remaining possible nonedges have both endpoints in $`B\cap V(H)`$; each now has degree at least $`n-|B|`$, so they also can be added. The resulting graph is complete. Adding a nonedge with degree sum at least $`h-1`$ on h vertices preserves existence of a Hamilton path: adjoin a universal vertex, then apply the Hamilton cycle closure lemma with new order $`h+1`$. For completeness, if the added edge xy is used in a cycle, removing it gives a Hamilton path $`x=v_1,\ldots,v_m=y`$. The index sets for original edges $`xv_{i+1}`$ and $`yv_i`$ among $`1\le i<m`$ must intersect when the degree sum is at least m. At any common index the original edges close the path into a Hamilton cycle without xy.

By Pilśniak's traceable graph theorem (stated as Theorem 2.2 in the source), a traceable graph on at least seven vertices has distinguishing index at most two. The core is invariant under every automorphism of G by its degree definition. We may therefore colour $`H`$ to fix it pointwise using at most d colours, then distinguish the outer vertices exactly when their motif is not bad. If $`D'(G)>d`$, L is a bad motif; hence $`|L|=\tau`$, its incident edge count is at most $`\sigma`$, and its core has at most $`\binom{n-\tau}{2}`$ edges. Equality forces a clique core and a maximizing motif, as claimed.

## The connected $`d=\delta=2`$ evaluation

Here $`c=5`$. Two independent replays found one obstruction on up to five vertices: the independent five-vertex motif with one class of dimension two. Thus $`\tau=5,\sigma=10`$ and the equality case is precisely the source's $`K_2+(K_{n-7}\sqcup \overline K_5)`$.

checks/check-distinguishing-core.py needs only the Python standard library. It enumerates every graph up to five vertices, uses lexicographic orbit representatives under every vertex permutation, then runs through all partitions and all allowed dimensions up to three. Every accepted good motif has an explicitly tested distinguishing colouring; seeded samples accelerate finding witnesses but never certify a negative. The fallback covers every colouring on the precise edge and anchor coordinates; the sole negative is also certified directly by the four available words. The replay checks 103,085 graph/partition/dimension combinations. An independent nauty-based graph-class stream and a separate automorphism enumerator gave the same outcome. A separate exact connected n=7,8,9 screen found just the conjectured extremizer among graphs with at least the proposed edge count; these small sizes are supplemental, not the proof of the eventual claim.

## Scope and prior work

The 2022 source provides the example, the traceable graph tool, and the unrestricted (possibly disconnected) f(n,d) theorem. Lehner–Pilśniak–Stawiski's distinct conjecture on finite regular graphs is settled in stronger list form in Kwaśny–Stawiski, [arXiv:2207.14728v3, Theorem 3](https://arxiv.org/abs/2207.14728v3); that theorem does not evaluate these mixed-degree connected extremal graphs. Exact title, authors, article number, related extremal-result searches, public proof registry site queries and archive checks returned no match to the catalogue or the exact eventual connected theorem. This is not a comprehensive originality guarantee. We leave open both evaluation of the catalogue for general $`(d,\delta)`$ and the uniform-in-n conjectured threshold. No full published solve is counted.

## Prior work, computation role and replay (verification campaign)

Source: R. Kalinowski, M. Pilśniak, *Extremal graphs for the distinguishing index*, Discrete Math. 345 (2022) 112905, §5: $`g(n,d,\delta)=\max\{\|G\|: G \text{ admissible}, |G|=n, \delta(G)\ge\delta, D'(G)>d\}`$ and Conjecture 5.1, $`g(n,d,\delta)=\binom{n-d\delta-1}{2}+\delta(d\delta+1)`$ for $`n\ge d\delta+\delta+1`$, with $`K_\delta+(K_{n-d\delta-\delta-1}\cup\overline{K}_{d\delta+1})`$ the unique connected extremal graph. The disconnected remark above follows from the source's Theorem 1.3 (for d = 2 and n ≥ 8, $`K_{n-3}\cup K_3`$ has $`D'>2`$ and size $`f(n,2)=\binom{n-3}{2}+3`$). Ingredients used as black boxes: Pilśniak's theorem that traceable graphs on at least seven vertices have $`D'\le2`$ (Ars Math. Contemp. 13 (2017) 259–274; Theorem 2.2 of the source) and the Bondy–Chvátal closure argument for Hamilton paths (proved in place). What this writeup adds: the reduction of the eventual connected extremal problem, for each fixed $`(d,\delta)`$, to a finite motif catalogue, and its evaluation at $`d=\delta=2`$, which proves the connected form of Conjecture 5.1 for $`d=\delta=2`$ and $`n\ge216000`$ (value $`\binom{n-5}{2}+10`$, unique extremal graph $`K_2+(K_{n-7}\cup\overline{K}_5)`$). A search in December 2026 (Zenodo, web, citing literature of the source) found no earlier treatment of Conjecture 5.1.

What rests on computation: only the values $`\tau=5`$, $`\sigma=10`$ and the uniqueness of the maximizing motif for $`d=\delta=2`$, i.e. that no bad motif has at most four outer vertices and that the independent five-vertex motif with one class of dimension two is the only bad motif on five (THEOREM-CRITICAL for the $`d=\delta=2`$ statement). The general reduction and the threshold are pure proofs. Replay: `python3 checks/check-distinguishing-core.py` (standard library, under 1 s) prints the single obstruction and `Independent exhaustive quotient: [1, 2, 4, 11, 34] Counter({'cases': 103085, 'bad': 1})`. The nauty-based cross-check and the n = 7, 8, 9 screen mentioned above are not bundled.
