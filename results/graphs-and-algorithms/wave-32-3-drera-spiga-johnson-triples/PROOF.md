> **ID:** `Wave 32.3` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [Mediterranean Journal of Mathematics, DOI 10.1007/s00009-026-03200-5, after Theorem 1.3](https://doi.org/10.1007/s00009-026-03200-5)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/sanity_johnson_metric_dimension.py`](checks/sanity_johnson_metric_dimension.py), SANITY-ONLY) · ✅ Lean 4 fully verifies the ranked result
> **Scope & Prior-Work Credit:** Drera–Spiga (2026) give 8/13 upper and 36/59 lower; retained scope is the matching lower/sharp coefficient and exact multiples.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; the complete ranked statement is Lean-verified.
> **Lean 4:** [`wave32_3_ranked_closure`](../../../formalization/KiwiLean/Wave32_3Closure.lean) proves both finite bounds for every `n ≥ 6`, exact value `8q` at every positive `13q`, and the sharp ratio limit `8/13` for the actual Johnson-triple graph metric dimension. Four modular certificate trees independently check all large block computations by `decide +kernel`. The [strict 20-module cold replay](../../../formalization/replays/check-wave32-3-cold.sh) passed with 24 allowed-axiom reports; see the [exact scope](../../../formalization/WAVE32-3-SCOPE.md). The separately documented four-subset companion is not formalized.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-32-3.md)

---

# The metric dimension of the Johnson graph on triples: the sharp coefficient $`8/13`$

**Setup and notation.** The Johnson graph $`J(n,k)`$ has the $`k`$-subsets of an $`n`$-set as vertices, two adjacent when they share $`k-1`$ elements; its distance is $`d(T,L)=k-|T\cap L|`$. A set $`\mathcal L`$ of vertices (*landmarks*) is *resolving* if the vectors $`(d(T,L))_{L\in\mathcal L}`$ are pairwise distinct, and $`\dim J(n,k)`$ (the metric dimension) is the least size of a resolving set. Drera–Spiga write $`\sigma(m,k)`$ for this quantity with $`m`$ the ground-set size; below the ground set has size $`n`$ and $`m`$ is the number of landmarks.

**Published target.** [Drera and Spiga, Mediterranean Journal of Mathematics 23 (2026), immediately after Theorem 1.3](https://link.springer.com/article/10.1007/s00009-026-03200-5) (arXiv:2604.13887; the arXiv v1 text was the version checked in the 2026-12 verification campaign) conjecture that $`\lim_{n\to\infty}\sigma(n,3)/n=8/13`$, where $`\sigma(n,3)=\dim J(n,3)`$. Their upper bound already has leading coefficient $`8/13`$, and their lower bound has coefficient $`36/59`$.

**Theorem.** For $`n\ge6`$,

```math
\left\lceil\frac{8(n-1)}{13}\right\rceil\le \dim J(n,3)
\le 8\lfloor n/13\rfloor+2(n\bmod 13).
```

The right inequality is the published construction. The new lower inequality proves the conjectured limit and $`\dim J(13q,3)=8q`$ for every $`q\ge1`$. No exact formula is claimed in all residue classes.

## Incidence and local obstructions

Let the resolving family have $`m`$ landmarks; the landmark of a vertex in the Johnson graph is a triple of ground elements. Let $`c_x`$ be the column vector of landmark incidences for ground element $`x`$. The distances of a triple are determined by the sum of its three vectors, since the distance from a triple $`T`$ to a landmark $`L`$ is $`3-|T\cap L|`$. In particular there is no equality between sums of two distinct sets of $`j`$ columns, for $`j=1,2,3`$: first cancel common columns, then pad both sides by the same $`3-j`$ distinct elements outside their union if necessary, possible for $`n\ge6`$. Hence column vectors are all distinct, and the number $`z`$ of zero columns is at most one.

Form a simple graph $`H`$ on the $`m`$ landmarks. Its edges are exactly the supports of the weight-two columns. Let $`A`$ be the set of vertices which support a weight-one column, write $`a=|A|`$, and denote its private column at $`v\in A`$ by $`\ell_v`$. Let $`B=V(H)\setminus A`$, and let $`U\subseteq B`$ consist of all neighbors in $`B`$ of vertices of $`A`$. Let $`t=e_H(A)`$.

The requisite obstructions are included for a self-contained proof, and are the ones used or implicit in Drera–Spiga §§3.2–3.3 (their incidence matrix $`M_S`$ is the transpose of ours, their graph $`\Gamma`$ is $`H`$, and their $`B_1`$ is $`U`$; in arXiv v1 the facts $`z\le1`$, $`t\le1`$, the unique $`A`$-neighbour and the last item are their (3), (6), (7) and (14)):

- $`H`$ has no four-cycle, since its opposite-edge pairs would have the same column sum.
- At most one edge has both endpoints in $`A`$. For two sharing one vertex, swap the leaf columns corresponding to their differing endpoints to get equal two-column sums. For disjoint edges on $`u,v`$ and $`w,x`$, the edge column on $`uv`$ plus $`\ell_w,\ell_x`$ and the edge column on $`wx`$ plus $`\ell_u,\ell_v`$ yield equal three-column sums. Thus $`t\in\{0,1\}`$.
- If $`t=1`$, then $`z=0`$: the edge column of this edge plus a hypothetical zero column equals the sum of its two leaf columns.
- No vertex in $`B`$ has two neighbors in $`A`$, as a length-two path between them gives an equal two-column sum after adding the opposite endpoint leaves.
- Every vertex in $`B`$ has at most one neighbor in $`U`$ in $`H[B]`$. If it has distinct neighbors $`u,v\in U`$ with the same $`A`$-parent, they give a four-cycle. If the $`A`$-parents differ, they give a simple path of length four between these parents. With successive edge columns $`e_1,e_2,e_3,e_4`$ and endpoint leaves $`\ell,\ell'`$, the forbidden equality is $`e_1+e_3+\ell'=e_2+e_4+\ell`$.

## The weighted degree inequality

For a landmark $`v`$, let $`h(v)`$ be the number of incident columns of weight at least three, and set $`h(X)=\sum_{v\in X}h(v)`$. Let

```math
E=\sum_{x:\,|c_x|\ge3}(|c_x|-2).
```

Since every landmark has exactly three incident ground elements, the exact incidence accounting is

```math
2(n-z)=3m+a-E. \qquad (1)
```

On $`A`$, the graph degree sums to $`2a-h(A)`$. The no-common-neighbor property gives $`|U|=e_H(A,B)=2a-h(A)-2t`$. Counting $`A\cup U`$ now gives

```math
m\ge 3a-h(A)-2t. \qquad (2)
```

On $`U`$, the sum of the degrees in $`H[B]`$ is $`2|U|-h(U)`$: each vertex lost exactly its unique $`A`$-neighbor, and has no weight-one column. Every vertex of $`B`$ is incident to at most one of these directed neighbor contributions. Hence $`m-a\ge2|U|-h(U)`$, giving

```math
m\ge 5a-2h(A)-h(U)-4t. \qquad (3)
```

Keep the two inequalities separate and combine them with weights $`1/3,2/3`$, respectively:

```math
m\ge \frac{13}{3}a-\frac{5h(A)+2h(U)}{3}-\frac{10}{3}t. \qquad (4)
```

Here the crucial new charge is to count the incidences in (4) **column by column**. A weight-three column not wholly in $`A`$ contributes at most $`2(5/3)+2/3=4`$, and a column of weight $`j\ge4`$ contributes at most $`5j/3\le 4(j-2)`$. The only overweight columns have weight three with their entire support in $`A`$; each contributes 5 instead of 4. If two such columns overlap, their supports differ in at most two places on each side, so adding the other side's missing leaf columns to each gives an equal sum of at most three columns. Consequently their supports are disjoint, and the number $`P`$ of overweight columns satisfies $`P\le a/3`$. Summing charges gives

```math
\frac{5h(A)+2h(U)}3\le4E+P\le4E+a/3.
```

Substitute into (4) to obtain $`m\ge4(a-E)-10t/3`$.

If $`t=0`$, (1) gives $`n\le13m/8+z\le13m/8+1`$. If $`t=1`$, then $`z=0`$, and the integer $`4(a-E)-m`$ is at most 3. Thus $`n\le13m/8+3/8`$, which is stronger. This proves the claimed integer lower bound. Combining it with Theorem 1.3 of Drera–Spiga proves the limit and the exact multiples-of-13 value.

## Novelty and replay scope

The published paper uses the support graph, the overlapping-weight-three obstruction and local path prohibitions. Its unweighted interpolation produces $`36/59`$. The additional step here is the precise $`1/3,2/3`$ combination with the heavy-column weights $`5/3,2/3`$, which reaches the upper coefficient. The upper construction is not new. Targeted searches for the exact coefficient as a **lower** bound or a proof of the conjecture, including the DOI/title, numerical coefficients, GitHub, AIRR, IsItSolved, Hexagon and Davis' register did not locate one. This is a bounded novelty check.

> **Replay provenance (2026-12):** The original [sanity check](checks/johnson_triple_metric_dimension.py) was recovered unchanged, and its output matched the archive log. The [replay instructions](checks/REPLAY.md) distinguish it from the newer independent check.

The independent replay checks all landmark families up to the first separating size at ground sizes 5, 6, 7 (minima 3, 4, 5), and checks the heavy-column inequality on every incidence profile for weights 3–50. It also checks a 13-element equality witness found by an independent swap search, with all 286 triple sums distinct. Its thirteen column supports on eight coordinates numbered 0–7 are

```math
5,\;036,\;012,\;7,\;257,\;2,\;4,\;3,\;\varnothing,\;07,\;134,\;456,\;16
```

where the digit strings denote sets. Every coordinate occurs in three supports. The witness is not needed for the global proof and includes one zero column, so cannot simply be repeated to build larger witnesses.

## Companion result: the four-subset coefficient is $`58/117`$

Extending the bounds for $`k=4`$ in Drera–Spiga Theorem 1.2,

```math
\left\lceil(58n-59)/117\right\rceil\le \dim J(n,4)
= (58/117)n+O(1)\qquad(n\ge8).
```

This is a new adjacent theorem in the same slot, not a second answer to the triple conjecture. The proof uses a further layer and two odd-cycle obstructions. It does not assert an exact all-$`n`$ formula.

### Lower bound

Use the preceding notation with four ground elements per landmark. Equal column sums of disjoint equal-size families of at most four are now forbidden. In particular $`H`$ has no even cycle of length at most eight, and no even simple path of length 2, 4 or 6 between distinct vertices of $`A`$: use alternating signs on the path and add the two appropriate endpoint leaves. The previous conclusions $`t\le1,\ z\le1,\ tz=0`$ remain valid. Set $`u=|U|=3a-h(A)-2t`$. No vertex in $`B`$ has two $`U`$-neighbors, by the length-four obstruction and the four-cycle obstruction, as before.

Let $`F`$ be the vertices of $`U`$ matched by the edges in $`H[U]`$, $`f=|F|`$. Associate to each such matching edge the path of length three joining the $`A`$-parents of its endpoints, viewed as a loop at that parent if they coincide. These projected edges are a matching, with an isolated loop allowed:
- Two nonloop edges incident with an $`A`$-vertex give a six-path to distinct other $`A`$-vertices, or a six-cycle if the other ends coincide. The matching in $`U`$ ensures the paths have disjoint $`U`$'s.
- Two loops incident with the same $`A`$-vertex yield two triangles meeting at that vertex. Give each triangle's two incident edges one sign and its opposite edge the other sign, then reverse all signs on the second triangle. The signed column sum vanishes with three terms on each side.
- A loop and a nonloop edge at the same $`A`$-vertex yield a triangle and a three-path sharing that vertex, otherwise disjoint. Give the two incident triangle edges signs $`+`$, the third $`-`$, and the ordered path edges signs $`-,+,-`$ starting from the common vertex. Add the common vertex's private column with sign $`-`$ and the far endpoint's private column with sign $`+`$. This is a forbidden vanishing sum with four terms of each sign.

Thus $`f\le 2a`$. Let $`V`$ be the set of neighbors of $`U`$ in $`B\setminus U`$, and $`V_F`$ those whose unique $`U`$-parent is in $`F`$. Put $`v=|V|`$, $`v_F=|V_F|`$. Degree counts give

```math
v=3u-h(U)-f,\qquad v_F=2f-h(F).
```

Every vertex of $`B\setminus U`$ has at most one neighbor in $`V`$: two such neighbors together with their unique $`U`$-parents make a four-cycle if the parents coincide. If the $`U`$-parents are distinct, extending at both ends to their $`A`$-parents makes either a six-cycle or a forbidden six-path.

There is no $`V_F`$–$`V`$ edge. To prove this let $`xy`$ be such an edge, $`u_0`$ the $`U`$-parent of $`x`$, $`u_1`$ its partner in $`H[U]`$, and $`w`$ the parent of $`y`$. If $`w=u_1`$, there is a four-cycle. If $`w`$ is distinct from $`u_0,u_1`$, use $`u_1,u_0,x,y,w`$ and extend to the two $`A`$-parents: this gives a forbidden six-path or six-cycle. The remaining case $`w=u_0`$ means $`u_0xy`$ is a triangle. Let $`b_0,b_1\in A`$ be the parents of $`u_0,u_1`$. Give signs $`+`$ to $`u_0x,u_0y,u_1b_1`$, and signs $`-`$ to $`xy,u_0b_0,u_0u_1`$. If $`b_0=b_1`$, these already give equal three-column sums; otherwise add $`+\ell_{b_0}`$ and $`-\ell_{b_1}`$ to get equal four-column sums. Both are impossible.

Thus if $`W=B\setminus(U\cup V)`$, each member of $`W`$ has at most one neighbor in $`V`$, and $`H[V]`$ is a matching with endpoints outside $`V_F`$. Every $`V`$-vertex has exactly one $`U`$-neighbor, none in $`A`$, and no private leaf column; therefore

```math
|W|\ge e_H(V,W)=3v-h(V)-2e_H(V)\ge 2v+v_F-h(V).
```

Combining,

```math
\begin{aligned}
m&\ge a+u+3v+v_F-h(V)\\
&=a+10u-f-3h(U)-h(F)-h(V)\\
&\ge29a-10h(A)-4h(U)-h(V)-20t.
\end{aligned}
```

A high column of weight $`j\ge4`$ contributes at most $`10j\le29(j-2)`$ to the weighted sum; a weight-three column not wholly in $`A`$ contributes at most $`10+10+4\le29`$. There is at most one wholly $`A`$-supported weight-three column: two overlapping ones give an equal sum of at most three terms as before, and two disjoint ones give an equal sum of four terms using the opposite three private columns. This type contributes 30, so $`m\ge29(a-E)-20t-1`$. Now $`2(n-z)=4m+a-E`$, and $`tz=0,\ t,z\le1`$ imply $`n\le117m/58+59/58`$.

### Upper bound

Use $`s`$ vertices in $`A`$. Each has a pair of dedicated $`U_F`$-neighbors joined to each other (a triangle rooted at $`A`$), and one dedicated $`U_0`$-neighbor. Each $`U_F`$ has two $`V_F`$-children, each $`U_0`$ has three $`V_0`$-children. The $`V_0`$'s are matched with other $`V_0`$'s. Each $`V_F`$ has three $`W`$-children, each $`V_0`$ has two $`W`$-children. Finally the $`W`$'s have a 3-regular simple graph among them. This means $`1+2+1+4+3+18=29`$ test vertices per $`A`$-vertex, with degree three at $`A`$ and degree four elsewhere.

Construct the base pattern with $`s=2`$, using disjoint $`K_4`$'s on the 36 $`W`$'s. Contract each specified triangle to one vertex, keeping the identity of its outside ports. The resulting base graph is simple. Take a finite cover of the base quotient with girth at least nine and expand every lifted triangle vertex, restoring its three internal vertices and all ports. For existence of the cover, use abelian voltages with one independent generator in $`(\mathbb Z_{17})^{|E_\mathrm{base}|}`$ for each base edge, reversing its sign on reverse traversal. A cyclically nonbacktracking closed base walk of length at most eight cannot have all signed traversals zero. Otherwise it uses at most four distinct edges, so its connected simple support has at most one cycle. A cyclically nonbacktracking closed walk on such a support is confined to the unique cycle and runs consistently in one sense, contradiction. A short simple cycle in the lift would project to precisely such a zero-voltage cyclically nonbacktracking walk. After re-expansion, every simple cycle of length at most eight is one specified triangle. Indeed any other such cycle would give a nonempty closed trail of at most eight external edges in the quotient, which contains a short quotient cycle.

Use these graph vertices as $`m=29s`$ landmark rows. For each graph edge put a ground-element column of weight two with that edge as support; for each $`A`$-vertex put one private column of weight one. Thus all rows have weight four and the number of columns is $`4m/2+s/2=117s/2`$.

Three features of this graph imply separation:
1. There is no simple path of length at most three between distinct $`A`$-vertices. An $`A`$–$`U_F`$–$`U_F`$–$`A`$ walk can return only to the same parent; no other allowed type walk can reach a distinct $`A`$ in three steps.
2. There is no simple even path of length 4 or 6 between distinct $`A`$-vertices. By feature 1 it cannot contain an internal $`A`$. Its two $`U`$-endpoints must be joined in $`B`$ by a nonbacktracking walk of length 2 or 4. At length 2, the middle cannot be in $`U`$ (a matching there) or in $`V`$ (unique parent). At length 4, if the first step is between $`U_F`$'s then the next is to $`V_F`$, the next to $`W`$, and there is no $`W`$–$`U`$ edge. Otherwise the first step is to $`V`$. If the second step is to $`W`$, the third must go to a different $`W`$ by the unique parent rule, and there is again no final $`W`$–$`U`$ edge. If the second step is $`V_0`$–$`V_0`$, the third is to $`W`$ or to $`U_0`$, neither of which has an edge to a final $`U`$ inside $`B`$.
3. There are no short cycles aside from vertex-disjoint triangles, as shown above.

If equal sums of two sets of at most four columns survive cancellation, sign their sides $`+,-`$. For each active private column, attach a fictitious pendant edge of that sign; all ordinary signed edges are the active weight-two columns. At each landmark the signed degree is balanced. Pair opposite signs at each landmark; this decomposes the support into alternating closed trails and alternating trails between fictitious leaves, all edge-disjoint. There can be no closed alternating trail: a closed trail in at most eight edges decomposes into edge-disjoint short simple cycles, so it is confined to one of the vertex-disjoint triangles, which cannot alternate cyclically. Each open trail uses two different private columns. It must use at least four ordinary edges by feature 1; therefore two open trails would need at least twelve columns. The sole open trail, if there is one, must contain an even number of ordinary edges to give global sign balance, at most six. It cannot contain a repeated vertex: extracting a cycle would cost at least three edges, leaving at most three ordinary edges to connect distinct $`A`$'s, contrary to feature 1. This leaves an even simple path prohibited by feature 2. Hence no nonempty equal sums exist.

The same support argument applies to a disjoint union of these blocks. For arbitrary ground order take as many blocks as possible leaving a remainder of size between 5 and the block order plus 4. Add all four-subsets of the remainder as further landmarks. Their columns are linearly independent: a real vector annihilated by all four-subset sums has equal coordinates by comparing rows with three common elements, and four times the common value is zero. This supplies at most constant overhead and proves the upper bound.

## Prior work and what is new

- Drera–Spiga, *Some remarks on the orbit dimension of transitive groups and on the metric dimension of Johnson graphs*, arXiv:2604.13887 (Mediterr. J. Math. 23 (2026)): Theorem 1.3 ($`(36n-50)/59\le\sigma(n,3)\le 8q+2r`$ for $`n=13q+r`$, with the explicit upper construction of their §3.4), Table 1 (exact $`\sigma(n,3)`$ for $`n\le13`$), the conjecture $`\lim\sigma(n,3)/n=8/13`$, the incidence/support-graph method and the local obstructions listed above; Theorem 1.2 gives, for $`k=4`$, lower coefficient $`6/13`$ and upper coefficient $`1/2`$.
- New here: the weighted combination of the two counting inequalities with the column-by-column charge for heavy columns, giving $`\dim J(n,3)\ge\lceil 8(n-1)/13\rceil`$, which proves the Drera–Spiga conjecture and $`\dim J(13q,3)=8q`$; and the companion theorem $`\dim J(n,4)=(58/117)n+O(1)`$ (new lower bound with a further layer of obstructions, and a new upper construction from a girth-nine abelian cover; the $`O(1)`$ there is an explicit but astronomically large constant, since the block has $`29\cdot2\cdot17^{115}`$ landmarks). The verification campaign (2026-12) found no earlier or later proof of either (queries in the review report); a negative search result, not a priority certificate.

## Reproducibility

The proofs are pure. [`checks/sanity_johnson_metric_dimension.py`](checks/sanity_johnson_metric_dimension.py) is a **SANITY-ONLY** independent check (needs `z3-solver`): it verifies that the 13-element witness above is a resolving set of 8 triples (so $`\dim J(13,3)=8`$ together with the lower bound), recomputes $`\dim J(n,3)`$ exactly for $`n=6,7,8`$ (agreeing with Drera–Spiga Table 1 and lying between the two bounds), and computes $`\dim J(8,4)`$ against the companion lower bound. Command, runtime and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).
