> **ID:** `Wave 24.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2025
> **Target / Source:** [arXiv:2508.08691 §5](https://arxiv.org/abs/2508.08691)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_06_packing_total_cones.py`](checks/check_06_packing_total_cones.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** REFUTED (cone formula, wheel and fan values false; complete multipartite part verified) — [report](../../../review/reports/wave-24-6.md)

---

# Packing total coloring of complete multipartite graphs

**Published target.** [Ferme–Mesarič Štesl (2025/2026), §5](https://arxiv.org/html/2508.08691v2#S5) ask for exact packing total chromatic numbers of classical classes beyond paths and cycles, and for packing total critical classes. The retained result gives the exact value and the criticality classification for complete multipartite graphs. It does not claim exact values or a criticality classification for general cones, wheels or fans. We do not count the complete bipartite case as new: it is covered by the later [Ferme–Hedžet–Melicharova–Mesarič Štesl paper](https://arxiv.org/abs/2609.10107).

For any graph G, a packing total coloring is the packing coloring of its total graph $`T(G)`$. A number-1 class is a set of independent vertices of G together with a matching of edges not meeting those vertices. Color i repeats only at pairwise distance at least $`i+1`$ in $`T(G)`$.

## Withdrawn cone, wheel and fan claims

> **⚠ OPEN GAP (verification campaign):** **The original cone formula is false as an equality.** A colour-2 class may contain, besides rim edges, one rim vertex $`u`$: a rim vertex and a rim edge $`cd`$ with $`c,d\notin N_H[u]`$ are at total distance $`d_G(u,c)+1=3`$ (through the hub). The step "Thus color 2 either is a singleton … or can use at most $`\sum B`$ base edges" overlooks this, and so does the bundled check (it allows only rim edges in colour 2). Counterexamples, checked in [`checks/counterexamples_cone.py`](checks/counterexamples_cone.py):
> - $`F_4=K_1\vee P_4`$ (rim $`0\,1\,2\,3`$, hub $`z`$): colour 1 $`=\{01,\ z3,\ 2\}`$, colour 2 $`=\{23,\ 0\}`$, the other 7 elements singletons: 9 colours, while the formula gives 10;
> - $`W_5`$: colour 1 $`=\{01,\ z3,\ 2,\ 4\}`$, colour 2 $`=\{23,\ 0\}`$: 12 colours, formula 13;
> - $`K_1\vee(K_1\cup C_3)`$: 9 colours, formula 10.
>
> Exact values (same script, exhaustive over the two repeatable colours, which is valid because $`T(G)`$ has diameter at most 3): $`\chi''_\rho(F_n)=2n+1`$ for $`2\le n\le 8`$ (the claimed $`2n+2`$ for $`n\equiv1\pmod 3`$ fails at $`n=4,7`$), and $`\chi''_\rho(W_n)=2n+3`$ for $`n\in\{3,4,6,7\}`$ but $`2n+2`$ for $`n=5,8`$ (also $`n=11`$ by the same computation). What the argument does prove: the original formula is an **upper bound** (the original constructions give packing total colourings with that many colours; for the 42 cones of the bundled check this was confirmed by search), and since a colour-1 class has at most $`\sum A+1`$ elements and a colour-2 class at most $`\sum B+1`$, the true value is at least the formula minus $`2-I`$. The exact value for general cones, the wheel and fan values, and the original wheel/fan criticality statements (which rest on those values) are **not established**.

The original calculation and the review are recorded in the [review report](../../../review/reports/wave-24-6.md). These are not part of the ranked theorem.

## Complete multipartite graphs

Let the part sizes satisfy $`a_1\ge a_2\ge\cdots\ge a_r>0`$, $`r\ge2`$, and let $`n=\sum a_j`$, $`e=\sum_{i<j}a_i a_j`$. Then

```math
\chi_\rho^{\prime\prime}(K_{a_1,\ldots,a_r})=
n+e+1-\min\left(\left\lfloor\frac{n+a_1}{2}\right\rfloor,n-a_2\right).
```

Its total graph has diameter at most two: any two disjoint edges have a cross edge between their ends, and vertices see edges at distance at most two. Thus only color 1 repeats. Its selected vertices must come from one part. Once that part is chosen, adding another of its vertices loses at most one matching edge, so some optimum fills the part. The matching number among the remaining parts, whose total size is $`N`$ and largest size $`M`$, is $`\min(\lfloor N/2\rfloor,N-M)`$. If $`M`$ is dominant, pair each outside vertex to a distinct vertex of the dominant part. Otherwise, remove one from a largest part if needed to leave even order, arrange each part as a consecutive block in a line, and match the first half to the second half by offset exactly half the order; no block exceeds that offset. This proves the matching formula. Filling part j gives total $`\min(\lfloor(n+a_j)/2\rfloor,n-\max_{i\ne j}a_i)`$. Both entries in this minimum are maximized for $`j=1`$, proving the claim.

The connected complete multipartite graphs are critical **except** $`K_{a,1,1}`$ for $`a\ge2`$. To avoid any one edge in the maximum color-1 class, fill the largest part and choose a maximum matching among the other parts that omits that edge. Any edge incident to the largest part is already avoided. An edge in the residual multipartite graph can be forced into all maximum matchings only if that residual graph is $`K_2`$: if one end is in a nonsingleton part, use its twin to exchange endpoints or partners; if both ends are singleton parts, use a third unmatched vertex to replace it, or use another matching edge and pair its ends with the original singleton ends. The only possible exception is $`K_{a,1,1}`$ at the edge between singleton parts. For $`a\ge2`$ that deletion gives $`K_{a,2}`$ with equal packing total chromatic number by the formula. When $`a=1`$, the original is $`K_3`$ and deleting any edge makes $`P_3`$ with a smaller value.

**Prior-art limits.** The path and cycle independence identities and the complete bipartite packing result are credited as existing ingredients. Searches by title, authors, criticality and the wheel/fan/multipartite formulas did not locate an earlier general multipartite criticality classification. No general critical-graph characterization is claimed.

## Prior work and what is new (verification campaign)

- **Source.** J. Ferme and D. Mesarič Štesl, *On packing total coloring*, arXiv [2508.08691](https://arxiv.org/abs/2508.08691) (v1 12 Aug 2025, v2 7 May 2026), §5: exact values "for other classical graph families" are open; complete bipartite graphs are singled out, with the remark that the total graph has diameter at most 2 so that the problem "reduces to finding the largest possible subset" of pairwise non-adjacent, non-incident elements; packing total critical graphs "have not yet been studied".
- **Complete bipartite case.** J. Ferme, J. Hedžet, P. Melicharova and D. Mesarič Štesl, *On $`S`$-packing total colorings*, arXiv [2609.10107](https://arxiv.org/abs/2609.10107) (9 Sep 2026), Theorem 7 with $`S=(1,2,3,\dots)`$ ($`p=1`$) gives $`\chi''_\rho(K_{m,n})=m+mn+1`$ for $`m<n`$ and $`m^2+m+1`$ for $`m=n`$, which is the case $`r=2`$ of the multipartite formula. The general formula follows from the source's diameter-two reduction and the elementary maximum of (one part) + (matching of the rest); the total independence number equals $`n`$ minus the edge domination number (see L. Stanton, arXiv 2206.04395, §2), but no earlier statement of it for complete multipartite graphs was found.
- **What this writeup adds (after review).** The packing total chromatic number and the criticality classification of all complete multipartite graphs (the latter not in either paper); an upper bound for cones over graphs of maximum degree two. The earlier exact claims for cones, wheels and fans are withdrawn (see the counterexamples above).

## Reproducibility

- `python3 checks/check_06_packing_total_cones.py` (pure Python, about 1 s) prints `42 cone packing optimizations and 85 complete multipartite independence checks`. Its multipartite part enumerates total independent sets directly and is a valid SANITY-ONLY check of the formula for $`n\le8`$. Its cone part restricts colour 2 to rim edges, so it tests a weaker statement and did not detect the error.
- `python3 checks/counterexamples_cone.py` (added in the verification campaign; pure Python, under a second) validates the three explicit colourings above and prints the exact values of $`F_n`$, $`W_n`$ for $`n\le8`$.
