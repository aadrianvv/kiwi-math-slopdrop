# The local cloning step has a sharp characteristic barrier

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p1f.md)

*Context.* In the [prime-group proof](02-prime-groups.md) a column of the marker complex with column cap $`b`$ (at most $`b`$ of the rows may use that column) is replaced by $`b`$ clone columns of cap one, through a chain map sending a simplex to a weighted sum of its *lifts* (injective assignments of clone slots to its vertices in that column), with weights in $`\mathbb F_p`$. The chain-map identity for deleting a vertex and preservation of augmentation are exactly the conditions (i)–(ii) below. The prime proof uses uniform weights, which need $`b<p`$.

**Proposition.** Let $`n>b\ge1`$ and let $`\mathbb K`$ be a field of characteristic $`p>0`$. Call a *coherent system* an assignment of weights $`w(\varphi)\in\mathbb K`$ to all injections $`\varphi:F\to[b]`$, $`F\subseteq[n]`$, $`|F|\le b`$, such that (i) the empty injection has weight $`1`$ and (ii) for every such $`\varphi`$ and every row $`v\notin F`$ with $`|F|<b`$, $`w(\varphi)=\sum_{\psi}w(\psi)`$ over the injections $`\psi:F\cup\{v\}\to[b]`$ extending $`\varphi`$. A coherent system exists if and only if $`b<p`$.

This is a barrier for one proof technique (local cap-one cloning of a single column over $`\mathbb F_p`$), not a statement about colorful partitions.

5 December 2026. A short algebraic obstruction to extending the prime-count cloning argument by tweaking the averaging weights. It applies to arbitrary signed weights, with no row-symmetry assumption.

Let n>b≥1. For each F⊂[n] with |F|≤b, suppose one assigns formal weights over a field of characteristic p to the injections F→[b]. Require the empty injection to have weight one, and require that restricting to a subface sums the weights of all extensions (the property used by the face-by-face cloning chain lift). Then such a system exists **if and only if b<p**.

If b<p, the uniform weights are well defined: the number of injections, a falling factorial, is a unit. Equal extension counts give the marginal identities. (Explicitly $`w(\varphi)=1/(b)_{|F|}`$ with $`(b)_j=b(b-1)\cdots(b-j+1)`$; each $`\varphi`$ has $`b-|F|`$ extensions, and $`(b-|F|)/(b)_{|F|+1}=1/(b)_{|F|}`$.)

Suppose b≥p. Choose any set F₀ of b−p rows and a fixed injection φ₀ of nonzero weight. Such an injection exists since the total weight over F₀ is one (iterate (ii) from the empty injection). Condition on it by dividing every extension weight by its weight. The marginal identities now give a coherent normalized system for injections of subsets of at most p of the remaining n−b+p rows into the remaining p clone slots. There are strictly more than p remaining rows.

Fix one clone slot. In each p-row set every full injection uses the slot exactly once. By the marginal identities, the sum of the singleton weights for that slot over every p-row set is one. (For a $`p`$-row set $`R`$ the normalized full injections are the bijections $`R\to`$ slots and their weights sum to one; grouping them by the row sent to the fixed slot $`s`$, the bijections with $`v\mapsto s`$ sum to the weight of the singleton $`\{v\mapsto s\}`$, again by iterating (ii).) Comparing two p-row sets that differ by a single row shows all those singleton weights coincide. But p times their common value is zero in characteristic p, a contradiction.

Thus the prime proof cannot be extended to larger row sets with cap b≥p by any coherent local signed reweighting into exactly b cap-one clones, even before equivariance is considered. This does not rule out using extra clones, mixing original columns, or another geometric construction.

## Prior work and what is new

The uniform weights are the standard averaging over falling factorials; the obstruction is an elementary counting argument in characteristic $`p`$. No earlier statement was searched for beyond the sources listed in the [report](../../review/reports/p1f.md); no priority claim. Its role is to explain why the [prime-group cloning lemma](02-prime-groups.md) does not extend directly to composite counts.

## Reproducibility

No computation is used.
