> **ID:** `Wave 47.5` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/358849)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-grouping-one-scattered.py`](checks/check-grouping-one-scattered.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Minimum-swap grouping is NP-complete with one scattered symbol

**Strengthening of [DSM, MathOverflow 358849 (2020)](https://mathoverflow.net/questions/358849/minimum-number-of-swaps-needed-to-group-a-sequence).** Swaps may exchange any two positions, not just neighbors. The decision problem is NP-complete even if all but one symbol already occur in a single contiguous block. For a fixed number of symbols it is fixed-parameter tractable. This note does not claim novelty for unrestricted NP-hardness: [public Lean PR 178043](https://github.com/lefttosolve2/open-math-agents/pull/178043) already gives a different forced-order padding reduction from fixed-target interchange distance together with an exact characterization. The restriction to a single scattered symbol is the contribution.

## Hardness with a single scattered symbol

Use strongly NP-complete 3-PARTITION, in the standard form of [Garey and Johnson, Theorem 4.3](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf): positive integers $`a_1,\ldots,a_{3m}`$ of sum $`T=mB`$, each strictly between $`B/4`$ and $`B/2`$. Let $`L=T+1`$ and $`H=L+T`$. Create a distinct symbol $`X_i`$ for each item, a filler $`F`$, and distinct guard symbols $`G_0,\ldots,G_m`$. The word is

```math
X_1^{a_1}\cdots X_{3m}^{a_{3m}}\; F^L\;
G_0^H G_1^H F^B G_2^H F^B\cdots G_m^H F^B.
```

The $`m`$ terminal $`F^B`$ segments are bins; the item prefix is the staging area. The budget is $`T`$ swaps. All symbols except $`F`$ are already in one piece, and the length is polynomial on unary 3-PARTITION instances.

If a partition exists, put the three prescribed item blocks into each bin. Exchange each item in the staging area for one $`F`$ in its designated bin; this takes exactly $`T`$ swaps. The staging area then merges with the central $`F^L`$, and all guards stay put.

Conversely, consider any grouped output reachable in at most $`T`$ swaps. Its length-$`H`$ filler block must intersect the original core $`F^L`$: otherwise its $`T+1`$ original core positions would all have to lose their filler, and a swap can remove at most one filler from a fixed set of positions. Because $`G_0^H`$ alone separates the core from all bins, no length-$`H`$ interval can meet both the core and any bin. Thus all $`T`$ filler positions in bins lose their filler. Every allowed swap must decrease the number of fillers in the bins by one; in particular each swaps a bin filler with a non-filler outside the bins, and all core positions are unchanged.

If the final filler interval started later than position one, it would occupy at least one original $`G_0`$ position (it contains the entire core and has length $`H`$). The interval cannot reach $`G_1`$, since it extends at most $`T`$ positions to the right of the core. Hence $`G_1^H`$ is unchanged, and at least one displaced $`G_0`$ is in a bin on its right while some original $`G_0`$ remains on its left. Those occurrences cannot be grouped. Therefore the filler interval begins at position one and is precisely the staging area and core. All guards are unchanged and each item block must be entirely within one of the $`m`$ bins. The $`a_i`$ bounds force exactly three per bin, giving a 3-partition.

Membership in NP follows from a swap list of length at most the input length minus one (any target anagram can be achieved by labelling equal copies and decomposing the resulting permutation). No insertion, deletion, or adjacency restriction is used.

## Exact algorithm with a fixed alphabet

For each of the $`M!`$ possible block orders, let $`d_{ab}`$ be the number of positions with input symbol $`a`$ and target symbol $`b`$, $`a\ne b`$. Put parallel directed edges $`a\to b`$ of multiplicity $`d_{ab}`$ in a balanced digraph. The interchange distance to that target is $`D-C_{\max}`$, where $`D=\sum_{a\ne b}d_{ab}`$ and $`C_{\max}`$ is the largest possible number of directed cycles in a decomposition of those edges. This equivalence is the standard interchange-distance argument of [Amir, Hartman, Kapah, Levy and Porat](https://doi.org/10.1137/080712969): a permutation matching indistinguishable copies may fix already-correct positions, and each cycle of misplaced positions is a closed sequence of mismatch edges costing its length minus one exchanges. An optimal decomposition can be taken to use simple directed cycles, since a repeated symbol in a closed walk permits splitting it. More explicitly, in any matching permutation a correctly matched position can be split off as a fixed point by shortcutting it, preserving the symbol conditions and not reducing the number of cycles.

Introduce one nonnegative integer $`x_Q`$ for each simple directed cycle type $`Q`$ on $`M`$ vertices, and maximize $`\sum_Q x_Q`$ under $`\sum_{Q\ni(a,b)}x_Q=d_{ab}`$. The dimension depends only on $`M`$; fixed-dimensional integer programming ([Lenstra, 1983](https://doi.org/10.1287/moor.8.4.538)) solves it in time $`f(M)\mathrm{poly}(N)`$, even after multiplying by $`M!`$. A choice of the optimal cycles gives the swaps. This algorithmic observation is not used for hardness.

## Scope of the novelty check

- [Arrighi et al., §6](https://doi.org/10.4230/LIPIcs.FSTTCS.2020.9) treat the classic neighboring-swap problem, a different move set.
- [Amir et al.](https://doi.org/10.1137/080712969) prove hardness of minimum arbitrary swaps for a prescribed target; that does not by itself prove hardness when block order is free or only one input symbol is scattered.
- The [public Lean target and proof metadata](https://lefttosolve.com/p/mo-358849) formalize a padding reduction to free grouping. It does not impose the single-scattered-symbol restriction. Public and internal exact-target searches did not locate the restriction. General hardness is not counted twice.
