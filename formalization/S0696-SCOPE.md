# S0696 formalization scope

Status: 🟡 manuscript §2 is fully verified: both unique-sum cases, the complete cyclic Gray ordering, middle deletion, the odd mixed cycle, arbitrary-summand uniqueness, and exact integer/modular `B`/`C` cardinalities. The tagged tripartite semantics, ordered-triangle classifier, all actual cyclic links, exact vertex count `n_D = 3(2D+1)^(D−1)`, exact edge count `e_D = 3(2D+1)^(D−1)(D!−1)`, arbitrary-tag triangle normalization, exact graph-triangle count `f_D = 2(2D+1)^(D−1)(D!−1)`, global connectedness for `D ≥ 4`, opposite two-triangle orientation at every arbitrary edge, `CliqueFree 4`, the exact Euler/genus algebra, and the explicit base-family ranked bound `n_D² exp(−4(1+log 3) log n_D/log log n_D) ≤ e_D` for `D ≥ 8` are also checked. All-order connected cyclic flag density is also checked. Topological flag-surface assembly, connected sums, and prescribed-genus constructions remain open.

## Checked statements

`KiwiLean/S0696/UniqueSums.lean` defines `permVec σ j = (σ j).val + 1` for an actual `Equiv.Perm (Fin D)`, together with integer `normSq`, `dot`, `NormalSwap`, and `SkipCycle`. A normal swap exchanges values `a` and `a+1` at two distinct coordinates and leaves every other coordinate unchanged. A skipped cycle at distinct coordinates `r,u,t` has, for `0 < a`,

```text
b r = a,     c r = a + 1
b u = a + 2, c u = a
b t = a + 1, c t = a + 2
```

and agrees at every other coordinate.

The module proves:

- `permVec_normSq`: every permutation vector has the same squared norm, computed by reindexing with the permutation.
- `normSq_add_add_normSq_sub` and `dot_add_sub`: the exact parallelogram and orthogonality identities.
- `normalSwap_normSq_sub` and `skipCycle_normSq_sub`: the two differences have squared norms two and six respectively.
- `coord_bounds_of_normSq_eq_two` and `coord_bounds_of_normSq_eq_six`: the corresponding coordinate bounds `[-1,1]` and `[-2,2]`.
- `permVec_injective`: the permutation-vector representation is injective.

The main theorems `unique_sum_of_normalSwap` and `unique_sum_of_skipCycle` state that if `p,q,b,c` are actual permutation vectors, `b,c` form either specified move, and `p+q = b+c`, then

```text
(p = b ∧ q = c) ∨ (p = c ∧ q = b).
```

For a normal swap, equal permutation norms and the parallelogram identity give `normSq (p-q) = 2`. Coordinatewise parity confines the difference to the swap coordinates, and `dot (p+q) (p-q) = 0` forces opposite signs. For a skipped cycle, the squared norm is six. Parity gives values `±1` at `r,t` and even values in `{-2,0,2}` elsewhere. The remaining squared mass isolates exactly one coordinate `k` with difference `±2`. Orthogonality and injectivity of `permVec` force `k = u` and leave only the two sign patterns `d = b-c` and `d = -(b-c)`. Solving the sum and difference equations gives exactly the two indicated orders. No Gray ordering or surface object is assumed.

### Modular no-carry and tripartite semantics

`KiwiLean/S0696/Modular.lean` defines `modVec` and `permVecMod`. Since every coordinate of a sum of two permutation vectors lies in `[2,2D]`, two such sums have coordinate difference strictly bounded by `2D+1`. `permVecMod_add_eq_iff` therefore proves that equality modulo `2D+1` is equivalent to literal integer equality. `unique_sum_mod_of_normalSwap` and `unique_sum_mod_of_skipCycle` transfer both unique-sum conclusions to modular sums and to equality of the underlying permutations.

The module also defines `coordSum`, `permSum`, and proves `coordSum_permVecMod` by permutation reindexing. Its `Vertex` structure has a separate `A`, `B`, or `D` tag, a coordinate vector, and the corresponding exact sum constraint `0`, `permSum`, or `2 * permSum`. `tripartiteAdj` implements the three oriented edge formulas from manuscript §3 in both directions, with distinct tags keeping the classes separate even when their coordinates coincide. `tripartiteGraph` packages this relation as a `SimpleGraph` and proves symmetry and irreflexivity. This is the vertex/edge semantics only; no Gray set `B`, cycle set `C`, triangle classification, or link statement is assumed.

### Explicit deleted-middle witness

`KiwiLean/S0696/Cycle.lean` proves `exists_normal_pair_skipCycle`. For every natural `a > 0` with `a+2 ≤ D`, it chooses coordinates of values `a,a+1,a+2`, the identity as `middle`, and the two coordinate transpositions as `left` and `right`. It proves `NormalSwap (permVec middle) (permVec left)` and `NormalSwap (permVec middle) (permVec right)`, with adjacent-value parameters `a` and `a+1`, and proves `SkipCycle (permVec right) (permVec left)`. Deleting the middle therefore leaves precisely the skipped endpoint move analyzed above. The lemmas `ne_of_normalSwap` and `ne_of_skipCycle` prove that both move types have distinct endpoints. This constructs the local three-permutation pattern only; it does not by itself delete the middle of the full ordering.

### Complete cyclic Gray ordering

`KiwiLean/S0696/Gray.lean` defines an explicit adjacent-position relation `AdjSwap`, recursive insertion blocks, alternating block orientations, and the resulting `gray` list. The development proves every consecutive insertion is an adjacent swap, handles alternating block boundaries, and proves the closing seam by two-step induction on the even number of blocks. For every input list `l`, `gray_perm_permutations'` proves that `gray l` is permutation-equivalent to mathlib’s complete permutation list. Consequently `mem_gray_iff`, `nodup_gray`, and `length_gray` give exact membership, nonduplication when `l` is nodup, and length `l.length!`. `adjChain_gray` proves every consecutive pair is an `AdjSwap`, and `cyclicAdjSwap_gray` proves the same for the closing pair whenever `l.length ≥ 2`.

`KiwiLean/S0696/Inverse.lean` turns a nodup list `l` containing every `Fin D` into an actual `Equiv.Perm (Fin D)` using `List.Nodup.getEquivOfForallMemList`. Its inverse permutation vector satisfies the definitional formula `listVector_apply`: the entry at `x` is `l.idxOf x + 1`. The index lemmas for adjacent list swaps prove `normalSwap_listVector`: every adjacent-position swap becomes a `NormalSwap` of inverse permutation vectors, with the two vector entries given by consecutive positions and every other coordinate unchanged. `listVector_injective` proves that this representation loses no list information.

The total map `vectorOfList` packages the proofs for members of `gray (List.finRange D)`, and `grayVectors D` maps the complete Gray list to actual permutation vectors. The final theorems are:

- `adjChain_grayVectors D`: every consecutive pair is a `NormalSwap`;
- `nodup_grayVectors D`: all vectors are distinct;
- `length_grayVectors D`: there are exactly `D!` vectors;
- `cyclicNormalSwap_grayVectors D`: for `D ≥ 2`, the closing pair is also a `NormalSwap`.

Thus the full cyclic adjacent-value Gray ordering required by manuscript §2 is verified.

### Middle deletion and exact adjacent sums

`KiwiLean/S0696/Delete.lean` first proves `doubleAdjSwap_skipCycle`: the three list patterns `pre++x::y::z::post`, `pre++x::z::y::post`, and `pre++z::x::y::post` give two normal moves and the exact endpoint `SkipCycle`. `take_three_gray_cons` exposes this pattern at the head of every Gray list with at least three entries. `deletedGrayVectors_spec` packages the resulting decomposition: the original starts `v0,v1,v2`, deletion of index one gives `v0,v2`, the first two original moves are normal, and `v0,v2` is the required skipped move.

For `D ≥ 3`, `adjChain_deletedGrayVectors` proves that every consecutive pair in the deleted list satisfies `GrayMove = NormalSwap ∨ SkipCycle`, while `cyclicGrayMove_deletedGrayVectors` proves that the closing pair is still a normal swap. `nodup_deletedGrayVectors` and `length_deletedGrayVectors` prove distinctness and exact length `D!−1`; `odd_length_deletedGrayVectors` proves that this length is odd.

Cyclic indices use `cycleVec`, `next`, and `cycleSum`. `grayMove_cycleVec` discharges every index through either the consecutive chain or the closing seam. `cycleSum_unique` proves the strong arbitrary-summand statement: for any actual permutation vectors `p,q`, equality with an adjacent sum forces exactly `(p,q) = (bᵢ,bᵢ₊₁)` or `(bᵢ₊₁,bᵢ)`. `cycleSum_injective` excludes both duplicate and reversed sums, using nonduplication and the absence of two-cycles in `next` when `D ≥ 3`. Consequently `deletedCycleSumSet D` has cardinality exactly `D!−1`.

The modular development proves injectivity of individual permutation vectors and adjacent sums modulo `2D+1`. `modCycleSum_unique` transfers the arbitrary-summand representation theorem to `ZMod (2D+1)`. `deletedModGraySet D` and `deletedModCycleSumSet D` therefore both have exactly `D!−1` elements. This completes the combinatorial content of manuscript §2, including `|B| = |C| = d` and the stronger unique-sum assertion.

### Actual graph and ordered-triangle classification

`KiwiLean/S0696/Surface.lean` instantiates the tripartite relation with the verified deleted Gray set and deleted adjacent-sum set, defining `s0696Graph D`. It proves the exact coordinate-sum constraints for cycle vertices and adjacent-sum vertices, and packages an `OrderedTriangle` as an `A` coordinate together with indices `i,j` determining its `B` and `D` neighbors. The lemmas `orderedTriangle_ab_adj` and `orderedTriangle_ad_adj` prove the two defining edges.

The main classifier `orderedTriangle_adjacencies_iff` proves that all three adjacencies hold if and only if there is an index `k` such that either `(i,j,k) = (j,j,next j)` or `(i,j,k) = (next j,j,j)`. In the forward direction, the `B`–`D` edge gives a modular permutation-vector sum equal to the adjacent sum at `j`; `modCycleSum_unique` forces the two indicated orders, and modular injectivity transfers the equalities back to indices. The reverse direction constructs the missing `B`–`D` edge directly from `cycleSum` and modular addition. This classifies triangles in the ordered `A,B,D` representation; arbitrary vertex triangles, links, and surfaces are still separate obligations.

### Actual cyclic links at `A`-vertices

`KiwiLean/S0696/Links.lean` first simplifies the ordered-triangle classifier to the exact index rule `i = j ∨ i = next j`. `exists_orderedTriangle_of_adj` normalizes any adjacent triple with tags `A,B,D` to this representation. The abstract `ALinkGraph d` has two copies of `Fin d`; its only edges join `.inl i` to `.inr j` under that rule.

The alternating list `B₀,D₀,B₁,D₁,…` is defined by `aLinkSeq` and `aLinkList`. Nonduplication follows from the disjoint two-copy sum type, while `List.Interleaves` proves every consecutive adjacency. Explicit head/last computations prove the closing seam from the final `D` vertex to `B₀`. `aLinkWalk` packages the resulting closed list with `SimpleGraph.Walk.ofSupport`; its tail is nodup and its length is `2d`. Thus `aLinkWalk_isCycle`, `length_aLinkWalk`, and `aLinkWalk_isHamiltonianCycle` verify a single Hamiltonian `2d`-cycle for every `d ≥ 2`, and `aLinkGraph_connected` follows.

For the actual graph, `aRoot`, `aLinkBVertex`, and `aLinkDVertex` define the explicit neighbors of `Aₓ`. The key adjacency theorem `aLinkBVertex_adj_aLinkDVertex_iff` proves that `Bᵢ` and `Dⱼ` are adjacent exactly when `i = j ∨ i = next j`. `aLinkMap` maps the two abstract index copies to the actual neighbor subtype. Injectivity uses modular injectivity of individual permutation vectors and adjacent sums; surjectivity unpacks an arbitrary `A`-neighbor using the deleted-set membership characterizations. Same-tag neighbors are impossible. The resulting `aLinkIso` is a graph isomorphism onto the induced neighbor graph.

Finally, `actualALinkWalk` transfers the abstract Hamiltonian cycle through this isomorphism. `actualALinkWalk_isHamiltonianCycle`, `actualALinkWalk_length`, and `induced_aNeighborGraph_connected` prove that every actual `A`-vertex link is one connected cycle of length exactly `2d`, where `d = D!−1`. This is the complete `A`-link statement, not yet the corresponding `B`- or `D`-link development or a global surface construction.

### Actual cyclic links at `D`-vertices

`KiwiLean/S0696/DLinks.lean` reuses the same abstract `ALinkGraph` and Hamiltonian walk. At `Dᵧ`, its explicit neighbors are `Bᵢ` with coordinate `y−bᵢ` and `Aⱼ` with coordinate `y−cⱼ`; `coordSum_sub` and the verified layer-sum formulas prove that these coordinates have the required layers. The root adjacency proofs are direct additive-group calculations.

For a `Bᵢ`–`Aⱼ` edge, the backward-difference equation is `y−bᵢ = (y−cⱼ)+bₖ`, which rearranges to `cⱼ = bᵢ+bₖ`. Thus `modCycleSum_unique` gives exactly `i = j ∨ i = next j`; the reverse direction constructs the edge from the two consecutive-sum orientations. This proves `dLinkBVertex_adj_dLinkAVertex_iff` without assuming any forward `A`-root representation.

`dLinkMap` sends the two abstract index copies to these actual `B`/`A` neighbors. Injectivity uses `sub_right_inj` followed by modular vertex/sum injectivity, and surjectivity unpacks an arbitrary `D`-neighbor and solves `y = z+b` or `y = z+c` as `z = y−b` or `z = y−c`. Same-tag adjacency is impossible. The resulting `dLinkIso`, `actualDLinkWalk_isHamiltonianCycle`, `actualDLinkWalk_length`, and `induced_dNeighborGraph_connected` prove that every actual `D`-vertex link is one connected cycle of length exactly `2d`.

### Actual cyclic links at `B`-vertices and unified local closure

`KiwiLean/S0696/BLinks.lean` handles the remaining tag. At `Bᵧ`, the explicit neighbors are `Aᵢ` with coordinate `y−bᵢ` and `Dⱼ` with coordinate `y+bⱼ`. An `Aᵢ`–`Dⱼ` edge gives `y+bⱼ = (y−bᵢ)+cₖ`, hence `cₖ = bᵢ+bⱼ`. Modular unique sums therefore prove `bLinkAVertex_adj_bLinkDVertex_iff`: the edge holds exactly when `next i = j ∨ next j = i`, the bipartite double cover of the original `d`-cycle.

The abstract `BLinkGraph` uses two index copies with precisely that consecutive-index relation. Its explicit list is `R ++ map linkSwap R`, where `R` alternates tags by index parity. Index preservation and tag swapping prove nonduplication. Internal chains follow from parity and `next`; oddness of `d` proves both the join `A₍d−1₎ → D₀` and the final seam `D₍d−1₎ → A₀`. The resulting `bLinkWalk` has nodup tail and length `2d`, so `bLinkWalk_isHamiltonianCycle` and `bLinkGraph_connected` verify a single cycle, using oddness essentially rather than assuming it.

For the actual graph, `bLinkMap` sends the abstract copies to the explicit `Aᵢ`/`Dⱼ` neighbors. Injectivity uses subtraction/cancellation and modular vertex injectivity; surjectivity solves the root-edge equations for an arbitrary `A` or `D` neighbor. `bLinkIso` packages the graph isomorphism, and `actualBLinkWalk_isHamiltonianCycle`, `actualBLinkWalk_length`, and `induced_bNeighborGraph_connected` transfer the cycle using `odd_length_deletedGrayVectors`.

Finally, `s0696_induced_neighborSet_hamiltonianCycle` cases on an arbitrary vertex tag and packages the three actual walks. For every `D ≥ 3` and every vertex `v`, it produces a Hamiltonian cycle in the induced open-neighborhood graph of `v` with length exactly `2(D!−1)`. This is the complete local cyclic-neighborhood statement for the constructed graph.

### Exact coordinate-layer and total vertex counts

`KiwiLean/S0696/Counts.lean` defines `coordWithSum D M s` as the subtype of coordinate vectors with sum `s`. For a successor dimension `n+1`, `coordWithSumSuccEquiv` restricts to the first `n` coordinates; its inverse uses `Fin.snoc` to append the uniquely determined last coordinate `s − ∑ i, f i`. `Fin.sum_univ_castSucc` proves both inverse identities. Consequently, for positive `M`, `card_coordWithSum` proves that every fixed-sum layer has exactly `M^(D−1)` elements. The positivity hypothesis is necessary because `ZMod 0 = ℤ` is infinite.

`vertexEquiv` identifies the tagged `Vertex D M` type with the sigma type of its three fixed-sum layers. After explicit finite instances for `LayerTag`, the fixed-sum subtypes, and vertices, `card_vertex` computes `Fintype.card (Vertex D M) = 3 * M^(D−1)`. `card_s0696Vertex` and `card_s0696Graph_vertex` specialize this to the ranked modulus `2D+1`, proving the exact total `n_D = 3L` with `L = (2D+1)^(D−1)` for every `D ≥ 3`.

### Surviving unit differences and global connectedness

`KiwiLean/S0696/Connected.lean` first defines `GraySwapPair`, two Gray lists differing by swapping their first two entries. For distinct `r,u`, the direct and swapped inverse vectors have values `1,2` and `2,1` at those coordinates and agree elsewhere, so their difference is exactly `eᵤ−eᵣ`. Two distinct valid `rest` lists give disjoint pairs. Since `deletedGrayVectors` erase only index one, `mem_eraseIdx_or_eq_getElem` shows that any original Gray vector is either retained or equals that single erased entry; consequently at least one complete pair survives. `exists_surviving_mod_unit_difference` transfers the surviving unit difference to `ZMod (2D+1)` for every `D ≥ 4`.

For zero-sum generation, `zero_sum_eq_sum_unit_sub` uses the last coordinate as pivot and proves `x = ∑ᵢ xᵢ • (eᵢ−e_last)`, with each scalar represented by `ZMod.val`. Thus every zero-sum vector belongs to `grayDiffClosure`, the additive subgroup generated by surviving Gray differences. `coordSum_eq_zero_of_mem_grayDiffClosure` proves that all closure elements remain zero-sum.

`DiffReach` packages reachability between `Aₓ` and `Aₓ₊z`. A generator `p−q` gives the explicit two-edge path `Aₓ → Bₓ₊ₚ → Aₓ₊ₚ₋q`; closure induction handles zero, addition, and negation by reflexivity, concatenation, and reversal. Therefore `aRoot_reachable_aRoot` connects any two `A` vertices using the displacement `y−x`. Nonempty deleted Gray and cycle-sum sets provide an `A` neighbor for every `B` or `D` vertex, and `exists_aRoot_reachable` packages those attachments. The final `s0696Graph_connected` theorem proves global connectedness for every `D ≥ 4`.

### Exact edge count

`KiwiLean/S0696/EdgeCounts.lean` applies `SimpleGraph.Walk.IsHamiltonianCycle.length_eq` to each actual neighbor walk. Together with `actualALinkWalk_length`, `actualBLinkWalk_length`, and `actualDLinkWalk_length`, this proves that every root neighbor subtype has cardinality exactly `2(D!−1)`. `degree_aRoot`, `degree_bRoot`, and `degree_dRoot` convert these subtype cardinalities to `SimpleGraph.degree`, and `degree_s0696Graph_vertex` packages all three tags.

Finally, `SimpleGraph.sum_degrees_eq_twice_card_edges` gives `∑ᵥ degree v = 2 * #edges`. Rewriting every degree as `2(D!−1)` and using `card_s0696Graph_vertex` and `length_deletedGrayVectors` proves `card_edge_s0696Graph`: the graph has exactly `3(2D+1)^(D−1)(D!−1)` edges, namely `e_D = 3Ld`.

### Arbitrary triangles and exact face count

`KiwiLean/S0696/TriangleCounts.lean` represents an unordered graph triangle directly as a member of `SimpleGraph.cliqueFinset 3`. The lemma `adj_tag_ne` excludes every same-tag edge. Starting from mathlib’s `is3Clique_iff`, `exists_validOrderedTriangle_of_is3Clique` cases on all 27 tag triples: the 21 repeated-tag cases are contradictory, and the six remaining orders are normalized by `exists_orderedTriangle_of_adj` with the appropriate adjacency symmetries. Thus every arbitrary-tag 3-clique is exactly `orderedTriangleFinset` of a valid ordered triangle.

The map is injective, not merely surjective. Membership in the unordered triple and the distinct `A`/`B`/`D` tags force the three ordered vertices to agree; `modCycleVec_injective` and `modCycleSum_injective` then force the indices to agree. `validOrderedTriangleCliqueEquiv` packages the resulting bijection with the clique subtype, and `is3Clique_iff_exists_validOrderedTriangle` gives the corresponding no-accidental-triangle characterization.

For counting, `validOrderedTriangleParamsEquiv` identifies a valid ordered triangle with `(x,j,sign)`, where `x` is an arbitrary zero-sum coordinate vector, `j` is the cycle-sum index, and the Boolean sign chooses `i = j` or `i = next j`. The two choices are disjoint because `next_ne_self` follows from `next_next_ne_self` and the verified lower bound `3 ≤ d`. The fixed-sum layer count therefore gives `L × d × 2` valid ordered triangles. Finally, `card_cliqueFinset_s0696Graph` transfers this through the clique equivalence and `length_deletedGrayVectors`, proving exactly `f_D = 2(2D+1)^(D−1)(D!−1) = 2Ld` for every `D ≥ 3`. This is the exact graph 3-clique count; it does not by itself assemble a flag surface or prove orientability.

### Root-edge orientability

`KiwiLean/S0696/Orientability.lean` defines the cyclic predecessor `prev`, proves `next_prev` and `prev_next`, and assigns each valid ordered triangle a Boolean sign. `OrientedEdge` records the three directed edges induced by the forward color order `A,B,D` or its reverse. At an `A–D` root edge, `ad_edge_orientation_root` proves that exactly `(x,j,j)` and `(x,next j,j)` are incident, with opposite orientations. At an `A–B` root edge, `ab_edge_orientation_root` proves the same for `(x,i,i)` and `(x,prev i,prev i)`, using `next_prev` to identify their `B` vertices. At a `B–D` root edge, `bd_edge_orientation_root` constructs the forward triangle with `A = y−b_(prev k)` and the backward triangle with `A = y−b_(next k)`, both with `B = y` and `D = y+b_k`. Their shared-edge equations give `c_j = b_i+b_k`; `modCycleSum_unique` then excludes every other incident triangle. These are complete root-edge statements, including uniqueness and opposite induced directions; arbitrary-endpoint packaging and topological surface assembly remain separate.

### Arbitrary-edge orientability, dimension, and genus algebra

The root theorems are transferred to arbitrary endpoints by unpacking each actual adjacency into its deleted Gray vector or cycle-sum index. `ad_edge_orientation`, `ab_edge_orientation`, and `bd_edge_orientation` handle the three color orders, while `edge_orientation_swap` handles their reversals. The unified `s0696_edge_orientation` cases on all nine tag pairs and proves that every graph edge has exactly two incident valid triangles, opposite induced directions, and no third incident triangle.

`KiwiLean/S0696/Flag.lean` proves `s0696_cliqueFree_four`. Mathlib’s `card_eq_four` supplies four distinct vertices and all six adjacencies; `adj_tag_ne` makes every repeated tag contradictory, so no four-clique exists in the tripartite graph. `s0696_combinatorial_surface_data` packages this dimension bound with global connectedness, the Hamiltonian cycle in every actual induced neighbor graph, and arbitrary-edge orientability. This is checked combinatorial surface data, not a proof of a topological homeomorphism or flag-clique-complex assembly.

`KiwiLean/S0696/Genus.lean` proves the Euler algebra `(2 − (3L − 3Ld + 2Ld))/2 = 1 + (1/2)L(d−3)` and, using `length_deletedGrayVectors` and the factorial cast, `s0696_genus_factorial_formula` with exact right-hand side `1 + (1/2)(2D+1)^(D−1)(D!−4)`. This verifies the genus arithmetic arising from the checked `n_D,e_D,f_D`; it does not independently assert the topological Euler characteristic of an assembled surface.

### Explicit base-family density bound

`KiwiLean/S0696/Density.lean` proves a fully explicit quantitative estimate, not merely an asymptotic assertion. `s0696_exp_density_factor` identifies `exp(−(1+log 3)D)` with `((3e)^D)⁻¹`. Stirling’s global lower bound and `1 ≤ √(2πD)` give `(D/e)^D ≤ D!` in `s0696_factorial_lower`. For `D ≥ 4`, deletion gives `D!/2 ≤ D!−1`, while `(2D+1)^(D−1) ≤ (3D)^(D−1)`. After clearing the positive inverse, the core inequality reduces to `3(3D)^(D−1) ≤ (3D)^D/2`, which follows from `D ≥ 2`.

The final `s0696_density_exp_bound_counts` rewrites the actual vertex and edge counts and cancels one positive factor `3L`, proving for every `D ≥ 4`:

```text
n_D² * exp (−(1 + log 3) * D) ≤ e_D.
```

Thus the base family has the required `exp(−O(D))` density loss with an explicit constant.

The parameter conversion is also checked. `s0696_log_le_half` proves `log D ≤ D/2` using `log √D ≤ √D−1` and `√D ≤ D/4+1`. Together with `log 3 ≤ D/2`, this gives `log(3D) ≤ D`. The exact count then yields `(D−1)log D ≤ log n_D ≤ D²`, and `s0696_parameter_log_bound` concludes `D log log n_D ≤ 4 log n_D` for `D ≥ 8`. A separate positivity lemma proves `1 < log n_D`, so division by `log log n_D` is valid. Combining this with the explicit density estimate and exponential monotonicity proves `s0696_density_ranked_exp_bound_counts`:

```text
n_D² * exp (−4(1 + log 3) * (log n_D / log log n_D)) ≤ e_D   (D ≥ 8).
```

This is the claimed `log n / log log n` scale on the base family with fully explicit constants. Padding to every order and prescribed-genus constructions are separate.

### Generic stellar edge subdivision

`KiwiLean/S0696/Stellar.lean` defines `stellarGraph G u v` on `Option α`: it deletes the edge `uv`, inserts `none`, and joins the new vertex to `u`, `v`, and every common neighbor of `u` and `v`. When those common neighbors are exactly two distinct vertices `x,y`, the new neighborhood is proved to be exactly `{some u, some v, some x, some y}`, so the inserted degree is four. Separate old-neighborhood formulas prove that endpoint degrees are unchanged, the degrees of `x,y` increase by one, and every other old degree is unchanged. The degree-sum theorem then gives the exact identity `edges(stellarGraph G u v) = edges(G) + 3`.

If `x,y` are nonadjacent, the four neighbors of `none` induce only the four-cycle `u-x-v-y-u`; the formal `not_triangle_of_stellarAdj_none` lemma excludes a triangle among them. Together with projection of every `some`-only four-clique back to `G`, this proves `cliqueFree_four_stellar`: `CliqueFree 4` is preserved. These are combinatorial subdivision theorems; cyclic-link preservation is proved separately below, while topological-homeomorphism preservation remains open.

`KiwiLean/S0696/StellarS0696.lean` adapts the verified base-family triangle census to this construction. `s0696_stellar_data` uses `s0696_edge_orientation`, third-vertex extraction from three-cliques, and `exists_validOrderedTriangle_of_is3Clique` to prove that every base edge has exactly two distinct common neighbors, that they are nonadjacent by `CliqueFree 4`, and that no third common neighbor exists. `s0696_stellar_counts` packages the resulting degree-four, exact `+3` edge-count, and `CliqueFree 4` conclusions for one subdivision of every `s0696Graph D` edge when `D ≥ 3`. The iteration is also checked. `Nest α k` adds `k` nested `Option` layers, and `nestGraph G u v k` repeatedly subdivides the edge from the newest vertex to the lifted fixed endpoint `u`. `stellarEdgeData_none_right` proves that this newest-to-fixed edge inherits exactly the two lifted opposite vertices as its common pair, so `stellarEdgeData_nest` maintains the construction invariant indefinitely. `card_nest`, `card_edgeFinset_nestGraph`, and `cliqueFree_four_nestGraph` prove exactly `n+k` vertices, `e+3k` edges, and preserved `CliqueFree 4`. Finally, `s0696_nestGraph_counts` specializes these formulas to every S0696 base edge and every `k`. This is unlimited combinatorial padding with flagness; cyclic-link preservation is proved below, while homeomorphism type remains open.

### All-order connected flag density

`KiwiLean/S0696/Order.lean` defines `s0696N D = 3(2D+1)^(D−1)` and proves `m < s0696N m` for positive `m`. A `Nat.findGreatest` argument therefore needs no monotonicity hypothesis: for any `D₀ ≥ 4` and `n ≥ s0696N D₀`, `exists_s0696N_interval` obtains `d ≥ D₀` with `s0696N d ≤ n < s0696N (d+1)`. The explicit ratio estimate `s0696N (D+1) ≤ 9D*s0696N D` is proved using `(1+2/(2D+1))^D ≤ exp(2D/(2D+1)) ≤ exp 1 < 3`. Elementary power bounds also give `9D ≤ s0696N D` and `16 ≤ s0696N D` for `D ≥ 4`.

`KiwiLean/S0696/PaddingDensity.lean` proves the quantitative interval estimate. If `8 ≤ D` and `s0696N D ≤ n < s0696N (D+1)`, then `n < (s0696N D)²`, and writing `L = log(s0696N D)` gives `2 ≤ L` and `L/(2 log L) ≤ log n/log log n`. The existing parameter bound yields `D ≤ 8 log n/log log n`. The additional factor `81D²` arising from the interval ratio is absorbed by `16 log n/log log n`, using `log 81 ≤ D` and `log D ≤ D/2`. The resulting fully explicit inequality is

```text
n² exp (−(8(1+log 3)+16) * (log n/log log n))
  ≤ (s0696N D)² exp (−(1+log 3)D).
```

`reachable_stellar_some` lifts old walks by reflexive-transitive-closure induction, replacing a removed edge by the two-edge path through `none`; `connected_stellar` and `connected_nestGraph` therefore preserve connectedness. Finally, `s0696_all_order_flag_density` combines the interval, an explicit zero-coordinate ordered-triangle edge, the nested counts, connectedness, the base density estimate, and the padded real inequality. For every `n ≥ s0696N 8`, it exhibits a connected `n`-vertex `CliqueFree 4` graph with

```text
n² exp (−(8(1+log 3)+16) * (log n/log log n)) ≤ edges.
```

This is a complete all-order connected flag-graph density theorem. The theorem has since been strengthened with `AllLinkCycles` for the exhibited padded graph, so every open neighborhood is also proved to have a Hamiltonian cycle and induced degree two.

### Cyclic-link preservation under stellar subdivision

`KiwiLean/S0696/StellarLinks.lean` defines `neighborLink G v` as the graph induced by the open neighborhood of `v`. For one stellar subdivision, `exists_hamiltonianCycle_stellar_none` constructs the explicit walk `u-x-v-y-u` in the new vertex's link. It proves this walk is a Hamiltonian four-cycle using tail-path and length criteria, and separately computes all four link neighborhoods to prove `IsCycles`; the removed `uv` edge and the nonedge `xy` exclude the two possible chords. Thus the new link is verified to be an actual induced four-cycle, not merely a walk with possible chords.

For an old common neighbor `x`, the module defines the ordinary edge-subdivision graph `segmentGraph` and proves that subdivision preserves preconnectedness and `IsCycles`. An explicit equivalence `commonLinkIso` identifies the subdivided old link at `x` with the new induced link at `some x`: the inserted vertex replaces the removed edge between the two stellar endpoints, while every other old neighbor is lifted by `some`. Transfer across this isomorphism gives `commonLink_preconnected_isCycles`, and `exists_hamiltonianCycle_commonLink` then produces a Hamiltonian cycle. The module also proves `exists_hamiltonianCycle_of_preconnected_isCycles`: in a finite preconnected `IsCycles` graph, mathlib's connected-component cycle decomposition covers the whole vertex set, and the support characterization upgrades that cycle to a Hamiltonian cycle. At a stellar endpoint, `endpointLinkIso` replaces the other endpoint in the old link by the inserted vertex and lifts every other neighbor by `some`; this is a graph isomorphism, not merely a degree estimate. At an unaffected old vertex, `unaffectedLinkIso` similarly identifies the old and new induced links. The invariant `AllLinkCycles G` packages, for every vertex, a Hamiltonian cycle in its induced link together with `IsCycles`, thereby excluding both disconnected components and chords. `linkCycleData_of_iso` transports this full invariant across graph isomorphisms, with a custom `HamiltonianCycle` predicate isolating decidable-equality instance reconciliation.

The one-step theorem `allLinkCycles_stellar` handles the inserted vertex, both endpoints, both common neighbors, and all unaffected vertices. `allLinkCycles_nestGraph` iterates it through the nested-Option construction. For the base family, early cyclic-predecessor lemmas prove that every abstract `ALinkGraph` and `BLinkGraph` neighborhood is an explicit two-element set; `isCycles_aLinkGraph` and `isCycles_bLinkGraph` therefore prove induced degree two. Graph-isomorphism transfer gives `induced_aNeighborGraph_isCycles`, `induced_dNeighborGraph_isCycles`, `induced_bNeighborGraph_isCycles`, and the unified `s0696_induced_neighborSet_isCycles`. Combining these with the existing Hamiltonian walks proves `s0696_allLinkCycles`, and `s0696_nestGraph_allLinkCycles` specializes the iteration to every S0696 base edge and every padding count.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0696.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `UniqueSums.lean`, `Modular.lean`, `Cycle.lean`, `Gray.lean`, `Inverse.lean`, `Delete.lean`, `Surface.lean`, `Links.lean`, `DLinks.lean`, `BLinks.lean`, `Counts.lean`, `Connected.lean`, `EdgeCounts.lean`, `TriangleCounts.lean`, `Orientability.lean`, `Genus.lean`, `Flag.lean`, `Density.lean`, `Order.lean`, `PaddingDensity.lean`, `Stellar.lean`, `StellarLinks.lean`, and `StellarS0696.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints 213 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound` (with some definitional reports using only a subset).

## Outstanding ranked scope

The actual tripartite graph is defined, its ordered `A,B,D` triangles are classified, every actual base vertex link is proved to be a single induced `2d`-cycle, its vertex, edge, and graph-triangle counts are exactly `3L`, `3Ld`, and `2Ld`, arbitrary-tag triangle normalization is proved, and it is connected for `D ≥ 4`. Arbitrary-edge orientability, `CliqueFree 4`, the exact genus algebra, the explicit base-family density bound, unlimited combinatorial stellar padding with exact `n+k`/`e+3k` counts, connectedness and flag preservation, and the explicit all-order density bound with constant `8(1+log 3)+16` are proved. Every base and padded open neighborhood now has both a Hamiltonian cycle and induced degree two: the new link, common-neighbor links, endpoint replacement links, and unaffected links are all covered, and the result is iterated for every padding count. Thus `s0696_all_order_flag_density` exhibits connected cyclic `CliqueFree 4` graphs of every sufficiently large order with the explicit density bound. Homeomorphism preservation for the iterated family, topological flag-surface assembly, connected sums, every orientable/nonorientable genus, and the prescribed-genus quantitative asymptotics remain unformalized, so no full ranked closure is claimed.
