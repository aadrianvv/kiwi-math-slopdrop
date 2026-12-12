> **ID:** `Wave 40.2` · **Category:** Self-Posed Follow-Up
> **Field:** Posets, set systems and topology · **Source Year:** —
> **Target / Source:** Self-posed
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/height_three_nci.py`](checks/height_three_nci.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Left-linear construction for all height <= 3 only (Wilhelm 2026: the counterexample lattices have height 4; Amarilli–Monet–Suciu 2024 census credited).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-40-2.md)
---

# Every lattice of height at most three has a left-linear NCI construction

**Theorem.** Every finite lattice with at least two elements whose longest chain has at most three strict steps admits a winning left-linear dot-algebra expression: the lattice minus its top can be built from principal downsets with nonzero Möbius value by adding a disjoint leaf or subtracting a contained leaf. Consequently the minimum possible height of a counterexample to either form is exactly four: the lower bound is this theorem, and Wilhelm's counterexample lattices $`P_{p,\mathfrak m}`$ have height four ($`\top`$, points, the elements $`c_{i,j,z}`$, the elements $`b_{i,j}`$, $`\bot`$; [arXiv:2608.27416](https://arxiv.org/abs/2608.27416) §2 and Cor. 8.2 for the general form, [arXiv:2608.19414](https://arxiv.org/abs/2608.19414) for the left-linear form). Those counterexamples exist by a first-moment argument and are not explicit. The algorithm is constructive and needs only a polynomial number of leaf moves.

This is a structural restriction on the unresolved minimum in [Wilhelm 2026, §9](https://arxiv.org/html/2608.27416v2#S9). The original conjecture is already false (Wilhelm, by height-four lattices).

> **Verification campaign note:** an earlier version said here that "Wave 39's separate result supplied an explicit height-four example". No such entry exists in this collection and no explicit height-four counterexample was found in the literature; the sentence was replaced. We record this as the exact structural theorem, not as another original refutation or as a numerical minimum.

## Leaf structure

The singleton convention would have empty target and is immaterial here; the two-element lattice has one non-top leaf and is immediate. Otherwise let m be the number of coatoms. Every element other than top, bottom and the coatoms is an atom, by the height hypothesis. Call such an atom *shared* if at least two coatoms lie above it, and let A be the number of shared atoms. A non-coatom atom with only one coatom above it is private to that coatom. The coatom downsets are available because their Möbius values toward the top are −1, and for each shared atom x, the Möbius value is r_x−1>0, where r_x is the number of incident coatoms. Its leaf is exactly {x,bottom}. Private atoms never need to be used as leaves. An atom that is itself a coatom is handled as a coatom.

If the bottom Möbius value is nonzero, its singleton is available. To attach a new coatom, clear the bottom and any currently held shared atoms incident to it, then add its leaf. Clearing a shared atom without the bottom just requires adding the bottom first, then subtracting the shared-atom leaf; this leaves the bottom absent. Private elements of distinct coatoms are disjoint, so the addition is legal. Once every coatom has been added, restore each missing shared atom and the bottom, using the singleton bottom as necessary. This wins left-linearly.

## Cancelled bottom as a bounded scheduling problem

Suppose the bottom Möbius value is zero. Let d(a) be the number of shared atoms below coatom a, and define w_a=d(a)−1. By the defining Möbius recursion,

```math
0 = m - 1 - \sum_x (r_x - 1),\qquad \text{hence}\qquad \sum_a w_a = A - 1.
```

If A=0 this forces m=1, and that lone coatom covers everything except the top. Assume A≥1. Each w_a is either −1 or a nonnegative integer at most A−1.

During the construction, before the next coatom is added, let U be the coatoms already added, the bottom be absent, and the number of held shared atoms be s(U)=Σ_{a∈U}w_a. At fixed U, any two held shared-atom sets of size s(U) are interchangeable: add the leaf of a desired missing atom (so the bottom enters), then subtract the leaf of an undesired held atom (so the bottom leaves). These are legal operations and do not touch any coatom or private token.

Use an ordering of the weights whose partial sums stay in [0,A−1]. Such an ordering always exists: go through the nonnegative weights, and whenever adding the next weight would exceed A−1, spend just enough of the unused −1 weights to make it fit. The necessary reduction is at most the current sum (because each nonnegative weight is at most A−1). There are enough unused −1's, since the total of all weights is A−1. At the end, any remainder of −1 steps can be added without crossing below the final sum A−1. This also handles A=1.

When the next weight is w_a, we have s(U)+d(a)=s(U∪{a})+1≤A. Thus first rearrange the held atoms to avoid the d(a) atoms incident to a. With the bottom absent, add the entire coatom leaf; no private token overlaps. The bottom is now present and there are s(U∪{a})+1≥1 shared atoms. Unless this is the last coatom, subtract any one held atom leaf, removing the bottom and restoring the invariant. For the last coatom do not subtract: s(all)+1=A, so all shared atoms and the bottom are present. All private elements and coatoms have been added and preserved. This wins with left-linear operations, as claimed.

The construction moves O(m·A+m) leaves: rearranging before one coatom needs at most A swaps. No hypothesis of gradedness, semimodularity or representability was used.

## Prior and scope

[Amarilli–Monet–Suciu](https://arxiv.org/abs/2401.16210) formulated the general problem; Wilhelm proved general counterexamples. Their Boolean-lattice one-cancellation proof uses adjacent-pair moves; it is a related approach, not the height-three left-linear scheduling argument here. Amarilli–Monet–Suciu (§7) report a brute-force check of the (left-linear) conjecture on all intersection lattices over a base set of at most five elements. *(An earlier version cited "Arévalo's finite census … through 15 elements"; no such source could be located, so the claim is withdrawn here.)* The present structural result covers arbitrary sizes under the height restriction, but does not extend that numerical lower bound for unrestricted lattices. Scoped exact-phrase, lattice-depth and paper searches did not locate the same explicit left-linear construction. This is not a priority guarantee.

## Prior work and what is new

- Problem and formulation: A. Amarilli, M. Monet, D. Suciu, *The Non-Cancelling Intersections Conjecture*, [arXiv:2401.16210](https://arxiv.org/abs/2401.16210) (2024): the conjecture, its lattice/Boolean reformulations, the case of no cancelling intersections (Fact 4.8, with a left-linear variant noted in §7), the one-zero case on Boolean lattices (Theorem 6.2), and a computer search up to base sets of size five (§7). The lattice formulation used here (leaves $`S_v`$ = principal downsets of $`v\ne\top`$ with $`\mu(v,\top)\ne0`$, target $`P\setminus\{\top\}`$; left-linear = toggle sequence) is that of H. Wilhelm, [arXiv:2608.19414](https://arxiv.org/abs/2608.19414) §3 and [arXiv:2608.27416](https://arxiv.org/abs/2608.27416) Def. 3.1.
- Counterexamples: Wilhelm, arXiv:2608.19414 (left-linear, Aug 2026) and arXiv:2608.27416 (general, Aug 2026), both on lattices of height four; his §9 asks for the smallest counterexample (by size), which remains open.
- Other sufficient conditions: M. S. Yang, *A join-tree sufficient condition for the NCI conjecture*, Zenodo [22082890](https://zenodo.org/records/22082890) (24 Aug 2026), gives a left-linear construction when the maximal non-cancelling intersections admit a join tree whose separators are non-cancelling; it does not cover height-three lattices in general (for instance a cancelled bottom used as a separator).
- What this note adds: the height $`\le 3`$ theorem (every such lattice has a winning left-linear expression, with $`O(mA+m)`$ moves), hence that height four is the minimum height of a counterexample for both forms. No earlier statement of the height-three case was found.

## Reproducibility

The proof does not depend on computation. [`checks/height_three_nci.py`](checks/height_three_nci.py) (SANITY-ONLY) runs the two constructions of the proof on every height-$`\le3`$ incidence structure with at most six coatoms (shared atoms given by sets of at least two coatoms, any two sharing at most one coatom pair, which is exactly the lattice condition; private atoms merged into their coatom), asserting legality of every disjoint union and subset complement and that the final state is $`P\setminus\{\top\}`$. Command (Python 3, standard library only): `python3 checks/height_three_nci.py`; expected output `188255 small distinct linear incidence families replayed; 3465127 legal leaf moves`; about 3–15 s. The families are enumerated with labelled coatoms (not up to isomorphism).
