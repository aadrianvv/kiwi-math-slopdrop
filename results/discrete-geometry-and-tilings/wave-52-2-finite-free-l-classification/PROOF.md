> **ID:** `Wave 52.2` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2024
> **Target / Source:** [Miller–O’Connor–Shank (2024), PUMP J. Undergrad. Res., Q4.3](https://journals.calstate.edu/pump/article/download/3638/3429/#page=18)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/verify_finite_clumsy_l.py`](checks/verify_finite_clumsy_l.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Scope & Prior-Work Credit:** Answers Miller–O’Connor–Shank Question 4.3 in full (all 1 ≤ a ≤ b). Their Lemma 3.9, Theorems 3.10–3.11 and Corollary 3.12 give c ≥ 2, c(a,a) = 2, c ≤ 5 and c(1,b) ≤ 4; the classification itself is new here as far as the searches recorded in the review found.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-52-2.md)

---

# The exact clumsy free packing number of every L-polyomino

## Statement

Let 1≤a≤b. In the square board with side n=a+b+1, pack disjoint translates and quarter-turns, not reflections, of the L with arm lengths a+1,b+1. Let c(a,b) be the smallest number of tiles in a maximal packing. This is [Miller–O’Connor–Shank (2024), Question 4.3](https://doi.org/10.46787/pump.v7i0.3638) (PUMP J. Undergrad. Res. 7 (2024) 51–68; same numbering in [arXiv:2203.06675v1](https://arxiv.org/abs/2203.06675), §4.2), which asks for which a,b the clumsy free packing number $`cp^{free}(L_{a,b})`$ equals 2, 3, 4 and 5. Their $`L_{a,b}`$ has legs of a+1 and b+1 cells, 0 < a ≤ b, and is packed on the n×n board with n = |L| = a+b+1; free packing allows rotations by multiples of 90° and no reflections; a free packing is a disjoint placement on the board to which no further rotated translate can be added, and $`cp^{free}`$ is the least size of such a packing. Here c(a,b) = $`cp^{free}(L_{a,b})`$. We obtain the following complete, computer-assisted classification:

- c=2 if b≤a+1, or if (a,b)=(1,3).
- c=3 otherwise if b≤2a+2, or if (a,b)=(1,5).
- c=4 in all other cases. In particular c=5 never occurs.

This confirms the authors' two conjectured values c(3,6)=3 and c(2,7)=4; those are not scored separately. They proved c=2 on the diagonal, 2≤c≤5 in general, and c≤4 when a=1. Our claim concerns the full partition of the parameter space, not the known diagonal or the solvability of a fixed search instance.

## Finite reduction with unbounded integer parameters

Take coordinates 0,…,a+b in both directions. Each oriented shape is the union of two closed integer axis-aligned rectangles, each of width or height one cell. In order 0,1,2,3 (apply (x,y)↦(−y,x), then normalize the bounding box), these are:

```math
\begin{aligned} 0 &: [0,a]\times[0,0],\; [0,0]\times[0,b]\\ 1 &: [0,b]\times[0,0],\; [b,b]\times[0,a]\\ 2 &: [0,a]\times[b,b],\; [a,a]\times[0,b]\\ 3 &: [0,b]\times[a,a],\; [0,0]\times[0,a] \end{aligned}
```

Their bottom-left bounding-box anchors run over [0,b]×[0,a] for even orientations and [0,a]×[0,b] for odd orientations. “Bottom-left” refers to the minimum of each coordinate, not necessarily an occupied cell.

For rectangles P=[l,r]×[d,u] and Q=[L,R]×[D,U], the offsets at which Q intersects P form the rectangle [l−R,r−L]×[d−U,u−D]. For each placed tile, add its anchor to the four such difference rectangles for it and the test orientation. Their union, over all placed tiles, is precisely the set of forbidden test anchors. This also decides pairwise disjointness with the other placed tiles using the same four rectangles.

**Critical-anchor lemma.** Let integer rectangles R_i=[l_i,r_i]×[d_i,u_i] be obstacles inside a candidate domain [0,X]×[0,Y], allowing obstacles to extend outside. The union covers the whole integer domain iff it covers every in-domain pair in

```math
\bigl(\{0\} \cup \{r_i+1\}\bigr) \times \bigl(\{0\} \cup \{u_i+1\}\bigr).
```

Indeed, if (x,y) is uncovered, round x down to the largest critical x not exceeding it, and likewise y. If the rounded point were in some R_i, the original point could leave it only by passing r_i or u_i. In that case the corresponding right endpoint plus one would have been a closer rounding point, contradiction. The dual version rounds up to [X or l_i−1] and [Y or d_i−1].

The lemma gives one Boolean combination of affine integer inequalities for the entire assertion “these placements make a maximal packing,” with no board-size-dependent enumeration. It includes valid board positions, nonintersection of each tile pair, and coverage of the critical anchors of every one of the four test orientations. This proves correctness of the encoding for all positive integers a,b.

## Upper-bound witnesses and checks

The pairs below are anchors of normalized bounding boxes, following their orientation index. An all-parameter check consists of adjoining the case inequalities to the negation of the exact maximal-packing formula from the preceding section, and verifying unsatisfiability over the integers. For a=1,b=5 it suffices to use the exceptional three-tile row; the pinwheel certificate also works there but is weaker.

| Conditions | Placements (orientation, x, y) |
|---|---|
| b=a | (1,0,b), (1,1,0) |
| b=a+1 | (1,0,b), (1,0,0) |
| (a,b)=(1,3) | (0,1,0), (2,2,1) |
| (a,b)=(1,5) | (1,0,1), (2,5,1), (3,0,3) |
| a+2≤b≤2a+1, except (1,3) | (1,0,a), (1,a,a−1), (3,a,b) |
| b=2a+2 | (1,0,a+1), (1,a,a), (1,0,b) |
| b≥2a+3 | (1,0,a−1), (2,b−a+1,0), (3,a,b−a+1), (0,a−1,a) |

Seven resulting queries are UNSAT. In particular the four-tile pinwheel provides a uniform construction whenever the long arm is sufficiently long; the seven rows prove the stated upper bounds over the complete domain.

## Lower bounds and checks

A nonempty maximal packing has at least one tile. For t=1,2,3, model t placed anchors with free integer coordinates. The board and allowed shapes are invariant under a simultaneous rotation, so rotate a chosen first tile to orientation 0; reorder the remaining t−1 tiles in nondecreasing orientation. These operations preserve disjointness and maximality, and the resulting orientation multisets cover all possibilities. Check infeasibility with the exact formula and each forbidden region:

```math
\begin{aligned} t=1 &: \text{all } a,b;\\ t=2 &: b>a+1,\text{ except }(a,b)=(1,3);\\ t=3 &: b>2a+2,\text{ except }(a,b)=(1,5). \end{aligned}
```

There are one, four, and ten orientation queries, respectively, and all are UNSAT. Combined with the witness checks this establishes the formula.

## Reproduction and limits

**Role of the computation: THEOREM-CRITICAL.** The 22 UNSAT results are the proof of both the upper and the lower bounds; nothing in the text replaces them.

Run `checks/verify_finite_clumsy_l.py upper` and the same script with modes `1`, `2`, `3`. It loads libz3 and generates quantifier-free linear integer arithmetic (QF_LIA); `--artifacts DIRECTORY` also emits solver-agnostic SMT-LIB files. Repeat all four commands with `--dual` for the complementary critical-anchor encoding. Both encodings return UNSAT for all 22 queries. An enumerator on actual cell subsets checked all 406 pairs through b=28, and an interval-union sweep confirms the upper templates for all 21,660 tested pairs with a≤120 and b≤240 (neither of these two programs is bundled; the verification campaign re-checked the formula by a separate cell-level search on every board with n = a+b+1 ≤ 13, 36 pairs, all agreeing). The bounded tests are not the all-parameter proof; the finite logical reduction and exact UNSAT checks are. This is not a hand proof or a formalized proof; the numerical claims rely on the solver for the listed arithmetic obligations.

Initial exact-question, title, source-ID, author and proof-repository checks found the 2022 preprint and 2024 publication with the question still posed, and did not locate the full classification elsewhere. The previous-wave archive similarly had no matching result. No publication priority or external review is claimed.

**Replay (verification campaign, 2026-12).** Dependencies: Python 3 and Z3 (`pip install z3-solver`, which ships `libz3.so`; the script also accepts a system `libz3.so.4`). From this directory:

```
for m in upper 1 2 3; do python3 checks/verify_finite_clumsy_l.py $m; python3 checks/verify_finite_clumsy_l.py $m --dual; done
```

Each line of output is `<query name> -1` (−1 is Z3's code for UNSAT); any other result raises an error and a nonzero exit. Expected: 7 `upper-*` lines, then 1, 4 and 10 `lower-*` lines, in each encoding; about 3 s in total with z3-solver 5.5. The mode argument is required (without it the script exits with a usage error).

## Prior work and what is new

- Source: E. Miller, M. O’Connor, N. Shank, *Clumsy packing of polyominoes in finite space*, PUMP J. Undergrad. Res. 7 (2024) 51–68, doi:10.46787/pump.v7i0.3638 (arXiv:2203.06675, March 2022). Used here: the definitions, Lemma 3.9 (c ≥ 2, re-proved here by the t = 1 query), Theorem 3.10 (c(a,a) = 2), Theorem 3.11 (c ≤ 5), Corollary 3.12 (c(1,b) ≤ 4) and the three-tile packing of $`L_{3,6}`$ with the conjectured values c(3,6) = 3, c(2,7) = 4 (§3.2). Question 4.3 is open in both versions.
- A Lean 4 formalization of Sections 2–3 of the arXiv version (Google DeepMind, *formal-papers-2022*, folder `arxiv/2203.06675`, indexed 2 Dec 2026) proves the paper's theorems and notes that the five-piece construction of Theorem 3.11 works only for 2 ≤ a < b; its README says the open Questions 4.1–4.5 are not formalized. It does not contain the classification.
- Background: clumsy packings of dominoes (Gyárfás–Lehel–Tuza, Discrete Math. 71 (1988) 33–46) and of polyominoes in the infinite grid (Walzer–Axenovich–Ueckerdt, Comput. Geom. 47 (2014) 52–60) concern other boards and densities, not this finite question.
- New here: the complete answer to Question 4.3 — the values are 2, 3 and 4 with the exact regions above, and 5 never occurs — by a reduction of maximality to finitely many affine integer conditions (critical-anchor lemma) and 22 parametric UNSAT checks. Searches of arXiv, OpenAlex/Semantic Scholar citations of the source and Zenodo (December 2026) found no other treatment of the question.
