> **ID:** `Wave 52.2` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2024
> **Target / Source:** [Miller–O’Connor–Shank (2024), PUMP J. Undergrad. Res., Q4.3](https://journals.calstate.edu/pump/article/download/3638/3429/#page=18)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/verify_finite_clumsy_l.py`](checks/verify_finite_clumsy_l.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The exact clumsy free packing number of every L-polyomino

## Statement

Let 1≤a≤b. In the square board with side n=a+b+1, pack disjoint translates and quarter-turns, not reflections, of the L with arm lengths a+1,b+1. Let c(a,b) be the smallest number of tiles in a maximal packing. This is [Miller–O’Connor–Shank (2024), Question 4.3](https://doi.org/10.46787/pump.v7i0.3638). We obtain the following complete, computer-assisted classification:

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

Run `checks/verify_finite_clumsy_l.py upper` and the same script with modes `1`, `2`, `3`. It loads libz3 and generates quantifier-free linear integer arithmetic (QF_LIA); `--artifacts DIRECTORY` also emits solver-agnostic SMT-LIB files. Repeat all four commands with `--dual` for the complementary critical-anchor encoding. Both encodings return UNSAT for all 22 queries. An independent enumerator on actual cell subsets checked all 406 pairs through b=28; an interval-union sweep confirms the upper templates for all 21,660 tested pairs with a≤120 and b≤240. The bounded tests are not the all-parameter proof; the finite logical reduction and exact UNSAT checks are. This is not a hand proof or a formalized proof; the numerical claims rely on the solver for the listed arithmetic obligations.

Initial exact-question, title, source-ID, author and proof-repository checks found the 2022 preprint and 2024 publication with the question still posed, and did not locate the full classification elsewhere. The previous-wave archive similarly had no matching result. No publication priority or external review is claimed.
