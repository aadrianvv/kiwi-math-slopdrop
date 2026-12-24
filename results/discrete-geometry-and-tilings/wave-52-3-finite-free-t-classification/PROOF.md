> **ID:** `Wave 52.3` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2024
> **Target / Source:** [Miller–O’Connor–Shank (2024), PUMP J. Undergrad. Res., Q4.4](https://journals.calstate.edu/pump/article/download/3638/3429/#page=18)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/finite-clumsy-t.py`](checks/finite-clumsy-t.py), [`checks/verify_finite_clumsy_t.py`](checks/verify_finite_clumsy_t.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Scope & Prior-Work Credit:** Answers Miller–O’Connor–Shank Question 4.4 in full (all a,b ≥ 1). Their Theorems 3.16–3.17 give c(a,a) = 2 and 2 ≤ c ≤ 4 (the four-tile witness is theirs); the classification itself is new here as far as the searches recorded in the review found. Question 4.5 (unequal crossbar arms) is not treated.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-52-3.md)

---

# The exact clumsy free packing number of every T-polyomino

## Statement

For positive integers a,b, the T has a crossbar of length 2a+1 and a stem of length b+1 including their intersection. In a square of side 2a+b+1 let c(a,b) be the smallest number of tiles in a maximal packing by translations and quarter-turns. We answer [Miller–O’Connor–Shank (2024), Question 4.4](https://doi.org/10.46787/pump.v7i0.3638) (PUMP J. Undergrad. Res. 7 (2024) 51–68; same numbering in [arXiv:2203.06675v1](https://arxiv.org/abs/2203.06675), §4.3: for which a,b is $`cp^{free}(T_{a,b})`$ equal to 2, 3, 4) with a complete computer-assisted classification. In the source, $`T_{a,b}`$ is a row of 2a+1 cells with a stem of b further cells below its middle cell (Definition 3.13), the board is n×n with n = |T| = 2a+b+1, free packings use translates and rotations by multiples of 90° but no reflections, a free packing is a disjoint on-board placement to which no further copy can be added, and $`cp^{free}`$ is the least size of one; c(a,b) = $`cp^{free}(T_{a,b})`$.

| Domain | c=2 | c=3 | c=4 |
|---|---|---|---|
| a≥b | 2a≤3b+1 | 2a>3b+1 and a≤2b+1 | a≥2b+2 |
| b>a | b≤2a+1 or 3a+1≤b≤4a+1 | 2a+2≤b≤3a or 4a+2≤b≤6a+2 | b≥6a+3 |

The second 2-tile band in the tall regime is separated from the first by a 3-tile band. For instance, at a=3, increasing b gives c=2 at b=7, c=3 at b=8, and c=2 again at b=10. Thus there is no one monotone tall-arm threshold for the minimum. The diagonal c(a,a)=2 and the universal 2≤c≤4 bound were already the authors' Theorems 3.16–17. The source's example had c(4,3)≤3; the exact value is 2. The source's distinct question about unequal crossbar arms (Question 4.5) is not answered here.

## Exact symbolic reduction

Use the rectangle-coverage and critical-anchor lemmas proved in [the L-polyomino entry (Wave 52.2)](../wave-52-2-finite-free-l-classification/PROOF.md). For completeness, here the board coordinates run from 0 to 2a+b. The four shapes, normalized to bounding-box lower corners, are the following unions of integer rectangles:

```math
\begin{aligned} 0 &: [0,2a]\times[0,0],\; [a,a]\times[0,b]\\ 1 &: [b,b]\times[0,2a],\; [0,b]\times[a,a]\\ 2 &: [0,2a]\times[b,b],\; [a,a]\times[0,b]\\ 3 &: [0,0]\times[0,2a],\; [0,b]\times[a,a] \end{aligned}
```

The anchor domain is [0,b]×[0,2a] for even orientations and [0,2a]×[0,b] for odd orientations. For any proposed tile placements, rectilinear subtraction converts possible intersections into forbidden rectangles for a test placement. Saturation is coverage of the anchors of each of the four test orientations. It is enough to check pairs of critical coordinates (0 or a right edge plus one, and 0 or a top edge plus one) by rounding an uncovered point down. The reflected check rounds upward instead and uses the board limit or left/bottom edge minus one. Thus legality plus maximality is expressed exactly by a finite QF_LIA formula, with a,b left unbounded.

## Upper witnesses

Write each line as (orientation, x, y) with coordinates of the bounding-box corner.

| Parameter condition | Placements |
|---|---|
| a=b | (0,0,b), (1,b+1,b) |
| a>b and 2a≤3b+1 | (0,0,b), (2,b,2a−b) |
| 2a>3b+1 and a≤2b+1 | (1,2a−2b−1,0), (3,b,b), (1,2a−b,0) |
| a<b≤2a−1 | (0,b−a,a), (2,a,a+1) |
| b=2a | (0,a,a−1), (1,1,b) |
| b=2a+1 | (0,a,a−1), (1,a,b) |
| 3a+1≤b≤4a+1 | (0,a,2a), (2,b−a,0) |
| 2a+2≤b≤3a | (0,a,a), (2,a−1,a+1), (0,2a+1,2a) |
| b=4a+2 | (1,a,2a+1), (1,0,a), (1,0,3a+2) |
| 4a+3≤b≤5a+2 | (0,a,2a), (2,3a+1,0), (0,4a+2,2a) |
| 5a+3≤b≤6a+2 | (0,a,2a), (2,3a+1,0), (0,b−a,2a) |

The two remaining upper checks verify the authors' four-tile witness in their Theorem 3.17. With m=min(a,b), it is

```math
(0,0,m-1), (1,2a+1-m,0), (2,b,2a+1-m), (3,m-1,b).
```

For each line, the verifier checks that the parameter condition and negated legality-plus-maximality cannot both hold. All thirteen checks return UNSAT.

## Lower bounds

For one, two, or three tiles, use unknown integer anchors. Rotate the first tile to orientation 0 by rotating the whole board, and reorder the other orientations into nondecreasing order. This leaves 1,4,10 orientation profiles respectively. Query whether any profile with one tile can be maximal at all; whether any two-tile profile can be maximal outside the c=2 region in the theorem; and whether any three-tile profile can be maximal in the c=4 region. All fifteen queries return UNSAT. This covers all smaller sizes, rather than assuming smaller maximal packings can be padded to size three.

## Replay and provenance

**Role of the computation: THEOREM-CRITICAL** for the 28 UNSAT queries (they are the proof of all upper and lower bounds); `checks/finite-clumsy-t.py` is SANITY-ONLY.

Run `checks/verify_finite_clumsy_t.py` in modes `upper`, `1`, `2`, `3`, then repeat with `--dual`. These generate exact finite SMT-LIB queries for libz3 and can export them independently with `--artifacts`. Both versions return UNSAT in all 28 cases. The literal-cell enumeration in `checks/finite-clumsy-t.py` is separate and checks small cases without using the rectangle encoding; its role is a cross-check, not the proof. Original title, exact question and source-ID searches (including public proof repositories and the internal prior ledger) did not locate this all-parameter classification. The result is a computational proof draft, not independently peer reviewed.

**Replay (verification campaign, 2026-12).** Dependencies: Python 3 and Z3 (`pip install z3-solver`, which ships `libz3.so`; the script also accepts a system `libz3.so.4`). From this directory:

```
for m in upper 1 2 3; do python3 checks/verify_finite_clumsy_t.py $m; python3 checks/verify_finite_clumsy_t.py $m --dual; done
python3 checks/finite-clumsy-t.py
```

The first loop prints `<query name> -1` (−1 is Z3's code for UNSAT) for 13 `upper-*` and 1, 4, 10 `lower-*` queries in each encoding; any other solver result raises an error and a nonzero exit; about 5 s in total with z3-solver 5.5. The mode argument is required. The enumerator prints `a b (c, placements)` for all 1 ≤ a,b ≤ 10 (exhaustive branch search on the actual cells; about 1 s); its 100 values agree with the table.

## Prior work and what is new

- Source: E. Miller, M. O’Connor, N. Shank, *Clumsy packing of polyominoes in finite space*, PUMP J. Undergrad. Res. 7 (2024) 51–68, doi:10.46787/pump.v7i0.3638 (arXiv:2203.06675, March 2022). Used here: the definitions, Theorem 3.16 (c(a,a) = 2), Theorem 3.17 (2 ≤ c ≤ 4, whose four-tile packing is the four-tile witness above) and the three-tile packing of $`T_{4,3}`$ (Figure 13). Question 4.4 is open in both versions. A Lean 4 formalization of the source's Sections 2–3 (Google DeepMind, *formal-papers-2022*, folder `arxiv/2203.06675`, indexed 2 Dec 2026) proves Theorems 3.16–3.17 (it repairs a step of the source's proof of Theorem 3.16) and does not formalize the open questions.
- New here: the complete answer to Question 4.4, including the second 2-tile band 3a+1 ≤ b ≤ 4a+1 and c(4,3) = 2, by the critical-anchor reduction of Wave 52.2 and 28 parametric UNSAT checks. Searches of arXiv, OpenAlex/Semantic Scholar citations of the source and Zenodo (December 2026) found no other treatment of the question.
