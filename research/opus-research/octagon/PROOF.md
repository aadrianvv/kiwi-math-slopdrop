# A centrally symmetric Jordan curve with no inscribed affine-regular octagon

*AI-generated research draft. It has not been peer reviewed. The proof is computer-assisted (exact integer arithmetic).*

## Question and verdict

B. Grünbaum's remark to problem K17 in V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), p. 48
([scan](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=52)), read from the page image:

> (Further remarks by Grünbaum: It is an old result that every closed convex curve contains the vertices of an affine-regular
> hexagon. Is this true also of all Jordan curves? Must a centrally symmetric Jordan curve contain the vertices of an affine-regular octagon?)

On the same page a Jordan curve is "a plane set which is a continuous biunique image of the circle". The class is therefore *all*
centrally symmetric Jordan curves, "contain the vertices" means that the eight vertices lie on the curve (in any order along it,
and with no assumption on the centre of the octagon), and an affine-regular octagon is the image of a regular octagon under an
invertible affine map.

**Verdict: DISPROVED (the answer is no).**

**Theorem.** Put c = 100√2 − 88 ≈ 53.42 and d = 88√2 − 100 ≈ 24.45. Let V₀,…,V₈ be

| V₀ | V₁ | V₂ | V₃ | V₄ | V₅ | V₆ | V₇ | V₈ |
|---|---|---|---|---|---|---|---|---|
| (41,−10) | (c,0) | (60,−12) | (84,−8) | (102,1) | (60,−2) | (47,15) | (d,0) | (11,23) |

and V_{i+9} = −V_i for 0 ≤ i ≤ 8. The closed polygon J = V₀V₁…V₁₇ is a Jordan curve, symmetric about the origin, and it does not
contain the eight vertices of any affine-regular octagon, whatever the centre of the octagon and the order of its vertices along J.
(Picture: `figure.svg`.)

**The degenerate reading.** J does contain the eight distinct collinear points (±100,0), (±88,0), (±c,0), (±d,0). They are a
rank-one linear image of a regular octagon: with p₀=100, p₁=88 the relations below give p₂ = √2·88−100 = d and p₃ = 88−√2·100 = −c.
If such flattened "octagons" were accepted, this J would not be a counterexample. The usual meaning of affine-regular excludes them.

## Proof

**1. The octagon relations.** For a regular octagon r₀,…,r₇ in cyclic order, r_{j+3} − r_j = (1+√2)(r_{j+2} − r_{j+1}) for all j
mod 8 (the chord r_j r_{j+3} is parallel to the side r_{j+1}r_{j+2} and longer by the factor 1+√2). Affine maps preserve this. So the
vertices p₀,…,p₇ of an affine-regular octagon satisfy

p_{j+3} = p_j + (1+√2)(p_{j+2} − p_{j+1}),  j = 0,…,4,  (1)

and p₃,…,p₇ are fixed combinations of p₀,p₁,p₂ with coefficients in ℤ[√2] of sum 1. Also:

* (a) no three of the points are collinear (they are the vertices of a strictly convex polygon);
* (b) p₀,p₁,p₂ are not collinear, so det(p₁−p₀, p₂−p₀) ≠ 0.

**2. Reduction to finitely many linear systems.** Let E_i be the closed edge V_iV_{i+1}. Suppose that J contains all p_j. Choose e_j
with p_j ∈ E_{e_j}. Replacing the octagon by its negative, which is again an affine-regular octagon with vertices on J, we may
assume 0 ≤ e₀ ≤ 8. By (a) no edge is chosen more than twice. Write p_i = V_{e_i} + s_i(V_{e_i+1} − V_{e_i}), 0 ≤ s_i ≤ 1, for i = 0,1,2.
By (1), each condition "p_j lies on the line of E_{e_j}", j = 3,…,7, is one linear equation in (s₀,s₁,s₂) with coefficients in ℤ[√2].

**3. The exhaustive check (`verify.py`).** All numbers are pairs of integers (p,q) standing for p+q√2. The sign is decided by comparing p²
with 2q². The program does the following.

1. It checks that J is simple: no two edges lie on one line, and for any two non-adjacent edges one of them lies strictly on one side
   of the line of the other. Adjacent edges lie on different lines and so meet only in their common vertex.
2. It runs through all (e₀,e₁,e₂) with e₀ ≤ 8, not all equal. For j = 3,…,7 it lists the edges f that p_j can reach, by exact range tests
   (x, y, and the normal coordinate of f, each over s ∈ [0,1]³). The triple is dropped if some list is empty.
3. For every remaining (e₀,…,e₅) with no edge used three times it computes the 3×3 determinant of the equations for j = 3,4,5. If it is
   nonzero, Cramer's rule gives the only candidate (s₀,s₁,s₂). The program tests 0 ≤ s_i ≤ 1 and whether p₃,…,p₇ lie on J; if so, it
   computes the sign of det(p₁−p₀, p₂−p₀).
4. If that determinant is zero, it adds e₆ and e₇ (again no edge three times) and looks for a nonsingular triple among the
   five equations, then proceeds as in 3. Assignments with no nonsingular triple would be reported as unresolved.

By step 2 of the proof every affine-regular octagon on J, or its negative, would appear with nonzero area. The result:

| quantity | value |
|---|---|
| triples (e₀,e₁,e₂) | 2907, of which 717 survive the range tests |
| systems (e₀,…,e₅) | 599750 (597410 nonsingular, 2340 singular) |
| assignments with all five equations singular | 0 |
| solutions on J of nonzero area | **0** |
| solutions on J of zero area | 64 point sets: the eight points above, and 63 with only four distinct points |

Hence J contains no affine-regular octagon. ∎

## How to rerun

`python3 -S verify.py` needs only the standard library and takes one to two minutes. It must end with `PASS: no genuine affine-regular octagon`.
`python3 -S verify.py --test` also runs the same code on three control polygons that do contain octagons and must find them; the full
output is in `verify.log`.

`crosscheck.py` (numpy, floating point, not part of the proof) uses other unknowns (p₀,p₂,p₄), solves all 17,006,112 systems without any pruning
and without rule (a), and finds no octagon of nonzero area on J; it skips systems that are numerically singular. With `--control` (V₁ lowered
by 1) it finds one octagon, the same number as the exact program.

## Why the known theorems do not contradict this

The earlier note [`grunbaum-octagon-ordered-jordan-alternative.md`](../../major-open-problems-2026-12-16/geometry/grunbaum-octagon-ordered-jordan-alternative.md)
argues, by a mod 2 count, that every symmetric Jordan curve contains a true octagon *or* eight distinct collinear points forming a
rank-one image, and that true octagons exist for a dense open set of curves. J is exactly the exceptional case, and small changes of J
(the controls) bring true octagons back. The present proof does not use that note.

## How the curve was found, and a parity obstruction

This part is heuristic; the proof does not depend on it. The search fixed the eight collinear points and varied the rest of the polygon
to remove all true octagons (`search/gen4.cpp`, starting from smaller searches; first success `search/found1`; simplified and made
robust with `search/mar3.cpp`). Many runs stopped at one or two octagons, with a reason: count the points A ∈ J with (√2−1)A ∈ J,
separated by whether (√2−1)A or its negative follows A within the next half of J. Each of the two counts, divided by four (once for the
central symmetry, once for the two signs of crossing), must be even, since otherwise the number of true octagons is odd. The parity rule agreed
with all of roughly 50,000 random symmetric 14-gons tested in floating point; it was not proved. Imposing it removed the obstruction.

## Literature

* The hexagon half of Grünbaum's remark was answered in the negative by J. W. G. Seamons, *A Counterexample to Grünbaum's Affine-Regular
  Hexagon Conjecture*, 15 December 2026, [Zenodo 25219660](https://zenodo.org/records/25219660), a decagon found by the same mechanism
  (six prescribed collinear points, then an exact enumeration). That preprint was read before the search here was designed. It
  does not mention octagons, and its curve is not centrally symmetric. I did not rerun its program.
* The convex symmetric case is reported (in the earlier note, citing Lassak and Makeev) as a positive theorem of Grünbaum, 1959. Not
  checked here. J is not convex, nor star-shaped about 0.
* Searched on 22 December 2026 for an answer to the octagon question: web, arXiv, Zenodo, hexagonmath.org, OpenAlex, zbMATH Open. None found.
  Not read: Klee–Wagon (1991), Croft–Falconer–Guy, Grünbaum's *Arrangements and Spreads* (1972), the full K3 problem list (2026).

## What is not claimed

* Nothing about smooth curves: J has corners, and rounding them needs a separate argument.
* No minimality of the number of edges (18).
* No statement about which additional hypotheses force an octagon.

## Where an error would most likely be

1. The completeness of the enumeration in part 3 (range tests and the "at most twice" rule). `crosscheck.py` uses neither.
2. The treatment of singular systems (item 4). No assignment is left unresolved, so no separate argument is needed for them.
3. The reading of the question: a flattened octagon is not affine-regular.

---

## Remarks added after the review

An independent AI referee tried to break the proof and found **no error in the theorem**
([report](../octagon-review/REPORT.md)). The reduction was checked by hand; `verify.py` was read line by line and rerun;
and the enumeration was repeated with a different parametrisation and separate code (the affine map itself as seven
homogeneous unknowns, all 18⁶ = 34,012,224 six-edge assignments, no range pruning and no symmetry reduction, a rigorous
rank filter modulo 2⁶¹ − 1, then exact solution over ℚ(√2) of the 393,024 surviving eight-edge assignments): **no
affine-regular octagon on J**. Its controls find planted octagons, including one with centre different from the origin.
The coordinating session reran both the author's and the referee's programs, with the same result. This is not human
peer review.

1. **Flat solutions (correction to the table in the proof).** The "64 point sets of zero area" are only the ones the
   enumeration meets. There are infinitely many flat solutions: every segment contains eight collinear points that are
   a rank-one affine image of a regular octagon. So if flattened octagons were allowed, the question would be trivial
   for polygons; "affine-regular" must mean, as it does in the proof, an invertible affine image.
2. **Stability (correction to the closing remark).** "Small changes of J bring true octagons back" holds for the tested
   changes that move the special points V₁, V₃, V₄, V₅, V₇ (each gives 1 or 3 octagons). Moving only V₀, V₂, V₆, V₈
   (three choices, up to 0.3) still gives none, so the counterexample is stable under those moves.
3. **Source.** The linked PDF of Klee's book is a 2010 retyped edition, not a scan. The wording of the question and the
   definition of a Jordan curve on p. 48 are as quoted.
4. **Exact facts confirmed.** J is a centrally symmetric Jordan polygon (all 153 pairs of edges checked); it meets the
   x-axis in ten points, ±100, ±88, ±994/17, ±c, ±d, and the eight special points are among them.
5. **Priority.** No earlier answer, positive or negative, was found; a later problem list has only the hexagon.
   J. W. G. Seamons's paper (Zenodo 25219660) does not mention octagons; the strategy here is theirs. Not read:
   Matschke's survey, Grünbaum 1959 and 1972, Klee–Wagon, Croft–Falconer–Guy, Makeev's papers. An answer in one of
   these cannot be excluded.
