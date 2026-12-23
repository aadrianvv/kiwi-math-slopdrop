# Referee report on `../octagon/PROOF.md` (Grünbaum's octagon question, Klee K17)

*AI-generated research draft, not peer reviewed. Independent of the author of `../octagon`; nothing there was edited.*

## Verdict: CORRECT. Small wording fixes are listed at the end; none touches the theorem.

| part | finding |
|---|---|
| Reduction (by hand) | correct |
| `verify.py` | implements the reduction; no path drops an assignment silently; rerun output identical to `verify.log` |
| Independent enumeration | same conclusion: 0 affine-regular octagons on J |
| Jordan property, symmetry | confirmed with separate exact code |
| Reading of the question | correct; the wording was checked on the page |
| Priority | no earlier answer found; the method is adapted from Seamons' hexagon preprint, which PROOF.md credits |

## 1. The reduction

* **Relation.** r_{j+3} − r_j is parallel to r_{j+2} − r_{j+1} with ratio sin(3π/8)/sin(π/8) = 1+√2. Affine maps preserve it. The
  recursion closes after 8 steps (`verify.py` checks this exactly).
* **Coverage.** "J contains the vertices" concerns a set. Take the cyclic labelling of that set coming from the regular octagon. Then
  p₀, p₁, p₂ are non-collinear and determine the rest. Orientation, centre and the order along J play no part, so nothing is lost.
* **e₀ ≤ 8.** −E_i = E_{i+9} and −(octagon) is an octagon on J, so one of the two has e₀ ≤ 8.
* **At most two vertices per edge.** Three vertices of an affine-regular octagon are never collinear. A vertex at a corner of J may be given
  either of two edges; the argument needs only one valid choice e_j for each j, and every such choice obeys the rule.
* **Range tests.** Each is the exact range of a linear function of (s₀,s₁,s₂) on the cube [0,1]³, compared with a necessary condition for
  p_j ∈ E_f. Only impossible assignments are removed.
* **Singular systems.** A nonsingular triple among the five equations fixes (s₀,s₁,s₂). The candidate is then tested for
  0 ≤ s_i ≤ 1 and for p₃,…,p₇ on *some* edge, so an actual octagon passes whichever triple is used. An assignment with no nonsingular triple
  is reported as unresolved; there are none.
* **Definition.** "Affine-regular" as an invertible affine image is the standard meaning, and Seamons uses the same one. See also fix 1.

## 2. `verify.py`, read line by line

* `sgn`: the mixed-sign cases compare p² with 2q² correctly; equality is impossible for q ≠ 0.
* `check_simple`: sufficient. Non-adjacent edges are separated by a line; adjacent edges lie on different lines.
* Membership test: on the line of edge f and x in the closed x-range. This is valid because vertical edges are excluded; endpoints are included.
* `cramer`: the sign is normalised to a positive denominator; the inequalities are multiplied only by that denominator.
* The area sign is exact. Floats are used only for printing and for dictionary keys. A key collision could merge two octagons but could not
  turn a nonzero count into zero.
* Skips: `e0==e1==e2`, the at-most-two rule, and an empty edge list. All three are justified above. There is no exception handler.
* Rerun with `--test`: output identical to `verify.log` (about 50 s CPU).
* `crosscheck.py` (floating point, not part of the proof) was also rerun: 17,006,112 systems, 322,848 skipped as numerically singular, no octagon of
  nonzero area.

## 3. Independent enumeration (`lines_modp.cpp`, `exact_stage2.py`)

No shared code, different unknowns, and **no range test, no use of the segments and no symmetry reduction in stage 1**.

*Stage 1.* Write √2-scaled p_k = z + C_k u + S_k w with homogeneous unknowns X = (t,z,u,w), seven in all. Each "p_k on the line of E_f" is one
homogeneous equation over ℤ[√2]. An octagon on J gives a nonzero solution of eight equations, so their 8×7 matrix has rank ≤ 6. The rank cannot
rise under the ring homomorphism ℤ[√2] → F_P, P = 2⁶¹−1, √2 ↦ 2³¹. A search through all assignments keeps every one of rank ≤ 6 mod P; this
is a rigorous superset, and accidental extra survivors would do no harm.

*Stage 2.* Every survivor is solved exactly over ℚ(√2) and tested against the closed edges and for det(u,w) ≠ 0. The survivors are first
grouped under relabelling and negation; the program asserts that the list is closed under this group.

| quantity for J | value |
|---|---|
| six-edge assignments examined | 18⁶ = 34,012,224 (all) |
| eight-edge assignments of rank ≤ 6 | 8,966,016 |
| of these with an edge used 3+ times (impossible) | 8,572,992 |
| left for exact treatment | 393,024 (24,630 orbits), all with a one-dimensional kernel, none with t = 0 |
| nondegenerate, on the eight lines but off some edge | 99,008 |
| degenerate, off some edge | 293,536 |
| degenerate, on J | 480 (the eight points of PROOF.md, and 28 four-point sets) |
| **nondegenerate, on J** | **0** |

Run time: 13 s for stage 1, 2 min for stage 2 (55 s CPU), well under 1 GB. Because every kernel is one-dimensional, no singular family is left over.

Rerun: `g++ -O2 -o lines lines_modp.cpp; ./lines < J.txt > J.out; python3 exact_stage2.py J.txt J.out` (`J.txt` is included).

## 4. Jordan property

All 153 pairs of edges were tested exactly: adjacent edges share exactly one vertex, other pairs are disjoint; the 18 vertices are distinct and
V_{i+9} = −V_i. J meets the x-axis in exactly ten points: ±100 (on V₃V₄), ±88 (V₄V₅), ±994/17 ≈ ±58.47 (V₅V₆), ±c (V₁) and ±d (V₇). The eight
special points are therefore on J. In the order p₀,…,p₇ = 100, 88, d, −c, −100, −88, −d, c they also follow the cyclic order of J, as the earlier
repo note's alternative requires of a symmetric curve without a concentric octagon.

## 5. Sensitivity (evidence only; `controls.py`, coordinates scaled by 10)

| polygon | affine-regular octagons on the curve |
|---|---|
| 16-gon through an explicit sheared regular octagon | 1 (the planted one) |
| 18-gon through a planted octagon with centre ≠ 0, all slopes different | 4: the planted one, its negative, 2 concentric |
| V₁ moved by (0,+0.1); by (0,−0.1) | 1; 1 |
| V₇ moved by (0,+0.1); by (0,−0.1) | 1; 1 |
| V₃ moved by (0.1,0) | 3 |
| V₄ moved by (0,0.1); V₅ moved by (0,−0.1) | 1; 1 |
| V₁ replaced by (100√2−89, 1), the author's control 1 | 5, the same five that `verify.py` finds |
| only V₀, V₂, V₆, V₈ moved, three choices, up to 0.3 per coordinate | 0; 0; 0 |

On the off-centre polygon `verify.py`'s code reports 3 octagons, which agrees: its rule e₀ ≤ 8 leaves out the negative of the planted one.
Full output is in `controls.log`.

So the program does find octagons, including when a single vertex moves by 0.1. The counterexample also survives small motions of the vertices
that do not touch the eight points. It is destroyed by the tested motions that do.

## 6. Source and priority

* **Klee, p. 48** (PDF p. 52). The wording quoted in PROOF.md is exact, and so is the definition of Jordan curve ("a plane set which is a
  continuous biunique image of the circle", then made precise with functions on [0,1]). The file is a 2010 retyped edition with later comments by
  Grünbaum, not a scan of the 1960 pages. Those comments (p. 49) do not mention the octagon.
* **Seamons, Zenodo 25219660** (read in full; program not run). It contains no occurrence of "octagon". Its curve is a rational decagon without
  central symmetry. The strategy here is the same: prescribe collinear points satisfying the affine relations, vary the rest until no true
  inscription remains, then enumerate edge assignments exactly with a "no three on one edge" rule. New here are the octagon relations over
  ℤ[√2], the central symmetry and the curve. PROOF.md states this fairly.
* **Was the question known to be open?** It is posed in Klee's collection. I found no later source that lists the octagon question as open or
  solved. The K3 problem list (2026), Problem 2.14, read in the preliminary version, has only the hexagon.
* **Known positive results.** For centrally symmetric *convex* curves an affine-regular octagon is attributed to Grünbaum, *Affine-regular polygons
  inscribed in plane convex sets*, Riveon Lematematika 13 (1959) 20–24, by later papers (seen only through search summaries and the
  repo note). J is not convex, so there is no conflict. Vrećica–Živaljević Theorem 7 concerns hexagons and has the same collinear alternative.
* **Counterexample or proof for all Jordan curves elsewhere:** none found. Searched on 22 December 2026: web, arXiv, Zenodo, zbMATH Open, OpenAlex,
  and Crossref (two of five queries answered). Full text searched for "octagon": Seamons, Vrećica–Živaljević, Greene–Lobb, the K3 list, Pak's
  lectures (only unrelated uses), Matschke's arXiv:1001.0186, arXiv:2610.14032, 2609.11598, 2604.27717.
  zbMATH reviews read: Makeev 1996 and Makeev 2009, *Polygons inscribed in a closed curve* (squares, rhombi and, for some space curves, hexagons;
  no octagon mentioned).

## Suggested fixes (none affects the theorem)

1. **"64 point sets of zero area" is not a list of all flat solutions.** There are infinitely many: every segment contains eight distinct collinear
   points forming a rank-one image of a regular octagon. The 64 sets are what the enumeration happens to meet; some, such as the one from (60,−2)
   to (102,1), have all points on one edge. My enumeration, with the at-most-two rule applied to all eight labels, meets 29. Say so in the table.
   This also strengthens the "degenerate reading" remark: with flattened octagons allowed, every polygon would contain one, and the question
   would be trivial for polygons.
2. "Small changes of J bring true octagons back" holds for the tested changes that move the special points, not for all small changes (section 5).
3. Call the Klee file a retyped edition, not a scan.

## Not checked

* The parity rule and the search history in PROOF.md (heuristic, not used in the proof), and the programs in `../octagon/search`.
* The earlier repo note, beyond the consistency remark in section 4.
* Not reached: Matschke's survey (bot-check page, not pursued), Springer full texts (login redirect), Grünbaum 1959 and 1972, Klee–Wagon,
  Croft–Falconer–Guy, Makeev's full papers. An answer hidden in one of these cannot be excluded.
* hexagonmath.org was covered only by a general web search, which returned no page from that site.
