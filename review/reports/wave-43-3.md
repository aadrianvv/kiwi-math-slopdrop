---
id: Wave 43.3
rank: 173
path: results/graphs-and-algorithms/wave-43-3-four-chromatic-polynomial-curve/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — polynomial (Taylor) and compact reduction (Cusson) are in the MO 511419 thread, May–June 2026; the upper-bound certificate was not found elsewhere
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The exact rational interval certificate correctly proves that every finite subgraph of the unit-distance graph on y=(4/√11)(72x⁶−72x⁴+19x²) is 3-degenerate, so with Taylor's spindle interpolation χ=4, answering the four-colour clause of MO 511419.
---

## 1. Statement reviewed

For $P(x)=72x^6-72x^4+19x^2$ and $p=4P/\sqrt{11}$, let $\Gamma_p$ be the set $\{(x,p(x))\}$ with
adjacency "Euclidean distance exactly 1". Claim: every finite subgraph of $\Gamma_p$ has a vertex of
degree ≤ 3 (3-degenerate), and $\chi(\Gamma_p)=4$. A remark extends the upper bound to all
polynomials of degree ≤ 6 in a small coefficient neighbourhood.

Source: MO 511419 (user569681, 18 May 2026 20:54 UTC; fetched via the StackExchange API with body,
answers and comments): "Are there real polynomials $p,q$ with $\chi(\Gamma_p)=4$, $\chi(\Gamma_q)=5$?",
$\Gamma_p$ the induced subgraph of the unit-distance graph of the plane (Sahay's comment confirms this
reading). The entry answers the $p$ clause exactly; the $q$ clause is stated as open. Scope line
accurate. I added the precise question to the "Exact scope" paragraph. No Lean badge.

## 2. Correctness

Read in full:
- **Lower bound.** Verified exactly with sympy that $O,U_\pm$ and the four points $V_{\pm1}$ and their
  reflections lie on the curve and that the eleven spindle pairs (and $U_+U_-$) are at distance
  exactly 1. The spindle argument is standard.
- **Tails.** For $x>1$ a neighbour has $y\ge x-1>0$; on $[0,9/10]$, $72y^4-72y^2+19\le19$ so
  $P(y)\le19\cdot0.81$, while $P\ge19$ on $[1,\infty)$ ($P'>0$ on $[9/10,\infty)$: $216t^4-144t^2+19$
  is increasing in $t^2$ for $t^2>1/3$ and equals 44.1 at $t=0.9$); the vertical gap
  $(4/\sqrt{11})\cdot3.61>1$. On $[9/10,\infty)$ the distance to $x$ is strictly decreasing up to
  $x$ and increasing after, so at most two neighbours. Correct; this makes any finite subgraph of
  minimum degree ≥ 4 lie over $[-1,1]$.
- **Peeling logic.** If $H$ is finite with min degree ≥ 4, $H\subset[-1,1]$; a cell is discarded only
  when the number of zeros of $F(x,\cdot)$ in still-active cells is bounded by 3 uniformly for $x$ in
  the cell; inductively no vertex of $H$ lies in a discarded cell (vertices on a shared endpoint lie in
  the discarded closed cell). Over-counting (shared endpoints, $y$ near $x$) is harmless. Root bounds:
  $F_y\ne0$ on $Y$ ⇒ ≤ 1 root, $F_{yy}\ne0$ ⇒ ≤ 2 (Rolle), else the code adds 4 (forces "keep"). The
  formulas $F=11(y-x)^2+16(P(y)-P(x))^2-11$, $F_y$, $F_{yy}$ match the unit-distance equation for
  $p=4P/\sqrt{11}$.
- **Code read in full** (`replay-polynomial-curve-rational.py`): $P$, $P'$, $P''$ coded as
  $t(t(72t-72)+19)$, $x(t(432t-288)+38)$, $2160t^2-864t+38$ with $t=x^2$ ✓; mean-value enclosure
  $f(c)+(X-c)f'(X)$ valid; interval `sq`, `mul`, `sub` correct; the dyadic tree's internal nodes take
  the union of child $x$-ranges and $P$-ranges, so pruning a node prunes only genuinely excluded leaves;
  `Fraction` throughout, no floats; the loop asserts strict progress and ends at 0 active cells. It
  tests exactly the stated claim, not a proxy.
- **Stability remark**: read for coherence only (the same strict exclusions on the same candidate
  sets persist under small coefficient changes, keeping extra candidates is sound; tails via
  $f'(x)/x^5$ bounded below). Not computed; it is not part of the ranked claim.

No error found.

## 3. Edge cases and hypotheses

Closed cells and endpoints handled (see above). $x=\pm1$ lie in cells. de Bruijn–Erdős (choice) is
used for the infinite colouring, as in the question. The theorem is for this specific $p$; no claim
about general polynomials.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 511419, question | the problem | opened (API) |
| P. Taylor, comment on MO 511419 (2026-06-04 13:45 UTC) | the polynomial / spindle interpolation | opened (API); polynomial matches |
| P. Cusson, comment (2026-05-20) and answer (2026-05-23) | compact reduction (credited, not used) | opened (API) |
| de Bruijn–Erdős compactness | finite ⇒ infinite colouring | standard |
| Moser spindle (L. and W. Moser, 1961) | lower bound | standard; recomputed |
| "Fischer's coloring of the Moser number field" (novelty paragraph) | nothing (context only) | could not resolve a precise reference; wording left unchanged, not load-bearing |

## 5. Prior work

arXiv API (sorted by date): `abs:"unit distance graph" AND abs:polynomial` (6, all unrelated:
coordinates of specific UDGs, incidences), `abs:"unit distance" AND abs:curve AND abs:chromatic` (0),
`all:"Moser spindle"` (4, unrelated 5-chromatic constructions), `abs:"unit distance" AND abs:"algebraic curve"`
(1, unrelated), `abs:"unit distance graph" AND abs:curve` (1, linkages), `all:511419` (noise),
`abs:"chromatic number" AND abs:"graph of a function"` (0). Zenodo API: `"unit distance" polynomial chromatic`,
`"511419"` (no relevant hit), `"Moser spindle" polynomial`, `"unit-distance graph" "graph of a polynomial"`,
`title:(unit distance polynomial curve)`, `"Hadwiger-Nelson" polynomial curve degenerate`, `"unit distance" "polynomial graph"`
— many unit-distance notes (5-chromatic graphs, concentric circles by Shmalo 24432671 of 22 Nov 2026,
which is about circles, not polynomial graphs), none on $\Gamma_p$. Web search ("unit distance graph on
the graph of a polynomial chromatic number Moser spindle interpolation"): nothing. MO thread: one answer
(Cusson, not an answer to the chromatic question), last activity 3 June 2026.

Classification: NO-EARLIER-MATCH for the upper-bound certificate; the lower bound and the compact
reduction are in the thread and now credited by name and date in the proof file.

## 6. Reproducibility

Theorem-critical: the peeling certificate.
- `python3 checks/replay-polynomial-curve-rational.py` (clean worktree, run from a temp dir with
  absolute path): exit 0, 1.6 s, sequence 1024→824→796→584→358→170→90→0 exactly as stated.
- `g++ -O2 -std=c++17 replay-polynomial-curve-fast.cpp`: `./fast 1024` gives the same sequence;
  `./fast` (2048 cells) 2048→1642→1584→1162→698→322→164→0, exit 0, 0.03 s. Outward rounding by
  `nextafter` after each operation is rigorous for round-to-nearest.
- sympy check of the spindle (my own scratch script, not bundled): all 7 points on the curve, 11 unit
  edges + $U_+U_-$.
Added a Reproducibility section with commands and expected output.

## 7. Changes made

- 72e10e7 [Wave 43.3] Credit the MO thread precisely, state the source question, document the exact replay

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "MO 511419 thread: polynomial interpolating the Moser spindle (P. Taylor, comment of 4 Jun 2026); reduction to a compact interval (P. Cusson, 20 and 23 May 2026). New here: exact 3-degeneracy certificate giving the upper bound."
- `catalog.tsv` scope / `RANKING.md` blurb: unchanged is accurate ("MathOverflow 511419: complete chromatic-number-four existence clause, with exact rational interval certificate that the known spindle-interpolating polynomial has 3-degenerate unit-distance graph. Five-color clause remains open.").
- Rank 173 looks fine: half of a two-clause MO question, with a clean computer certificate.
