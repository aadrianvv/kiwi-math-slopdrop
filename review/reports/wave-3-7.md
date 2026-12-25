---
id: Wave 3.7
rank: 161
path: results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — same theorem in a later record, He, Zenodo 10.5281/zenodo.25038504 (created 10 Dec 2026, after this collection's public release); McAllister arXiv:2002.03257 (arbitrary periods, nonconvex balls; convex (p0,p1,1,…,1))
replay: formalization/replays/check-wave3-7-cold.sh — strict 37-module cold replay, 97 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Brion's theorem; Bernoulli/Faulhaber identities)
summary: The construction (opposite-sign rational-apex caps, wedge lifts, moment-matched packages, smooth-corner cuts, triangular solve, convex grafting) correctly realizes every (p_0,…,p_{d−1},1) by a full-dimensional convex rational polytope, answering the McAllister–Rochais question in the convex setting; checked by hand and by exact lattice counts, including an end-to-end planar run.
---

## 1. Statement reviewed

For every $`d\ge1`$ and positive integers $`p_0,\dots,p_{d-1}`$ there is a full-dimensional
convex rational $`d`$-polytope whose Ehrhart coefficient functions $`c_0,\dots,c_d`$ have minimum
periods exactly $`p_0,\dots,p_{d-1},1`$.

Source check. McAllister–Rochais, EJC 25(1) #P1.64 (2018), §1 p. 2: "Our question is thus: What
are the possible period sequences of rational polytopes?", with polytopes convex by default
(footnote 1 on p. 1; nonconvex balls are treated separately in their §4). For full-dimensional
$`P`$, $`p_n=1`$ is forced. McAllister's follow-up (arXiv:2002.03257) proved arbitrary sequences
only for not-necessarily-convex polytopal balls (Thm 1.2), and convex $`(p_0,p_1,1,\dots,1)`$
(Thm 1.1). The entry's theorem is exactly the convex, full-dimensional version of the question:
it asks about coefficient periods (not the full quasi-polynomial), all coefficients, leading
period 1. The entry correctly says it is not a classification of Ehrhart quasi-polynomials.
Lower-dimensional polytopes are not addressed (the question is posed for $`n`$-dimensional
$`P\subseteq\mathbb R^n`$ in their setting).

## 2. Proof read

- **§1 Divisor basis / pivot.** Möbius inversion of $`A(q)=\sum_{s\mid p/q}\beta_s`$: OK. Bernoulli
  multiplication theorem gives the mean $`q^{-l}B_l(0)`$; pivot $`B_l(0)\prod(1-s^{-l})`$; zero for
  odd $`l>1`$, nonzero for $`l=1`$ and even $`l`$: OK.
- **§2 Caps.** I wrote out $`T_\pm`$ as inequality systems (now in the file). Slicing formula for
  $`T_+`$; Faulhaber gives periodic part $`-P^jB_{j+1}(u)/(j+1)`$ only in degree 0: OK. For $`T_-`$,
  $`\lfloor m/P\rfloor+\lfloor (P-1)m/P\rfloor+2=m+1+1_{P\mid m}`$: OK; impulse sum identified: OK.
  Leading-power sign argument: for $`n`$ odd the impulse has degree $`n-1`$; for $`n`$ even the
  coefficients $`1/(n-1)!`$ vs $`(n+1)/(2(n-1)!)`$ give opposite signs for $`n\ge2`$: OK. Confirmed
  numerically (exact counts, $`D\le4`$; Bernoulli prediction for $`D\le8`$, $`U<150`$).
- **§3 Wedge.** Facet structure, strict recession direction $`(u,\tau)`$ with
  $`0<\tau_j<b_jn_{\mathrm{base}}(u)`$: OK. The sign of $`n_{\mathrm{base}}`$ was confusing ("inward"
  means into the host after grafting, so $`n_{\mathrm{base}}=-y`$); clarified in the file. Weighted
  count $`\prod_j(H_jk+1+b_jn_{\mathrm{base}}(x))`$: OK. Brion step: pairing argument for
  $`N_k-N_0`$ vanishing on each $`\langle\xi,r_h\rangle=0`$ checked (edge contains a lattice base
  vertex); divisibility by the product of independent linear forms ⇒ $`F_k-F_0`$ analytic. I added a
  paragraph making explicit the generic-line specialisation needed to evaluate meromorphic vertex
  terms at $`\xi=0`$ with polynomial weights. Centered-moment expansion ⇒ degree-$`i`$ periodic part
  $`=\prod C_j\times`$ degree-0 periodic part of $`Q`$; nothing periodic above $`i`$: OK; confirmed by
  exact counts in 6 cases.
- **§4 Packages.** Moment matching with $`i+1`$ nodes per residue near $`Tj`$; Vandermonde weights
  $`\to1`$; contribution $`\sum_r\sum_jw_{r,j}M_{r,j}^ac_a(rk)=\mathrm{const}_a\sum_rc_a(rk)`$: OK.
- **§5 Cuts.** Smooth-corner truncations create new smooth lattice vertices (normals $`e_j`$,
  $`j\ne i`$, and $`\mathbf 1`$ have determinant ±1; an edge at a simple vertex lies on exactly
  $`d-1`$ facets): OK. Removed count $`\binom{\lceil Mk/p\rceil+d-1}{d}`$, degree-$`(d-1)`$ part
  $`(M/p)^{d-1}g/(d-1)!`$, average $`(q-1)/(2q)`$, pivot $`-\frac12\prod(1-1/s)\ne0`$, Fourier argument
  for least period exactly $`p`$: OK.
- **§6 Solve.** Decreasing-divisor triangular solve affects only proper divisors later: OK; caps
  never touch degree $`d-1`$: OK; common-denominator scaling preserves least periods: OK.
  Sequential grafting with no rescaling: the original sentence was terse; I added the invariant
  ($`P_{\mathrm{cur}}\subseteq P_0`$ and agreement with the truncated tangent cone at each untouched
  vertex) that makes repeated use of the lemma legitimate.
- **Grafting lemma (07e).** Re-proved: unimodular fitting $`B=I+Nwf`$, truncation height
  divisibility, $`K\cap\{n\ge H\}=P_+`$, $`K\cap\{n\le n(t)\}=Q'`$, middle part
  $`\mathrm{conv}(F'\cup S)`$ via segment crossing, inclusion–exclusion with lattice pieces: OK. It is
  now restated with proof as an Appendix so the main file is self-contained.
- `supporting/07f` (dimension three) is a historical milestone relying on an "07" construction not
  in the repository; the main proof does not use it.

## 3. Edge cases and hypotheses

- $`d=1`$: $`[0,1/p_0]`$, $`\mathrm{Ehr}=\lfloor k/p_0\rfloor+1`$: periods $`(p_0,1)`$. OK.
- All $`p_i=1`$: a lattice polytope. $`p_{d-1}=1`$: no cut. OK.
- $`i=0`$ caps need $`D=d\ge2`$; wedges need $`D=d-i\ge2`$, i.e. $`i\le d-2`$. OK.
- Convexity and rationality: every operation is an intersection with a rational halfspace or
  $`\mathrm{conv}`$ of rational polytopes. OK. Full-dimensionality preserved. OK.

## 4. Cited results

| Citation | Used for | Verification |
|---|---|---|
| McAllister–Rochais, EJC 25(1) P1.64 | the question, prior constructions | opened and read (PDF) |
| McAllister, arXiv:2002.03257 | prior nonconvex result, convex $`(p_0,p_1,1,\dots)`$ | opened and read |
| Beck–Sam–Woods, JCTA 115 (2008) | divisor-chain sequences (credit) | as cited by MR/McAllister; not opened |
| Brion's theorem (Beck–Haase–Sottile, math/0506466) | vertex-cone decomposition | standard; statement used is textbook |
| Bernoulli multiplication theorem, Faulhaber | §§1–2 | standard; recomputed numerically |

## 5. Prior work

Queries (December 2026): arXiv API title/abstract searches for "period sequence" AND Ehrhart;
"period collapse"; Ehrhart quasi-polynomial AND period AND convex; web searches for the
McAllister–Rochais question and for later papers citing McAllister (2020). Closest: McAllister
(2020) — arbitrary sequences only for nonconvex balls. No convex resolution found. Classification
`NO-EARLIER-MATCH`.

## 6. Reproducibility

Proof is computation-free. Added `checks/` (`SANITY-ONLY`, numpy + sympy + `Fraction`):
`test_caps.py` (1 s, all pivot formulas match brute force), `test_caps.py --signs` (4 s),
`test_wedge_cut.py` (1 s), `test_planar_end_to_end.py` (40 s; six targets realized, final convex
polygons with up to 301 vertices, period sequences confirmed by brute-force counting and equal to
the sum of local contributions). Separately, target (2,3) passed in ~12 min; target (1,6) (799
operations) was stopped unfinished after about 20 minutes and is not claimed. Commands, hashes and verbatim
expected lines in `checks/REPLAY.md`. Caveat recorded there: the planar test's cut package is a
cheaper variant of §5 (degree-0 invariance only), with the degree-1 least period checked by
brute force. Status ⬜→⚙️.

## 7. Changes made

- `2e79039` [Wave 3.7] Add statement, grafting-lemma appendix and prior-work section
- `aa59b82` [Wave 3.7] Make the scope and credit line precise
- `90eb170` [Wave 3.7] Add sanity-only lattice-count checks and replay instructions
- (this commit) [Wave 3.7] Add first-read review report (adds the campaign header line)

No mathematical repairs; the added paragraphs (n_base sign, Brion specialisation, sequential
grafts) make implicit steps explicit.

## 8. Open gaps and coordinator requests

No open gaps. Shared-file requests:

- `catalog.tsv`, Wave 3.7, `credit_and_scope_notes` → `McAllister–Rochais (2018) pose the period-sequence question for convex rational polytopes; Beck–Sam–Woods (2008) give divisor chains, McAllister–Rochais convex (1,p,1,…,1), and McAllister (arXiv:2002.03257) arbitrary sequences only for nonconvex polytopal balls plus convex (p0,p1,1,…,1). Claim: every (p0,…,p_{d−1},1) is the period sequence of a full-dimensional convex rational d-polytope.`
- `catalog.tsv`, Wave 3.7: `status` ⬜ → ⚙️, `has_checks` — → ⚙️; `RANKING.md` row 2: ⬜ → ⚙️.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25038504 (record created 10 December 2026, 08:01 UTC, after this
collection's public release at 07:26 UTC), Theorem 1, states the same theorem: every $(p_0,\dots,p_{n-1},1)$ is the
period sequence of a full-dimensional convex rational polytope in $\mathbb R^n$. The record's
construction (shear-and-shadow pieces with coordinate segments, convex unimodular assembly) is a
different route from the entry's (rational-apex caps, wedge lift, moment-matched packages, grafting).
The verdict is unchanged; the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.

## Ranked-closure campaign audit (2026-12-25)

Added `wave3_7_ranked_closure`, with the actual positive-dilation `dilatedLattice` count identity, positive constant leading coefficient, full-dimensional convex rational semantics, and the translation-divisibility iff proving every lower period minimal and the leading period one. The construction is entirely local; He's later record remains a prior-work comparison, not a Lean premise.

The strict 37-module cold replay exited zero with 97 reports using only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE3-7-SCOPE.md`.
