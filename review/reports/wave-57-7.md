---
id: Wave 57.7
rank: 253
path: results/number-theory-and-additive/wave-57-7-granvik-odd-row-sums/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — zero characterization and finiteness also proved in Lean, Left to Solve mo-501319 (PR #177295 opened 2 Dec, merged 5 Dec; closed 9 Dec 2026); the explicit formula is only in the entry
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: O(n) = 1_{odd}τ(n) − 1_{4 divides n}τ(n/4) + (−1)^{n+1}R(n), via Bringmann–Lovejoy's overpartition rank theorem and Mortenson's r_3 identity; checked against the recurrence for n ≤ 1500. The zeros are exactly A025052 minus {1, 4} (16, or 17 if Borwein–Choi's possible extra exception exists); the zero criterion is also in a parallel Lean record.
---

## 1. Statement reviewed

T is Granvik's array with T(n,1) = [n=1] and the recurrence of MO 501319 / OEIS A389524.
O(n) = Σ_{k odd ≤ n} T(n,k), the diagonal included. This matches the samples and A389526. The entry
correctly notes that the question's printed base case and floor cutoff disagree with the samples.

Theorem: O(n) = 1_{n odd}τ(n) − 1_{4|n}τ(n/4) + (−1)^{n+1}R(n), where R(n) counts ordered positive
(a,b,c) with a ≡ b (mod 2) and ab+bc+ca = n. Corollaries:
- O(n) = 0 iff n ≡ 2 (mod 4) and n is not of the form ab+bc+ca;
- the zeros are the 16 listed indices plus possibly one more above 10^11, with none more under GRH;
- the source's Q1 implication fails exactly at n = 1 and 4;
- §4 gives the column and bivariate generating functions for the edit's (m, p) array (the edit's question
  "is there a formula for the columns") and the column asymptotics.

This answers both original questions: Q1 is false as stated, and Q2 (finitely many zeros) is answered
unconditionally. The title and scope are accurate. I rewrote the scope line with exact dates.

## 2. Correctness

Read in full:
- **Overpartition step.** I checked the signed overpartition factorization f̄ = 1 − 2S: its series
  1 + 2q − 4q² matches the coefficients of B–L/A153181. Bringmann–Lovejoy Thm 1.1(i),
  f̄(−q) = −16𝓗(q) − Θ³/3, was opened, and the definitions match (Dyson rank, 𝓗 = −1/12 + ΣH(n)qⁿ).
  This gives O = τ/2 + α/4 = τ/2 + (−1)^{n+1}(4H + r_3/12) ✓.
- **Mortenson Cor. 6.3/6.4 (opened).** The parity bookkeeping is: for odd n,
  Σ(−1)^{r+s+t} = T_3 − 2A; for even n it is 2A − T_3 ✓.
- **Combination.** 3R = T_3 + 2A ✓. The reduced-form parametrizations of H(n) (n odd) and H(4m) were
  read for coherence. Rather than recheck each boundary weight by hand, I verified the end result
  numerically.
- **Zero analysis.** Odd n gives O > 0, 4 | n gives O < 0, and n ≡ 2 gives O = −R ✓. Odd n > 1 is
  represented by (1, 1, (n−1)/2) ✓, and 4 | n with n ≥ 8 by (2, 2, (n−4)/4) ✓. Borwein–Choi gives at most
  19 exceptions (18 known, the 19th > 10^11, none under GRH); abstract confirmed via Project Euclid, and
  the OEIS A025052 comment agrees.
- **§4.** I checked dF_k = x^k + p(x − x^k)F_{k−1}. The column formula and the bivariate generating
  function were verified symbolically against the recurrence in sympy (generic m, p). Taylor's
  (m,p) = (−1,1) formula also matches. The asymptotic was checked numerically at n = 3000 for
  (m,p) = (1,1), (2,3), k = 2..5, with ratios 0.998–1.000 drifting to 1.

Recomputation (scratch):
- O(n) from the recurrence, n ≤ 1500: equals both the closed formula and τ/2 + (−1)^{n+1}(4H + r_3/12)
  for every n.
- Zeros ≤ 1500: {2, 6, 10, 18, 22, 30, 42, 58, 70, 78, 102, 130, 190, 210, 330, 462} ✓.

No issue found.

## 3. Edge cases and hypotheses

n = 1 (O = 1) and n = 4 (O = −1) are the non-represented non-zeros ✓. A possible 19th Borwein–Choi
exception must be ≡ 2 (mod 4) by the representations above, so it would be a zero. Hence "16 or 17" ✓.
§4 asymptotics are stated for real m, p > 0; the nonvanishing of the numerator at 1/λ is clear there ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Bringmann–Lovejoy, arXiv:0712.0631, Thm 1.1(i) | f̄(−q) = −16𝓗 − Θ³/3 | PDF opened; statement and definitions read |
| Mortenson, arXiv:1702.01627 (BLMS 49 (2017) 770–783), Thm 1.2, Cor. 6.3–6.4 | r_3 in terms of signed ab+bc+ca counts | PDF opened; statements read |
| Borwein–Choi, Experiment. Math. 9 (2000) 153–158 | ≤ 19 exceptions, GRH | abstract (Project Euclid via search) and OEIS A025052 |
| Peter Taylor, MO comment 28 Sep 2026 | (−1,1) column recurrence and generating function | opened via SE API; formula checked symbolically |
| Left to Solve mo-501319, PR #177295 | credit (parallel Lean proof) | record page opened (Lean statements H1, H2; "closed through reduction 2026-12-09"). PR page opened via fetch: opened 2 Dec, merged 5 Dec 2026. Lean files not read (GitHub API not available in this session). |
| OEIS A389524 comment (Martinez Jaime, 27 Nov 2026) (added) | credit: distinct-partition interpretation of T | opened |

## 5. Prior work

Queries:
- Zenodo API: `"501319"`, `Granvik` (27 hits, none relevant), `"ab+bc+ca"` (two unrelated He records), `overpartition AND rank AND "class number" AND divisor`, `"A389526"`, `"A389524"`, `xy+yz+zx AND row sums`, `idoneal AND triangle AND zeros`, `Dyson rank AND overpartition AND "odd" AND column`, `"Bringmann" AND "Lovejoy" AND overpartition AND zeros`.
- arXiv: `abs:"xy+yz+zx"`, `abs:"ab+bc+ca"`, overpartitions/distinct parts/divisor/rank.
- OEIS: data search for O(n) (only A389526), and for the rank difference (A153181). Read A389524, A389526, A387793, A389573, A025052.
- MO thread: question, edit, and all comments. There are no answers.
- GitHub (Martinez Jaime folder; it does not treat odd columns).

Findings:
- The zero characterization (Q1 corrected) and finiteness (Q2) are in the Left to Solve Lean record.
  The H1/H2 statements are public since the reduction PR of 2 Dec 2026, and the proofs are recorded
  with closure on 9 Dec 2026. All of this falls in the window 2 Dec – 10 Dec 07:26 UTC, so the
  classification is PARALLEL-WORK.
- Only in the entry: the explicit formula for O(n) (rank/class-number bridge), the exact 16/17 count
  with GRH refinement (which also follows from H1 plus Borwein–Choi), and the general (m, p) formulas
  of §4.
- Pre-December context: Martinez Jaime's partition interpretation (27 Nov 2026) and Taylor's comment
  (28 Sep 2026, the (−1,1) columns). Neither gives the odd-column formula.

## 6. Reproducibility

No computation in the proof; nothing bundled. The packet's described n ≤ 2000 agreement replay is not
bundled. My scratch checks are listed in §2 and recorded in the proof file.

## 7. Changes made

- 4b87217 [Wave 57.7] Make the Left to Solve, OEIS and representation-theory credits precise

## 8. Open gaps and coordinator requests

No open gap.
- Add the "Independent overlapping work" notice for the Left to Solve Lean record mo-501319 (https://lefttosolve.com/p/mo-501319; reduction PR lefttosolve2/open-math-agents #177295, opened 2 Dec 2026, merged 5 Dec 2026; record closed 9 Dec 2026) with `review/tools/overlap_notices.py`, if the tool supports a non-Zenodo work. Exact UTC times could not be read: GitHub API access was not available in this session.
- `catalog.tsv` credit column: "Zero characterization and finiteness also proved in Lean, Left to Solve mo-501319 (PR #177295, 2–5 Dec 2026; closed 9 Dec 2026). (−1,1) column g.f.: P. Taylor, MO comment 28 Sep 2026. Uses Bringmann–Lovejoy (overpartition rank), Mortenson/Andrews–Crandall (r_3), Borwein–Choi (exceptions). Retained: explicit parity-filtered row formula, 16/17 count, general (m,p) column formulas."
- The `catalog.tsv` scope and `RANKING.md` blurb can stay. Suggested tightening: "MO 501319: explicit formula O(n) = τ(n)[n odd] − τ(n/4)[4 divides n] + (−1)^(n+1)R(n) for Granvik's odd-column row sums via overpartition rank; zeros exactly when n ≡ 2 mod 4 is not ab+bc+ca (also in a parallel Lean record), hence 16 or 17 zeros, exactly 16 under GRH; general (m,p) column formulas."
- Rank 253 looks about right.
