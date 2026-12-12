---
id: Wave 44.8
rank: 91
path: results/graphs-and-algorithms/wave-44-8-cubic-half-cycle-exponential-saving/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — McKay's MO 143882 / IML 2014 Problem 8.1 (trivial 2^(n/2+2)); Lean PR 217301 gives 3·2^(n/2−2); method in the style of Eppstein's Hamiltonian-cycle branching bound
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The chord-count split and the scheduled 4(4/3)^W 2^b branching bound are correct and give O(2^(59n/120)) half-length cycles in any cubic graph; no earlier exponential saving was found, and the source's restatement in the IML problem collection and the branching method are now credited.
---

## 1. Statement reviewed

There is C such that every simple cubic graph on n vertices has at most C·2^{59n/120} cycles of
length n/2 (unoriented; graph need not be connected). Source: MO 143882 (McKay, 2013-10-03,
fetched via the Stack Exchange API: question and comments, no answers): "what is a good upper
bound on the number of cycles of length n/2", with the random average Θ((4/3)^n/n) and the
"silly" bound 2·2^{n/2+1}; "Where's the truth?". The entry answers the upper-bound request with
an exponential improvement and says explicitly that the truth is not determined: the scope line
is accurate. The statement was made explicit (constant, unoriented, disconnected allowed).

## 2. Correctness

No Lean. Checked in full:
- Many chords: induced edges k+h, boundary k−2h, complement has m' = 3N/2−2k+h edges and
  cycle-space dimension ≥ N/2−k+h; (C, even subgraph of complement) ↦ union is ≤ 2-to-1 because an
  even subgraph of a cubic graph is a disjoint union of cycles with ≤ N/k ≤ 2 components of length
  k; the component space has dimension N/2+1; so #C with h ≥ q+1 is ≤ 2^{k+1−q}; ≤ 2 components.
- Few chords: schedule correctness (a bad step is charged to the chord from x to a later path
  vertex; v_0 is deleted at the start so the closing edge is never charged; distinct bad steps
  give distinct chords); head degree ≤ 2; the weight monotonicity (every edge loss ≥ 1/4).
- All branching cases, including the coincidences the text does not spell out: when v's other
  neighbour y equals the forced next vertex z (cases deg 2/2 nonadjacent, 3/3 adjacent, 2/3
  choosing the degree-2 vertex), the total charged to that vertex is its original weight, which
  is 1 if it can continue and the branch is dead otherwise; the claimed decreases (≥ 5/2, ≥ 5/2,
  {2, 3}) still hold. Inequalities: (4/3)^5 = 1024/243 > 4; (3/4)^2+(3/4)^3 = 63/64.
- Counting: ≤ (q+1)(ek/q)^q ≤ (q+1)(3k/q)^q schedules, (3k/q)^q ≤ 180^{n/120} ≤ 2^{8n/120};
  (4/3)^12 = 31.57… < 32, so log2(4/3) + 9/120 < 59/120 strictly, absorbing poly(n).
No issue found.

## 3. Edge cases and hypotheses

q = ⌊n/120⌋ > 0 needs n ≥ 120; smaller n are absorbed in C. Components of order < k have no
k-cycle. The base case (≤ 2 remaining steps, ≤ 4 completions) is consistent with the induction
needing ≥ 3 remaining steps in the branching cases.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 143882 | source | opened (SE API: body, comments) |
| lefttosolve.com/p/mo-143882 (PR 217301) | prior bound 3·2^(n/2−2), random average | page opened; Lean file not opened (GitHub unreachable from this environment) |
| Dvořák et al., arXiv:1907.12091 | distinction (total cycles) | not opened; cited only as a different quantity |
| (added) Markström, arXiv:1511.00270, Problem 8.1 | restatement of the question | opened, §8.1 read |
| (added) Eppstein, arXiv:cs/0302030 (JGAA 11 (2007)) | method comparison (O(2^{3n/8}) Hamiltonian cycles) | abstract read; journal data (JGAA 11 (2007) 61–81, doi:10.7155/jgaa.00137) via Crossref |
| (added) Entringer–Slater; Aldred–Thomassen (15/16) | context: total cycle count | from a search-result summary; not opened |

## 5. Prior work

Queries: arXiv API `abs:cubic AND abs:"number of cycles"`, `abs:"cubic graph" AND abs:cycles AND
abs:length AND abs:"upper bound"`, `abs:"subcubic" AND abs:"number of cycles"`, `abs:"maximum
degree 3" AND abs:"number of" AND abs:cycles`, `abs:"number of hamiltonian cycles" AND abs:cubic`,
`abs:"cycles of length" AND abs:"bounded degree" AND abs:count*`, `abs:"long cycles" AND abs:cubic
AND abs:number`; web search for the question. Findings: the question reappears as IML 2014
Problem 8.1 with no progress; the only bound found is the Lean 3·2^{n/2−2} (constant factor).
No exponential saving found. The few-chord bound is a measure-and-conquer branching argument in
the style of Eppstein's Hamiltonian-cycle bound (credited as method, not as a result).
NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 checks/replay-cubic-half-cycle-saving.py` from the entry directory: exit 0, 5.2 s,
"108 cubic inputs, 1510712 scheduled search states, 8640 rooted cycles, 646 padding images"
(baseline: same line, 20 s). Code read: exact integer check of completions ≤ 4(4/3)^W 2^b at
every reachable state for every schedule, schedule ≤ chords for every rooted cycle, padding map
≤ 2-to-1 for n ≤ 12; n ≤ 16 only. SANITY-ONLY. Added a Reproducibility section.

## 7. Changes made

- d36d95d [Wave 44.8] Make statement precise, credit source, IML restatement and method
- (this commit) [Wave 44.8] Add review report

## 8. Open gaps and coordinator requests

No gaps. Shared-file request — `catalog.tsv` scope/credit column: "McKay's MO 143882 (also IML
2014 Problem 8.1) gives the random average and the trivial 2^(n/2+2); a public Lean proof
(PR 217301) gives 3·2^(n/2−2). New: worst-case O(2^(59n/120)) via a chord split and an
Eppstein-style weighted branching bound; sharp growth open." Rank 91: fine; the saving is small
(exponent 0.4917 vs 0.5), which could justify a slightly lower rank (coordinator's call).
