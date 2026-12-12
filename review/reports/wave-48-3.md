---
id: Wave 48.3
rank: 220
path: self-posed/wave-48-3-many-strongly-balanced-graphs/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — even-order strictly balanced count exp(−O(n))n^m is Hershko–Zhukovskii, arXiv 2405.09146 (May 2024; JSL 2026) Thm 2.1; this adds odd orders, strict strong balance, girth Ω(log n)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: For fixed 1 < a ≤ A and an ≤ m ≤ An, the number of labelled Hamiltonian, strictly strongly balanced graphs of girth ≥ ⌊γ log n⌋ is exp(±O(n)) n^m; the pairing/local-lemma argument checks out step by step; the even-order strictly balanced growth rate was already Hershko–Zhukovskii's.
---

## 1. Statement reviewed

Fix 1 < a ≤ A. There are γ > 0 and, for n ≥ n₀(a, A), uniformly in an ≤ m ≤ An, between
exp(−O(n)) n^m and exp(O(n)) n^m labelled graphs on [n] with m edges that are Hamiltonian, have
girth ≥ ⌊γ log n⌋, and are strictly strongly balanced: e(G[S])/(|S| − 1) < m/(n − 1) for every
proper S with |S| ≥ 2 (which implies strict balance). The source (MO 428224, opened with answers
and comments via the API) asks whether the number of balanced graphs with ⌈αn⌉ edges is
n^{(1+o(1))αn}; the theorem answers this affirmatively for all n (logarithmic count m log n + O(n))
inside a much smaller class. "Self-posed follow-up" is accurate: the MO question's growth rate
for even n was already Hershko–Zhukovskii's, which the file says. The statement is implicitly for
large n (the proof takes n large at several points); I record this in §3 rather than editing the
theorem. No Lean badge.

## 2. Correctness

There is no computation; the verdict rests on my reading of every estimate:
- §1 deterministic bound: each cyclic interval of length ℓ carries ⌊L·j/n⌋ − ⌊L·i/n⌋ stubs,
  within 1 of Lℓ/n; hence s ≤ Lk/n + c and e(G[S]) ≤ (k − c) + s/2 ≤ mk/n − c/2 ✓. With
  mk/n − m(k−1)/(n−1) = (m/n)(n−k)/(n−1), a violation needs c ≤ 2A and n − k > (n−1)/(4A) ✓;
  such sets number O(n^{2C₀}) ✓. I also tested the inequality e(G[S]) ≤ mk/n − c/2 on every
  subset S for random pairings with 6 ≤ n ≤ 14 and all n < m ≤ 3n (2.55·10⁶ sets): no violation.
- §2 small sets (K < k ≤ εn): required internal pairs ≥ δk − A + c ≥ δk/2 once K > 2A/δ ✓;
  #pair-sets ≤ s^{2t}/(2^t t!), each with probability Π(L − 2j + 1)⁻¹ ≤ (δn)^{−t} when
  ε ≤ δ/D ✓; with t! ≥ (t/e)^t and t ≥ δk/2 this is (C₁k/n)^t, C₁ = eD²/δ² ✓; n^{−δk/5} for
  k ≤ √n and ≤ 2^{−δ√n} beyond ✓; the union over O(n^{2C₀}) sets is o(1) with δK/5 > 2C₀ + 2 ✓.
- §2 large sets (εn ≤ k ≤ n − (n−1)/(4A)): mean internal pairs ≤ (m−n)(k/n)² + O(1), required
  count exceeds it by (m/n − 1)k(1 − k/n) − O(1) = Ω(n) ✓; switching bound 2 per exposed pair,
  L/2 = O(n) steps, Azuma gives exp(−Ω(n)) ✓.
- §3 girth: bad events = residual edge sets closing cycles of length ≤ h (loops, residual–residual
  and fixed–residual parallels included); count B₀^h n^t (B₀^h n^{t−1} through a given stub),
  probability ≤ (δn)^{−t}, so Σ Pr ≤ B^h and through a stub ≤ B^h/n ✓. Lu–Székely Theorem 3
  (opened: the conflict graph of canonical events {matchings ⊇ M} in K_N is a negative
  dependency graph) and Lemma 1 (lopsided LLL) apply; with x_i = 2Pr(A_i), neighbours' sum
  ≤ 2h·2B^h/n = o(1) since B^h ≤ n^{1/4} ✓; Pr(𝓔) ≥ exp(−4B^h) ✓. Conditional bound
  Pr(Q | 𝓔) ≤ Pr(Q)Π_{conflicting}(1 − x_i)⁻¹: numerator by Theorem 3 applied to the family
  plus Q, denominator by the standard LLL induction ✓; factor ≤ exp(8tB^h/n) ≤ 2^t ✓. Large-set
  failure after conditioning ≤ exp(−Ω(n) + 4B^h) ✓. Sets of size ≤ K ≤ h induce forests on 𝓔
  and are fine since m/(n−1) > 1 ✓.
- §4 counting: (n−1)!/2 cycles × exp(−O(n^{1/4}))(L−1)!!/(D!)^n residual graphs, each final
  graph counted ≤ (D+2)^n times; log(L−1)!! = (m − n) log n + O(n) ✓. Upper bound
  C(C(n,2), m) ≤ (e n²/(2m))^m = exp(O(n)) n^m ✓.
No error found. Confidence medium only because the argument has many constants and no
independent check of the probabilistic part is possible by computation.

## 3. Edge cases and hypotheses

a > 1 fixed is used (δ = a − 1 in every tail); densities m = n + O(1) are excluded (Hershko–
Zhukovskii cover them for even n). The theorem is for n ≥ n₀(a, A); for small n the class may be
empty and the lower bound would fail without that proviso. The degree bound D = D_A is
⌈2(A − 1)⌉-ish and uniform ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Lu–Székely, arXiv 0905.3983 | Theorem 3 (negative dependency for matchings of K_N), Lemma 1 | PDF opened; §§1, 3 read |
| Hershko–Zhukovskii, arXiv 2405.09146 v1; JSL 2026 doi:10.1017/jsl.2026.10271 | prior result (Thm 2.1, Remark 2.3) | arXiv PDF opened, §2 read; DOI resolves (journal text not accessible) |
| Ruciński–Vince, J. Graph Theory 10 (1986) 251–264 | equidistribution idea, existence | Crossref metadata; linked PDF resolves (HTTP 200), not read |
| McKay–Wormald (via MO answer) | context | MO answer read |

## 5. Prior work

MO 428224: one answer (McKay, regular graphs), comments confirm fractional density is
uncovered. arXiv: `abs:"strongly balanced"` (6, unrelated), `abs:"strictly balanced" AND
abs:"number of"` (14: subgraph-count/large-deviation papers, none counting balanced graphs),
`abs:"balanced graphs" AND abs:enumeration` (1, unrelated), `abs:"strictly balanced" AND
abs:girth` (0); author search Hershko–Zhukovskii (2405.09146 only). Semantic Scholar citations of
2405.09146: none listed. Zenodo: `"428224"`, `description:"Hershko"` (1, unrelated),
`description:"random balanced graph"` (0), `description:"strictly balanced"` (11),
`description:"balanced graphs"` (3), `description:"strongly balanced"` (9), `description:"Rucinski"
OR description:"Ruciński"` (7): none on counting balanced graphs. Classification NEW-EXTENSION of
Hershko–Zhukovskii Theorem 2.1 (strictly balanced, asymmetric, even n, n+2 ≤ m ≤ cn): added are
odd n, strict strong balance, girth Ω(log n), Hamiltonicity and bounded degree (their asymmetry
and near-n densities are not claimed here). The method (Hamilton cycle + equidistributed extra
degree) is theirs and Ruciński–Vince's; the pairing model with LLL conditioning is standard
(Lu–Székely).

## 6. Reproducibility

No computation is used or bundled. The scratch test of §1 described above is SANITY-ONLY and
was not added to the repository.

## 7. Changes made

- 18907b7 [Wave 48.3] Add verification header and prior-work section
- [Wave 48.3] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit column: "Even-order strictly balanced growth rate: Hershko–Zhukovskii,
  arXiv 2405.09146 (2024; JSL 2026), Thm 2.1. Pairing local lemma: Lu–Székely, arXiv 0905.3983,
  Thm 3. Equidistribution: Ruciński–Vince (1986)."
- Scope column is accurate as is.
- Rank 220 looks right (an extension of a known growth rate).
