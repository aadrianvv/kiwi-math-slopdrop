---
id: Wave 48.6
rank: 197
path: results/number-theory-and-additive/wave-48-6-permuted-squares-all-residues/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: ALTERNATIVE-PROOF — ring theorem is She–Luo arXiv:2606.18311 Thm 1.1 (16 Jun 2026); field threshold extends MO answer 316799 (2018)
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Second proof of She–Luo's theorem (all odd m ≥ 11) with at most three disjoint swaps, plus an exact certificate for 73 small moduli, and the odd field threshold q ≥ 11 (uniform two-swap argument for q ≥ 23); argument and replay check out, credit made precise.
---

## 1. Statement reviewed

(a) For every odd m ≥ 11 and n = (m−1)/2, {Σ_{i≤n} i²π(i)² mod m : π ∈ S_n} = Z/m.
(b) For odd q with Q the nonzero squares of F_q, {Σ_{a∈Q} a·π(a) : π ∈ Sym(Q)} = F_q iff q ≥ 11.

Source: MO 316699 (Z.-W. Sun, 2 Dec 2018). Question 1 is (a) phrased with n > 4. Question 2 asks about
Sun's field conjecture (char F_q > 3). (b) answers it: false at q = 5, 7, true for all other admissible q,
and it also covers char 3. Title and scope line match. The header already credits She–Luo for (a).

## 2. Correctness

Read in full:
- Swap identity: transposing i, j changes the sum by −(i²−j²)², and disjoint swaps add ✓.
- Three squares mod odd m: Cauchy–Davenport/pigeonhole mod p, then a nonsingular choice (t = 0 uses
  z = 1 and −1 = x²+y²), Hensel through the coordinate with unit derivative, then CRT ✓.
- Unit parametrization: a = (v+u)/2, b = (v−u)/2, v = x/u, so a² − b² = x, a ≢ ±b, and the class
  representatives lie in {1..n} ✓. Forbidden conditions: a = ±r gives u² ∓ 2ru + x, b = ±r gives
  u² ± 2ru − x, a = 0 and b = 0 give u² ± x. That is 4·4 + 2 = 18 monic quadratics ✓.
- Root bound R(p^e) (p^{⌊e/2⌋} for a zero discriminant, ≤ 2p^s when v(D) = 2s < e) ✓. I checked it by
  brute force: the maximum root count equals R(p^e) for p^e ∈ {3, 9, 27, 81, 5, 25, 125, 7, 49}.
- Exceptional set: r(p^e) is increasing, r(p) = (p−1)/2, so p ≤ 37. I independently recomputed
  {odd m ≤ 2·10^6 : φ(m) ≤ 18R(m)} by factoring: 78 moduli, the largest 1323, the same as the script ✓.
- Field, q ≥ 23: there are q−1 pairs (u,v) with u² − v² = x, at most 4 have a zero coordinate, so there
  are ≥ (q−5)/4 > 4 square pairs, i.e. ≥ 5. At most 4 meet the first swap. Every element is a sum of two
  squares. This holds regardless of the identity value ✓. For q < 23 the only odd prime powers ≥ 11 are
  the primes 11, 13, 17, 19, which (a) covers since the labelled squares are distinct ✓. The failures at
  q = 3, 5, 7, 9 are recomputed by the script ✓.
- Sanity check (scratch): at most 2 disjoint swaps cover F_q for q = 23, 25, 27, 29, 49 ✓.

No issue found.

## 3. Edge cases and hypotheses

At m = 15, residue 4 is not reachable with ≤ 3 disjoint swaps (confirmed exhaustively). The
3-cycle-containing witness (1,2,4,5,7,3,6) is checked by the script. For x ≡ 0 the swap is omitted.
For composite m the quadratics' roots need not be units, and R counts all roots ✓. Sun's conjecture
excludes characteristic 3, and the entry states its threshold for all odd q, which includes q = 9 and 27.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| She–Luo, arXiv:2606.18311v1 (16 Jun 2026), Thm 1.1, Lemma 2.1 | credit only: same ring theorem | PDF opened and read in full |
| MO 316699 question, answers 316780 and 316799, Sun's comment | credit: swap identity, 2018 field argument, q = 9 exception | opened via SE API, read in full |
| Sun, *New conjectures in number theory and combinatorics* (2021), Conj. 11.8 | credit (as cited by She–Luo) | not opened |

## 5. Prior work

Queries:
- Zenodo API: `"316699"`, `"permutations of squares"`, `Sun AND permutation AND squares AND "complete residue system"`, `"2606.18311"`, `She AND Luo AND permutations AND squares`, `squares AND "finite field" AND permutation AND "dot product"`, `title:permutations AND title:squares` (one unrelated hit, "Squares of 312-avoiding permutations"), and others: no match.
- arXiv API: `abs:"complete residue system" AND abs:permutation`, `abs:Sun AND abs:conjecture AND abs:permutations AND abs:squares`, `abs:"nonzero squares" AND abs:permutation AND abs:"finite field"`: nothing relevant.
- Semantic Scholar: citations of 2606.18311: none.
- Web search for Sun's field conjecture: found only unrelated Sun permutation conjectures (Ge–Sun, Wu–Wang, Luo–She circular permutations).

What was already proved:
- (a) in full by She–Luo, 16 June 2026, before 2 Dec 2026, so KNOWN for the statement. Their proof uses a
  different method: up to ~n/2 disjoint swaps (i, n+1−i), and subset sums of squares fill [129, Σ_n−129].
  Their small cases n ≤ 20 rest on an unpublished computation.
- (b) for primes q ≥ 11 follows from (a) (She–Luo). The 2018 answers give the reduction for prime
  q ≡ 3 (mod 4) and a "large q" argument for q ≡ 1 (mod 4).

What the entry adds:
- a bounded-swap (≤ 3, one exception) alternative proof of (a), with a replayable certificate;
- the explicit uniform field bound q ≥ 23 for all odd q, including prime powers, which closes the exact
  threshold.

The field part is a short completion of answer 316799's method. Classification: ALTERNATIVE-PROOF.

## 6. Reproducibility

`python3 checks/check-square-dot-residues.py`, run from the entry directory in a clean worktree: exit 0,
2.0 s, output exactly as now recorded in the proof file (73 moduli, 17815 witnesses, small fields, GF(9)
has 5 sums). This matches replay-baseline.tsv. The code covers every residue of every exceptional
modulus. Witnesses are re-evaluated with exact integer arithmetic. Seeded randomness is used only to
find witnesses. There is no hard-coded expected value except the list-size assertions, which I
recomputed independently. Added: a Reproducibility section with the command, runtime, expected output
and role.

## 7. Changes made

- b33faa9 [Wave 48.6] Detail the She–Luo and 2018 credits, document the theorem-critical replay

## 8. Open gaps and coordinator requests

No open gap.
- `catalog.tsv` credit column: "Ring theorem (all odd m ≥ 11, so all prime fields) is She–Luo, arXiv:2606.18311 Thm 1.1 (16 Jun 2026), by a different method. Swap identity and large-field argument for q ≡ 1 mod 4: MO answers 316780 and 316799 (2018). New: ≤3-swap alternative proof with replayable certificate; uniform field bound q ≥ 23 and the exact odd field threshold."
- `catalog.tsv` scope / `RANKING.md` blurb: "MathOverflow 316699: second proof of She–Luo's theorem (all odd moduli m ≥ 11) using at most three swaps plus an exact certificate for 73 small moduli; for odd finite fields the square dot products cover F_q exactly when q ≥ 11 (Sun's field conjecture fails only at q = 5, 7)."
- Rank 197: the headline ring theorem is She–Luo's, and the field threshold is a short completion of the 2018 argument. Consider moving it down.
