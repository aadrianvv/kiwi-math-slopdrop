---
id: Wave 12.2
rank: 229
path: partials/wave-12-2-fundamental-period-two-counterexample/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — source Archer–Laudone (arXiv 2407.06338; EJC 32(4) P4.19, 2025) asks whether its bound is sharp; He's Zenodo 25033302 (10 Dec 2026) is a different result
replay: ADDED-PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Two indecomposable θ-swapped permutations of length 12 (and another pair at 13) show Archer–Laudone's recurrence lower bound for #{θ²(π)=π} is strict for every n ≥ 12; independent exhaustive search confirms f₁₂ = 937, f₁₃ = 1747 and that these are the only atoms of sizes 10–13.
---

## 1. Statement reviewed

f_n = #{π ∈ S_n : θ²(π) = π}, θ = fundamental bijection (cycles written max-first, ordered by
increasing max, parentheses erased). Source: Archer–Laudone, arXiv 2407.06338v1 §6 (Question 6.1,
Proposition 6.2: f_n ≥ f_{n−1}+f_{n−2}+2f_{n−4}+2f_{n−9} for n > 9; "It is possible this inequality is
sharp", true iff no atoms of size ≥ 10; table f_1..f_11); identical text in the journal version, EJC
32(4) (2025) #P4.19, as Question 33 / Proposition 34 (PDF opened). Entry's theorem: the two displayed
length-12 permutations are indecomposable and swapped by θ, so f_n ≥ (old RHS) + 2f_{n−12} for n ≥ 12
(f_0 = 1) and the old bound is strict for all n ≥ 12; a second pair at 13 adds 2f_{n−13}; exact screen
gives f_12 = 937, f_13 = 1747 with exactly one atom pair at each of 12, 13. The entry correctly says the
exact enumeration (Question 6.1) is not solved. Definition of θ matches the source (p. 3).

Lean (`formalization/KiwiLean/Wave12_2.lean`, `Wave12_2Count.lean`, statements read): `length_twelve`,
`length_thirteen` : ∃ distinct atoms p, q of that length with θ p = q, θ q = p (atom = permutation of
range with no proper prefix a permutation of an initial range) — exactly the displayed pairs;
`lower_bound_twelve : 937 ≤ fixedCount 12` (direct sums of the known atoms are fixed);
`recurrence_strict_at_twelve`, with hypotheses fixedCount 11 = 502, 10 = 271, 8 = 78 taken from the
source's table, proves strictness at n = 12. θ is defined in `Wave33_1.lean` consistently with the
source. Not covered by Lean: the atom-wise action of θ (source lemma) and hence the inequality for all
n ≥ 12; exactness f_12 = 937 (only ≥), f_13, and uniqueness of the atom pairs. The badge text
("Two atoms at lengths 12 and 13 are checked; a hybrid checks strictness at 12, not the infinite
extension") is accurate.

## 2. Correctness

Read in full (the proof is short). Recomputed by hand from the one-line words: the cycle form of a
is the single 12-cycle with entries of b; b's cycles (3)(6)(11,9,7,10,4)(12,8,5,2,1); prefix maxima of
a as stated ✓. The extension to all n ≥ 12 uses the source's Lemma 2.1 (θ commutes with direct sums,
preserves indecomposability; opened) ✓. The search lemma "a_i = n, i < n ⇒ a_{i+1} = i" is correct:
the last letter of θ(a) is a^{-1}(n), and in a = θ(b) the letter after n is b(n).

Independent computation (C++, scratch, then bundled): plain enumeration of all n! permutations for
n ≤ 12 (12: 68 s) and a DFS pruned by the lemma for n ≤ 13 (13: 3 min 7 s). Both give f_n =
1,2,3,7,12,23,41,78,145,271,502,937 (n = 1..12) and f_13 = 1747; atoms 1,1,0,2,0,0,0,0,2,0,0,2,2,
with exactly the displayed pairs at 12 and 13. Recurrence check: 502+271+2·78+2·3+2·1 = 937 and
937+502+2·145+2·7+2·2+2·1 = 1747 ✓.

## 3. Edge cases and hypotheses

f_0 = 1 convention needed for the n = 12 term (as in the source's recurrence). The source's bound is
stated for n > 9; strictness claimed for n ≥ 12 only ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Archer–Laudone, arXiv 2407.06338v1 §6; EJC 32(4) (2025) #P4.19 | question, bound, atom-wise action (Lemma 2.1), f_n table | both PDFs opened, §§2, 6 / Q33–Prop 34 read |

The "related research registry entry" mentioned in the proof is not identified; it is not used.

## 5. Prior work

arXiv: `abs:"fundamental bijection"` (8: the source, 2505.05651 on vincular patterns in cycles,
2110.11146 on shallow permutations, 2609.18502 on RSK and unrelated uses; none on θ²-atoms), `all:"fundamental bijection" AND all:Archer` (1:
source). OEIS: 1,2,3,7,12,23,41,78,145,271,502 and two shifted windows: no match. Zenodo:
`"fundamental bijection"` (4), `"2407.06338"` (0), `Archer AND Laudone` (5), `"fundamental bijection"
AND irreducible` (0). Two relevant records, both read:
- Z. He, 10.5281/zenodo.25033302, created **2026-12-10 05:03 UTC** (inside the 2–10 Dec window): a
  coefficient-extraction formula for F(n,k) = #{θ^k(w) = w} (exponential-size circuit) plus a
  counterexample to Conjecture 32. No values, no atoms, nothing on the sharpness of Prop. 6.2. Not the
  same theorem; not PARALLEL-WORK, but it is a nominal "answer" to Question 6.1, which the entry
  leaves open.
- T. Newton, 10.5281/zenodo.24876832 (5 Dec 2026): Conjectures 31–32 for pattern-avoiding classes;
  nothing on unrestricted θ²-atoms.
Classification NO-EARLIER-MATCH.

## 6. Reproducibility

No check was bundled; the text described a screen and a forward replay that were not in the
repository. Added `checks/count_theta2_fixed.cpp` and `checks/REPLAY.md`. Replayed from the worktree:
`g++ -O2 -o c checks/count_theta2_fixed.cpp; ./c n` for n = 1..12 → table above (n = 12: 14 s); the
n = 13 value was obtained with the identical-logic scratch program (3 min 7 s). Role: the headline is
certified without computation (and in Lean); the exact values/uniqueness are computation-dependent
(MIXED). The status line is left as it is (the entry is 🟡, not ⬜).

## 7. Changes made

- c45ed5f [Wave 12.2] Add exhaustive replay, journal numbering and prior-work section

## 8. Open gaps and coordinator requests

No open gap; no Lean-statement mismatch. Requests:
- `catalog.tsv` credit column (currently empty): "Bound, atom reduction and f_n for n ≤ 11: Archer–Laudone (arXiv 2407.06338; EJC 32(4) P4.19, Question 33/Prop. 34). Retained scope: atom pairs of sizes 12 and 13, strictness for all n ≥ 12, exact f12 = 937, f13 = 1747. A general coefficient formula for θ^k-fixed counts is in Z. He, Zenodo 10.5281/zenodo.25033302 (10 Dec 2026), a different result."
- `review/computation-roles.tsv`: Wave 12.2 now has a bundled check, role MIXED (headline needs none).
- Rank 229 is fine for a small counterexample.
