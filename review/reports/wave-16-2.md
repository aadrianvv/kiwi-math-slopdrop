---
id: Wave 16.2
rank: 70
path: results/enumerative-combinatorics/wave-16-2-pancake-prefix-reversal-full-test/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: PARALLEL-WORK — Blanco–Golubyatnikov–Konstantinova–Luo–Maslova, arXiv:2612.09987 (6 Dec 2026), Thms 4–5 give the full classification (odd boundary: (n−m)∤n) by the same boundary method; bulk is Lei–Zhao–Zhu–Wu arXiv:2610.30892
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The classification is correct and its Lean statement is exactly the entry's theorem (relative to two Jones statements, checked faithful), but the whole classification, with a closed-form boundary criterion, appeared in arXiv:2612.09987; credit rewritten and an unresolvable credit removed.
---

## 1. Statement reviewed

For 2 ≤ k < m < n, positions 0..n−1, r_j the reversal of the first j positions, a = n−m,
b = n−k, t = m+k−n: ⟨r_n, r_m, r_k⟩ = S_n iff gcd(a,b) = 1, one of n, m, k is ≡ 2, 3 (mod 4),
and either (t ≥ 0 and (n odd or t odd)) or (t = −1, n odd, and for every divisor 1 < c < n of
n some two positions with equal cyclic label mod c — labels = position along the n-cycle
D = PQP⁻¹Q⁻¹ starting at 0 — are sent by r_k or r_m to different labels mod c). This answers
the open problem of Blanco et al. (arXiv:2511.16959 v3, abstract and Problems 1–3, §1) in full.

Lean (`formalization/KiwiLean/Wave16_2.lean`, `prefix_reversal_classification`): for every
2 ≤ k < m < n, `group n m k = ⊤ ↔ arithmeticPositionTest n m k`, with hypotheses
`JonesFullCycleClassification` and `JonesThreeFixed`. Read the definitions `rev`, `group`,
`comm`, `oddLength` (s % 4 ∈ {2,3}), `dividerTest`, `arithmeticPositionTest`: they are the
entry's theorem verbatim. The two premises are implied by Jones (Bull. Aust. Math. Soc. 89
(2014)): the full-cycle premise is Thm 1.2(1) with the affine case as "n prime, every element
affine on a field of size n", the projective case as "every element acts by an injective
semilinear map on PG(d−1,K)" and the exceptional case weakened to n ∈ {11, 23}; the
three-fixed premise is Cor. 1.3 for k ≥ 3. Badge 🟡 and the SCOPES text ("checked relative to
two stated published Jones theorems") are accurate.

## 2. Correctness

Lean covers the whole classification modulo the two Jones statements, so I read only the
fidelity of those premises (above) and the proof text for coherence with Lean. Not covered by
Lean: the running-time claim and the optional one-reversal shortcut (not part of the theorem;
read for coherence only, not checked). Independent computation (scratch, not bundled): for
every odd n ≤ 401 and every boundary triple (m+k = n−1, gcd(a,b) = 1; 8022 triples) I computed
D, the cyclic labels and the positional test directly; the test is passed exactly when a ∤ n
(0 mismatches), and for n ≤ 31 the test together with the odd-generator condition agreed with
the sympy group order (including the four Lean-certified exceptional cases n = 11, 23).

## 3. Edge cases and hypotheses

k = 2 (covered by Blanco et al. I Thm 1; included in the Lean range); t = 0 (n = a+b odd); the
boundary needs a ≥ 3 (k = a−1 ≥ 2); exceptional degrees 11 and 23 are certified in Lean. The
Jones premises are used only for primitive groups containing an n-cycle or a cycle with ≥ 3
fixed points, matching Jones's hypotheses.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Blanco et al., arXiv:2511.16959 v3 (DMTCS 28:1, 2026) | source question; Thm 2 3-cycle (1 k k+2) for t = 0; m = n−1, n−2 families | opened (PDF): Problems 1–3, Thms 1–4, Conjs 2–5, proof of Thm 2 checked |
| Lei–Zhao–Zhu–Wu, arXiv:2610.30892 | Thm 3.1 (t < −1; even-n border), Lemma 3.2 (gcd), Lemma 3.3 (commutator, blocks, (h,h+2)-cycles) | opened and read in full; as cited |
| Jones, arXiv:1209.5169 = BAMS 89 (2014) 159–165, doi 10.1017/S000497271300049X | Thm 1.2(1), Cor 1.3 | opened, statements read; DOI correct |
| Blanco–Golubyatnikov–Konstantinova–Luo–Maslova, arXiv:2612.09987 | added (prior work) | opened, §§1–5 read |
| "Kolin Huang's Conj. 5 proof" (old scope line) | credit only | could not resolve: arXiv author search and web search found nothing; removed. Original wording: "Credits Blanco et al. v3, Lei–Zhao–Zhu–Wu (arXiv:2610.30892) bounds/boundary regimes, and Kolin Huang’s Conj. 5 proof; retained scope is the residual arithmetic-plus-positional triple classification." One side of Conj. 5 is Cor. 2 of arXiv:2612.09987 |

## 5. Prior work

Queries: arXiv API `all:"prefix reversals"` (sorted by date), `all:pancake AND all:generating AND
all:symmetric`, `au:Huang_Kolin`; web search "Kolin Huang prefix reversals conjecture symmetric
group Blanco". Found arXiv:2612.09987 (Blanco, Golubyatnikov, Konstantinova, Luo, Maslova,
"Generating the symmetric group by three prefix reversals-II", 6 Dec 2026, marked preliminary):
Thm 3 (primitive ⇒ ⊇ A_n), Thm 4 (A_n ≤ H iff (c = −1, n odd, gcd(k+1,n+1) = 1, k+1 ∤ n) or
(c ≥ 0, gcd(s,l) = 1, n or c odd)), Thm 5 (equivalent list), Cor. 2–4 (Conjectures 2–5 of the
first paper). Translating (c = t, s = a, l = n−t): their criterion is the entry's with the
positional test replaced by a ∤ n, which I confirmed computationally to be equivalent (§2). Their
Prop. 6 uses the entry's boundary method (an n-cycle from three reversals, r_k fixing more than
(n+1)/2 points, Jones's theorem plus an involution fixed-point bound). The bulk t ≥ 0 argument is
largely Lei et al. Lemma 3.3 (the entry says so). Classification `KNOWN-RESULT`: the full
statement is in the literature in a stronger (closed-form) presentation. The repository does not
record when the entry was written (its scope line cites Lei et al., Oct 2026; the repository
publication commit is 10 Dec 2026), so independence can be neither established nor excluded.
What remains specific to the entry is the premise-relative Lean replay.

## 6. Reproducibility

The theorem-critical computation (orders of the four exceptional groups) is inside the Lean
replay (not built, per brief). `python3 …/checks/replay_pancake_overlap.py` (no arguments):
exit 0 in 50.5 s, output 787/390/351, 361 diagonals, 10052 orbit counts. The baseline recorded
exit 124 at a 150 s limit (probably machine load); it runs as shipped. Added a Reproducibility
section with command, expected output, runtime, and the note that the script does not test the
odd-boundary criterion.

## 7. Changes made

- ea44d89 [Wave 16.2] Credit arXiv:2612.09987 and remove unresolvable credit
- (this commit) [Wave 16.2] Add review report

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Credits Blanco et al. v3 and Lei–Zhao–Zhu–Wu (arXiv:2610.30892); the complete classification with the closed-form odd boundary (n−m)∤n is Thms 4–5 of Blanco et al. II, arXiv:2612.09987 (Dec 2026), by the same boundary method; this entry is an equivalent positional formulation with a premise-relative Lean replay."
- `catalog.tsv` scope summary / `RANKING.md` blurb: "Which triples of prefix reversals generate the full symmetric group? — An equivalent positional form of the classification also given (in closed form) by Blanco et al. II, arXiv:2612.09987; Lean replay relative to Jones's theorem."
- Rank 70 looks too high: the result is now a known theorem (with a simpler criterion) and the bulk method is Lei et al.'s; its residual value is the formal replay.
- `review/replay-baseline.tsv`: this script exits 0 in ~50 s on an unloaded core (baseline 124 was a timeout).
