---
id: Wave 48.5
rank: 141
path: self-posed/wave-48-5-cyclic-fourier-permanent-padic/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Graham–Lehmer 1976 (permanent of Schur's matrix: partition expansion, p-integrality, P_p ≡ p! mod p³) and Wang–Zhang 2026 (unique minimal valuation) give the level-wise facts; the inter-level congruence A_k ≡ A_{k−1} mod p^k is added
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The p-adic stabilization A_k ≡ A_{k−1} (mod p^k) of S(p^k)/(p^k)! and the digit statement are correctly proved; S(n) is the permanent of Schur's matrix, and Graham–Lehmer (1976) — uncredited in the entry — already had the partition expansion, the p-integrality of A_k and the k = 1 digit statement for p ≥ 5; credit rewritten accordingly.
---

## 1. Statement reviewed

For odd p and A_k = S(p^k)/(p^k)!, S(n) = per[ζ^{jk}] (ζ = e^{2πi/n}): A_k ∈ 1 + pZ_p, A_k ≡ A_{k−1}
(mod p^k) for k ≥ 1, hence a p-adic limit A_∞ with A_k ≡ A_∞ (mod p^{k+1}); and A_k ≡ 4 (mod 9) for
p = 3, A_k ≡ 1 (mod p²) for p ≥ 5, all k ≥ 1. Source MO 316836 (Sun 2018, fetched via API, two
answers read): asks whether S(n)/n ∈ Z for odd n and S(p) ≡ −p (mod p²); the entry is a
self-posed follow-up. Header category accurate.

## 2. Correctness

Read in full. Partition expansion via Möbius inversion (μ(0̂,P) = Π(−1)^{|B|−1}(|B|−1)!, inner sum
n·[block sum ≡ 0]); one-block term n!. Splitting increment k − v_p(u·C(c−1,u)) re-derived
((u−1)!(c−u−1)!/(c−1)! = 1/(u·C(c−1,u))) and its lower bound 1 via Kummer (at most k−1 carry
positions since c−1 < p^k, none in the low v_p(u) digits); two-block depth k − v_p(b) via
C(p^k−1, b−1) a unit (Lucas) and v_p(n−b) = v_p(b); filter Δ ≥ k − v_p(b_i) + r − 2. Comparison:
E ≥ 1 and v_p(b_i) ≥ E (uses k ≥ D and v_p(r!) ≤ r − 2 for odd p, r ≥ 2 — checked); translation by
p^{k−E} preserves zero sums; stabilisers in a cyclic p-group are trivial or contain the order-p
subgroup, so non-fixed orbits have size p^E; fixed ordered partitions are unions of cosets of
⟨p^{k−1}⟩ with coset sum px (p odd), giving the bijection with level k−1 and sizes b/p; weight
ratio W_k(b)/W_{k−1}(b/p) = Π u(b_i)/u(p^k) (u = product of p-free integers ≤ ·) — re-derived,
≡ 1 mod p^E since all b_i are multiples of p^E; valuation count Δ + E − v_p(r!) = D; tuple
bijection between surviving levels (depth is preserved by the unit ratio). D = k gives the claim.
Digits: A₁ ≡ 1 + pΣ_{a≤(p−1)/2} a^{−2} (mod p²) re-derived (count C(p,a)/p ≡ (−1)^{a−1}/a,
(a−1)!(p−a−1)! ≡ (−1)^{a+1}/a, (p−1)! ≡ −1); half sum 0 for p ≥ 5, 1 for p = 3. Spot checks from
Sun's/Graham–Lehmer's values: A₁ = −1/2 ≡ 4 (mod 9), A₂ = 81/9! = 1/4480 ≡ 4 (mod 9), A₁ ≡ 1
(mod 25), (mod 49) from S(5) = −5, S(7) = −105. No issues.

## 3. Edge cases and hypotheses

p odd is used in three places (n odd for the one-block term, coset sum px, v_p(r!) ≤ r − 2); p = 3
is handled (half sum 1). k = 1 with D = 1 is the mod-p statement. A_k is a rational number in
Z_(p), not an integer in general.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 316836, answers 316848 (Elkies), 316849 (Zaimi) | source, prior proofs | opened (SE API). The entry linked answer 316849 as Elkies's; it is Zaimi's — both now linked correctly |
| Graham–Lehmer, J. Austral. Math. Soc. 21A (1976) 487–497 (added) | expansion (19), Thms 1, 2, 4 | opened (scanned PDF via OEIS A003112 link; pages read as images) |
| Wang–Zhang arXiv:2605.05117, Thm 2.1, proof of Thm 1.3 | expansion; unique minimal valuation | opened, §2 read |
| Thomas, J. Algebraic Combin. 20 (2004) 55–60 | related minimal-valuation argument | arXiv math/0301048 opened, skimmed; Crossref metadata; it works with symmetric functions, not the set-partition expansion — credit wording adjusted |
| Crapo (1968), Graver (1967) | origin of the expansion (as cited by Graham–Lehmer) | not opened |

## 5. Prior work

Queries: arXiv API abs:permanent AND "Fourier matrix" (none), permanent AND "roots of unity"
(AND p-adic: none), "Fourier matrix" AND permanent AND divisib; web "permanent of the Fourier matrix
per[e^{2πijk/n}] values divisibility p-adic Sun conjecture" (Sun arXiv:2108.07723 — grepped, no
Fourier permanent; 2606.03970, 2605.19502 different matrices); OEIS search of the values
−3, −5, −105, 81, 6765, 175747 → A003112 "Permanent of Schur's matrix", which led to Graham–Lehmer.
Finding: the entry's credit (Elkies 2018, Thomas 2004, Wang–Zhang 2026) missed the primary 1976
paper on exactly this permanent, which already proves Sun's two MO conjectures, the p-integrality
of A_k (Thm 4) and A₁ ≡ 1 (mod p²) for p ≥ 5 (Thm 2). Nothing found on congruences between
different prime-power levels. `NEW-EXTENSION`: the stabilization theorem (and hence the digits for
k ≥ 2) extends Graham–Lehmer's level-wise results.

## 6. Reproducibility

SANITY-ONLY. `python3 checks/check-fourier-padic.py`: exit 0, 1.3 s, five residue lines and the
final "Five independent … passed." (baseline: exit 0, 4.5 s). Code read: exact Fraction/integer
arithmetic; the direct DP evaluates S(n) through traces of cyclotomic residues (n ≤ 11), the
filtered sum asserts the depth bound for each size tuple. Added a Reproducibility section.

## 7. Changes made

- 3519da0 [Wave 48.5] Credit Graham-Lehmer 1976 on Schur's matrix; add prior work and replay section
- (this commit) [Wave 48.5] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` scope column replacement: "MathOverflow 316836 follow-up:
factorial-normalized permanent of Schur's matrix stabilizes modulo p^k at successive odd prime
powers; Graham–Lehmer 1976 integrality and P_p ≡ p! mod p³, and Wang–Zhang minimal valuation,
credited." Credit column: "Successive odd prime-power stabilization (Graham–Lehmer 1976,
Elkies/Zaimi 2018 and Wang–Zhang 2026 credited)." RANKING blurb: replace "earlier integrality,
nonvanishing and prime congruences credited" by "Graham–Lehmer (1976) integrality and prime
congruence and Wang–Zhang nonvanishing credited". Rank 141 may be slightly high, since the k = 1
digit statement and integrality were known in 1976; the stabilization itself is new.
