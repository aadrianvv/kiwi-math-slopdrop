---
id: Wave 13.7
rank: 144
path: results/number-theory-and-additive/wave-13-7-stern-polynomial-row-maxima/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Ulas 2011 Thm 2.7 (max for t>2, min for t≤2); t=1 Fibonacci maxima classical; hyperbinary interpretation Klavžar–Milutinović–Petr 2007
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The sorted greedy-child recurrence correctly gives the dyadic row maximum of Stern polynomials for every t>0 with an explicit one-switch closed form; the source description and a misattributed 2025 citation were corrected and the hyperbinary interpretation and Feldheim–Sen's own supermultiplicativity credited.
---

## 1. Statement reviewed

For real t > 0 and n ≥ 1, M_n(t) = max{B_j(t) : 2^{n−1} ≤ j ≤ 2^n} equals x_n, where (x_0,y_0) =
(1,0) and (x_{j+1},y_{j+1}) = sort_desc(x_j+y_j, t x_j); explicitly x_n = t^n for t ≥ 2, and for
0 < t < 2 x_n = t^n up to L (L = 0 for t ≤ 1, L = ⌈−log(t(2−t))/log t⌉ for 1 < t < 2) and then
evolves by [[1,1],[t,0]]; x_n^{1/n} → max(t, (1+√(1+4t))/2); a maximizing index follows from the
descent rule. Corollary: for iid digits on {0,1,2} with law (a,b,a), the largest atom of
Σ ξ_i 2^i is a^n x_n(b/a), so λ = −log max(b, (a+√(a²+4ab))/2); for general width-w digit laws
p_n p_m ≤ p_{n+m} ≤ w p_n p_m.

Source: Ulas, Publ. Math. Debrecen 79 (2011) 55–81 (opened): "for given positive real number a
we ask what is the maximum (minimum) of B_i(a) for i ∈ [2^{n−1}, 2^n]". Thm 2.7 proves M_n = a^n
for a > 2 and m_n for a ∈ (0,2]. The entry answers the maximum for all t > 0 (new for 0 < t < 2);
the minimum for t > 2 is untouched (now said explicitly). The entry previously described the
source as treating "the minima and maxima for t>2" — inaccurate, corrected. Feldheim–Sen §7(1)
(opened) asks for the exact λ for general laws; the entry correctly says it answers only the
symmetric three-point slice in closed form.

## 2. Correctness

Read in full: children of an adjacent pair (u,v) are (tu, u+v), (u+v, tv); every adjacent pair of
row n+1 arises so; the greatest child is sort(x+y, tx) and the map G is componentwise monotone on
the sorted cone, so the greedy pair dominates every sorted adjacent pair; row 1 = (1,t) = G(1,0).
Regime analysis: u_n = (1−t^{−n})/(t−1), first u_n ≥ t−1 exactly at n = L (rechecked algebra:
t^{−n} ≤ t(2−t)); persistence via t/(1+u) ≥ t/2 ≥ t−1 for t ≤ 2; for t ≥ 2, x+y ≤ 2x ≤ tx.
Growth rate and comparison φ_t ≥ t ⇔ t ≤ 2 checked. Corollary: h_n(j) = B_{j+1}(t) for
j ≤ 2^n − 1 (no digit of weight ≥ 2^n can occur), symmetry d ↦ 2−d, monotonicity of x_n, and the
two-sided w-bound (at most w integer y in an interval of length < w) with Fekete — all correct.

## 3. Edge cases and hypotheses

t = 1 (Fibonacci), t = 2 (B_i(2) = i, both formulas agree), t → 0, and ties (u_n = t−1) are
consistent. a = 0 or b = 0 handled separately. n = 0 convention M_0 = B_1 = 1 added to the statement.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Ulas, Publ. Math. Debrecen 79 (2011), Thm 2.7 | source question, t > 2 case | opened and read |
| Feldheim–Sen, arXiv:1603.03811 §7(1) | broader question; p_{n+m} ≥ p_n p_m | opened, §7 read |
| "Dilcher et al. 2025", arXiv:2511.03847 | zeros/irreducibility (distinction) | abstract read: author is D. Altizio; proves zero-free disc |t−2| ≤ 1 (partial progress on Dilcher et al.'s Re < 1 conjecture) and Ulas–Ulas prime irreducibility. Citation corrected (original text: "the conjecture on zeros to the right of Re(t)=1, and prime-index irreducibility resolved in Dilcher et al. 2025") |
| Klavžar–Milutinović–Petr, Adv. Appl. Math. 39 (2007) 86–95 | (added) hyperbinary interpretation | Crossref metadata; theorem as quoted in Ulas §6 |
| Paulin, arXiv:1608.08322 | (added) t = 1 row maxima (Lucas) | opened, introduction read |

## 5. Prior work

Queries: arXiv `abs:"Stern polynomials"` (all 9 hits, incl. 2026 Duverney–Shiokawa, read by
abstract), `abs:"Stern" AND abs:"polynomial" AND (abs:"maximum" OR abs:"maxima")`,
`abs:"hyperbinary" AND abs:"maximum"`, `abs:"weighted" AND abs:"hyperbinary"`, `abs:"Stern
sequence" AND abs:"largest values"`, `au:Defant AND abs:Stern` (Defant 1506.07824: integer b-ary
analogues, not polynomials), `abs:"random polynomials" AND abs:"double root"` (follow-ups to
Feldheim–Sen: none), `abs:"maximal atom" OR abs:"largest atom"`; zbMATH API titles containing
"Stern polynomials" (29 items, 2007–2026; none on real-argument maxima); web searches for the
Ulas question and Feldheim–Sen's λ. No earlier treatment of the maximum for 0 < t < 2 found.
`NO-EARLIER-MATCH`.

## 6. Reproducibility

`python3 checks/replay_stern_maxima.py`: exit 0, 0.7 s, "1463 exact row checks, 272251 adjacent
domination checks, 40 direct digit-law comparisons passed" (= baseline). Code read: exact
Fractions, full rows vs greedy and descent, independent brute-force digit sums. SANITY-ONLY.
Added a Reproducibility section.

## 7. Changes made

- 896d3c9 [Wave 13.7] Correct source scope and citations; credit hyperbinary interpretation
- bc92e27 [Wave 13.7] Document the sanity-check replay
- (this commit) [Wave 13.7] Add review report — campaign header line added in 896d3c9

## 8. Open gaps and coordinator requests

No gaps. Shared-file requests:
- `catalog.tsv` scope column: "An exact maximum and maximizing description cover the full
  positive range. Ulas proved the maximum for t>2 and the minimum for 0<t≤2; t=1 is classical;
  the minimum for t>2 is not treated."
- `catalog.tsv` credit column: "Credits Ulas’s t>2 maximum (and the classical t=1 Fibonacci case)
  and Klavžar–Milutinović–Petr’s hyperbinary interpretation; retained scope is the maximum for
  0<t<2 and exact maximizers."
Rank 144 looks appropriate.
