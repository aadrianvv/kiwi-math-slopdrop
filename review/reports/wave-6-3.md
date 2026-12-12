---
id: Wave 6.3
rank: 158
path: partials/wave-6-3-stieltjes-positivity-long-patterns/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — source is the open question of Bostan–Elvey Price–Guttmann–Maillard (EJC 2020, Remark 1); no uniform positivity window found anywhere
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The union-bound plus Laguerre-diagonalization argument correctly shows that for every pattern of length m ≥ m_0(ε) both Hankel matrices are positive definite up to order (1/(2 log 3)−ε) m log m; statement, source question (an open question, not a conjecture) and prior-work section made precise.
---

## 1. Statement reviewed

a_k = #Av_k(π), |π| = m. For 0 < ε < 1/(2 log 3) there is m_0(ε) such that for all m ≥ m_0 and all
π of length m, H_N^(s) = (a_{i+j+s})_{0≤i,j<N}, s = 0,1, are positive definite for all
N ≤ ⌊(1/(2 log 3) − ε) m log m⌋. Corollary: same for families of exp(O(m)) patterns of length ≥ m.

Source: BEPGM, arXiv:2001.00393v3 (EJC 27(4) P4.20), PDF opened; Final remarks, Remark 1, "Open
question: Is it the case that, for every permutation π, the sequence (Av_n(π)) is a Stieltjes moment
sequence?" The entry called it a "conjecture" and said "leading minors nonnegative (equivalently,
Stieltjes)"; the equivalence is with positive semidefiniteness of both Hankel matrices (strictly
positive leading minors are sufficient). Both fixed in the file. The entry is a partial result, says
so ("does not settle any fixed short pattern or the full conjecture"); the catalog scope line is
accurate. No Lean.

## 2. Correctness

Read in full (the proof is one page): union bound k! − a_k ≤ k!·C(k,m)/m!; normalization by
diag(1/i!) giving G − E with G_ij = (i+j+s)!/(i!j!) the Gram matrix of x^i/i! for weight x^s e^{−x};
entry bound E_ij ≤ 2N·2^{i+j}(2N)^m/(m!)² (uses (i+j+1)^s·C(i+j,i) ≤ 2N·2^{i+j}, C(k,m) ≤ (2N)^m/m!);
Laguerre expansion L_j^(s) = Σ(−1)^k C(j+s,j−k) x^k/k! and norm (j+s)!/j! ≥ 1 (standard);
weighted row sums Σ_k C(j+s,j−k)2^k = 3^j (s=0), (3^{j+1}−1)/2 (s=1) — recomputed by hand; entry
bound for A E Aᵀ ≤ 2N·9^N·(2N)^m/(m!)², operator norm ≤ N·max entry; hence A(G−E)Aᵀ ≻ 0 when
2N²9^N(2N)^m/(m!)² < 1; leading principal submatrices of a PD matrix are PD. Asymptotic check:
log LHS ≤ 2c log3·m log m + m log m + m log log m + O(m) − 2m log m + 2m, as displayed; → −∞ for
c < 1/(2 log 3). Corollary: k^{m'}/(m'!)² decreasing in m' while k < (m'+1)², which holds for
k ≤ 2N = O(m log m); union over exp(O(m)) patterns adds O(m) to the logarithm. No error.

## 3. Edge cases and hypotheses

For k < m the error vanishes (a_k = k!), so small orders are automatically fine; the theorem is
asymptotic in m only (m_0 depends on ε, not on π). The window is a log m factor beyond the trivial
window 2N − 1 + s < m; this is now said in the file.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Bostan–Elvey Price–Guttmann–Maillard, arXiv:2001.00393v3 / EJC 27(4) P4.20 | source question | PDF opened; Remark 1 and abstract read |
| Vatter, arXiv:2602.16355 (added) | provenance of the question (Elvey Price thesis p. 227), Question 2.7 | PDF opened, §2 read |
| Clisby–Conway–Guttmann–Inoue, arXiv:2109.13485 (added) | context: numerical evidence for length 5 | abstract |
| Laguerre polynomials, Hankel criterion | standard | proof given in file and checked |

## 5. Prior work

arXiv API (newest first): `abs:Stieltjes AND abs:"pattern-avoiding"` (1: 2109.13485),
`abs:Stieltjes AND abs:permutations AND abs:avoid` (2), `abs:Hankel AND abs:"pattern avoid"` (0),
`all:2001.00393` (only the paper), `abs:"Stieltjes moment" AND abs:permutation` (5; none relevant),
`abs:"Stieltjes moment sequence"` (25 most recent; none on pattern classes). Web search found
Vatter 2602.16355 (survey; question still open, no window result) and Blitvić–Kammoun–Steingrímsson
2611.12829 (moment property for consecutive-pattern packings; different sequences). Zenodo API:
`"Stieltjes moment" permutations`, `"2001.00393"` (0), `Hankel "pattern avoidance"`,
`"Stieltjes" "pattern-avoiding"`, `Hankel minors forbidden pattern` — nothing relevant in the
top 25 of each. Local He records (7,297): grep `Stieltjes` (9), `Hankel` (46), `2001.00393` (0),
`moment sequence` (3), pattern-avoidance ∧ Hankel/Stieltjes — no record on this question.
Classification NO-EARLIER-MATCH (negative search result).

## 6. Reproducibility

`python3 checks/check_stieltjes_laguerre.py` from the entry directory: exit 0, 0.02 s, expected line
(matches baseline). Code read: exact integer check of A G Aᵀ and row sums for N ≤ 10; the proof
does not need it (SANITY-ONLY). Reproducibility section added with the correct path (the file gave
`python3 check_stieltjes_laguerre.py`, which only works from `checks/`).

## 7. Changes made

- 8cb83c9 [Wave 6.3] State the source's open question and the theorem precisely; add prior-work and replay sections

## 8. Open gaps and coordinator requests

None mathematical. Optional `catalog.tsv` credit text: "Question: Bostan–Elvey Price–Guttmann–Maillard, EJC 27(4) P4.20 (2020), Remark 1 (open question, from Elvey Price's thesis). Standard Laguerre/Hankel tools; the uniform window, a log m factor beyond the trivial m/2, is the addition." Rank 158 looks about right for a soft uniform bound that does not touch any fixed pattern.
