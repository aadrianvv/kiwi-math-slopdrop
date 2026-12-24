---
id: Wave 16.8
rank: 127
path: partials/wave-16-8-folded-cube-doubly-resolving/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — upper bound improves Lü–Ye (DAM 2022) Thm 4.7 from linear to (4+o(1))n/log2 n; the lower bound is already Lü–Ye Lemma 4.1 + Thm 4.4
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The probabilistic three-regime proof that Ψ(F_n) ≤ (4+o(1))n/log2 n is correct, giving Ψ(F_n) = Θ(n/log n); the matching-order lower bound is already a consequence of Lü–Ye's Theorem 4.4, now credited.
---

## 1. Statement reviewed

$F_n$ = folded $n$-cube ($\{\pm1\}^n$ modulo negation, $d=\min(d_H,n-d_H)$). $\Psi(G)$ = least size of a doubly resolving set (for all $u\ne v$ the difference $d(u,a)-d(v,a)$ is non-constant over the set). Claim: $(2-o(1))n/\log_2 n\le\Psi(F_n)\le(4+o(1))n/\log_2 n$ for all $n$.

Source: Lü–Ye, arXiv:2012.00396v2 (opened), DAM 309 (2022) 147–159 (Crossref). §7: Conjecture 7.1 "For every integer n ≥ 2, β(F_n) ≤ Ψ(F_n) ≤ β(F_n) + 1" and Question 7.2 (limits of β, Ψ, φ ratios $F_{2n}/F_{2n-1}$, conjectured 2). Theorem 4.7 gives linear upper bounds on $\Psi(F_n)$; Theorem 4.4 gives $\beta(F_n)=(2+o(1))n/\log_2n$ ($n$ odd) and $(2+o(1))\le\beta(F_n)/(n/\log_2n)\le(4+o(1))$ ($n$ even). The entry is correctly filed as a partial result: it settles the order of $\Psi(F_n)$, which is consistent with Conjecture 7.1 but proves neither it nor Question 7.2; the file says so. Header scope line accurate.

## 2. Correctness

Targeted read of the whole file; checked in full: the distance formula $d([x],[a])=(n-|\langle a,x\rangle|)/2$ and the identity $\frac12(|B+A|-|B-A|)=\mathrm{sgn}(AB)\min(|A|,|B|)$ (so a constant difference $c$ forces $|A|=|c|$ or $|B|=|c|$ at every landmark).
§1 ($s\le\log_2n$): seed existence ($\Pr$ a nonempty block sum vanishes $\le1/2$; $\exp(O(\log^2 n))$ support/sign pairs; $R=O(\log^2n)$ seeds); $\Pr(A\ne0)\ge1/2$; untouched blocks odd so $B_i\ne0$, $V\ge b-s_0-1$; Paley–Zygmund with $E U^4\le3V^2$ gives $1/12$, each sign $1/24$; $\sqrt{V/2}\asymp n^{3/8}>s_0k+s_0$; both sign witnesses give opposite-sign differences; profile count $2^b(2k+1)^{2b}$ and $O(b\log k)$ rows; total $O(n^{3/4}\log^3n)=o(n/\log n)$.
§2 ($s_0<s\le n/\log^3n$): binomial point bound $C/\sqrt s$; the $\eta m$-rows tail $(eC/(\eta\sqrt{s_0}))^{\eta m}=\exp(-\Omega(n\log\log n/\log^{9/8}n))$ beats the $\exp(O(n\log\log n/\log^3 n))$ support/sign/shift count; conditioning on the support columns only, then independence of the off-support parts gives $(C/\sqrt{n-s})^{(1-\eta)m}$; count $2^{n+o(n)}$ against $2^{-(2+\epsilon/2-o(1))n}$.
§3 ($s>s_1$): per-row probability $\le2C/\sqrt{s_1}=n^{-1/2+o(1)}$; count $\le4^n(2n+1)$; $m=(4+\epsilon)n/\log_2n$ gives $2^{-(2+\epsilon/2-o(1))n}$. This regime is what forces the constant 4 (§2 alone would work with $2+\epsilon$).
Lower bound: entropy subadditivity with $H(\mathrm{Bin}(n,1/2))=\frac12\log_2n+O(1)$. No error found.

## 3. Edge cases and hypotheses

$s\ge1$ because $[x]\ne[y]$; orientation $s\le n/2$ keeps $n-s\ge n/2$; $c=0$ included in the shift count; one possibly even remainder block handled; asymptotic statement only, no small-$n$ claim.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Lü–Ye, arXiv:2012.00396v2 / DAM 309 (2022) 147–159 | question; Thms 4.4, 4.7 | opened and read (§1, §4 statements, §7) |
| Paley–Zygmund; Khintchine-type 4th moment $E U^4\le3V^2$ | §1 | standard; recomputed |
| Central binomial point bound | §§2–3 | standard; also checked exactly for $s\le20$ by the replay |
| Erdős–Rényi / Lindström / Cantor–Mills coin weighing (via Lü–Ye Thm 1.3–1.4) | lower bound (credited, not needed) | as stated in Lü–Ye |

## 5. Prior work

arXiv API: `abs:"folded hypercube" AND abs:resolving` (only the source), `abs:"folded cube" AND abs:"metric dimension"` (0), `abs:"doubly resolving" AND abs:hypercube` (only the source), `abs:"metric dimension" AND abs:"folded"` (source; Bailey et al. 1312.4971 on imprimitive distance-regular graphs, not $\Psi$). Semantic Scholar citations of 2012.00396 (7): doubly metric dimension of cactus/block graphs, cylinders/tori, corona products, line graphs (2601.21580), Hamming-graph metric dimension (2208.01519) — none on folded cubes. Zenodo API: `"folded hypercube" resolving` (0), `"doubly resolving"` (noise only), `2012.00396` (0). Local He corpus: metric-dimension notes (24669986, 24670002, 24669919, 24958861, …) and an adaptive coin-weighing note (25025837, 9 Dec 2026) — none concerns folded cubes or doubly resolving sets.

Classification NO-EARLIER-MATCH for the upper bound. The lower bound is known (Ψ ≥ β and Lü–Ye Lemma 4.1 + Theorem 4.4) — now credited in the file; the entry had called it only "consistent with" Theorem 4.4.

## 6. Reproducibility

`python3 checks/replay_folded_cube_resolving.py` → exit 0, 2.5 s, `43500 folded distance identities; 290 exact sign-sum tables; 54 exact block-profile witness probabilities` (matches baseline). Code read: exact integer arithmetic; it tests the identity, the point bound with $C=2$, and the 1/48 witness bound on sample profiles ($b=360$, $k=3$). It does not compute $\Psi(F_n)$ for small $n$ (Lü–Ye Table 5 has $n\le10$); not needed. SANITY-ONLY. Replay section added.

## 7. Changes made

- 81c7bed [Wave 16.8] Credit the known lower bound and state what is new; document the replay

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Proves Ψ(F_n) ≤ (4+o(1))n/log2 n, improving the linear bounds of Lü–Ye (DAM 2022) Thm 4.7; the matching-order lower bound (2−o(1))n/log2 n already follows from their Lemma 4.1 and Thm 4.4. Conj. 7.1 and Q7.2 remain open."
- Rank 127 looks reasonable for a partial result with a correct, nontrivial probabilistic argument.
