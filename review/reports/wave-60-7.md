---
id: Wave 60.7
rank: 58
path: results/analysis-probability-and-optimization/wave-60-7-mo210098-stanley-crossover/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — square-root law unmatched; the log-window CLT extends the fixed-pattern CLT of Abrams–Babson–Landau–Landau–Pommersheim (EJC 2026, arXiv:1204.2872), previously uncredited
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (bundles the Post-Wave Audit 2.2 log-window proof as supporting/)
summary: The two-renewal-clock squeeze giving the full m = c√n + μn^{1/6} family (TW-sum laws, critical atom) and the log-window CLT via bounded splice defect and a block variance lower bound are correct; the fixed-m CLT of Abrams et al. was missing from the credit and has been added.
---

## 1. Statement reviewed

L_m(n) = longest subsequence of a uniform permutation of [n] whose comparisons are m up, m down,
m up, … (stopping anywhere). (A) If m = c√n + μn^{1/6} + o(n^{1/6}), d = c²/4, k = ⌊1/d⌋,
r = 1 − kd, Z_k = k√d μ − d^{2/3}(ξ_1+…+ξ_k) with ξ_i iid GUE Tracy–Widom: for r > 0,
(L − km − 1 − 2√(rn))/n^{1/6} ⇒ r^{1/6}ξ_{k+1} − Z_k/√r; for r = 0,
(L − km − 1)/n^{1/3} ⇒ 2√((−Z_k)_+). For m = ⌊√n⌋ this is (L − 4⌊√n⌋ − 1)/n^{1/3} ⇒
2^{1/3}√((ξ_1+…+ξ_4)_+) (recomputed: d = 1/4, 2·d^{1/3} = 2^{1/3}). (B) (supporting file) for any
integers m → ∞ with m = O(log n), (L − EL)/√Var L ⇒ N(0,1). Source MO 210098 (Stanley 2015,
fetched): defines exactly this L_f (first run increasing, b_1<…<b_{m+1}>…), asks what happens for
f = log n or √n, whether only Gaussian/TW arise, and "what other distributions are possible".
(A) answers the √n case and shows a non-Gaussian, non-TW law; (B) answers log n with
self-normalization (no explicit mean/variance asymptotics, as stated). Intermediate regimes not
claimed. Scope line accurate apart from the missing credit (fixed).

## 2. Correctness

Read in full: single-run clock law (P(T_s ≤ t) = P(LIS_t ≥ s); recomputed the BDJ inversion
x ≥ √d μ − d^{2/3}ξ); relaxed clock domination (each true run needs m fresh points after the
previous turning point, which is ≥ the previous relaxed stop by induction); constructive clock
(run lengths: first run m central + extreme = m comparisons; later runs extreme + (m−1) central +
extreme = m; overhead O(√n) = o(n^{2/3})); noncritical squeeze (fewer than k runs gives ≤ km,
below the lower bound; cap irrelevant since r < d ⇔ 2√r < c; expansion
2√R_n = 2√(rn) − Z_k n^{1/6}/√r + o(n^{1/6}); central-count correction O(1)); critical case (upper
bound L ≤ km + 1 + LIS(suffix) holds always; lower bound fallback loses O_P(n^{1/6}) =
o(n^{1/3})); distributional squeeze valid since both bounds hold w.p. → 1 with the same continuous
limit. Supporting file: splice inequality (1) both directions (both substitution cases preserve
the adjacent strict comparisons); bounded differences 2 ⇒ (2) uniformly in m; (3) via relaxed
clock and the window construction (A/m² → α_k = (k−2)/(4(k+4)); x − 2 = O(1/k); I(x) = O((x−2)^{3/2})
checked from I′(x) = 2 arcosh(x/2); total exponent O(k^{−1/2})); projection variance bound (4)
(Var M ≥ ½·4·e^{−ηm}); Lyapunov ratio m⁴n^{−1/4+2ηM} → 0 for ηM < 1/16; H_n − S ∈ [0, q−1] with
q ≈ n^{1/4} = o(s); L = 2mH + 1 + R. Optional §4 (EL ~ 4n/m) read for coherence (tail bound
(4ε_m)^j checked). No issues.

## 3. Edge cases and hypotheses

k = 0 (c > 2): no full run, L = LIS, formula reduces to BDJ (the +1 is negligible). r = 0 needs
k ≥ 1. TW (and finite sums) have continuous positive density on ℝ, so the atom P(Z_k ≥ 0) is in
(0,1); for m = ⌊√n⌋ it is P(Σ_{i≤4}ξ_i ≤ 0), very close to (but below) 1, which the text does not
quantify — not a defect. (B) needs m → ∞ only for (3); chunks of length ~n^{3/4} ≫ B ~ m².

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 210098 (Stanley) | source | opened (API), question and 4 comments read |
| Baik–Deift–Johansson, arXiv:math/9810105 | LIS TW limit, LLN | arXiv metadata opened; standard statement |
| Deuschel–Zeitouni, arXiv:math/9803035, Thm 2 | upper-tail LDP of LIS, rate β(c) (Seppäläinen) | opened; Thm 2 (3.1)–(3.2) read; numerically β(x−2) = 2x arcosh(x/2) − 2√(x²−4) |
| Left to Solve record mo-210098 | status of the formal target | opened: "Open", no solution recorded |
| Abrams–Babson–Landau–Landau–Pommersheim, EJC 33(2) P2.56 (2026), arXiv:1204.2872 | (added) fixed-pattern CLT, Thm 4 / Cor 6 | opened, intro, Thm 4, §8 read |
| Stanley math/0511419; Widom math/0511533 | (added) m = 1 Gaussian | ids as cited by Abrams et al.; not opened |

## 5. Prior work

Queries: web "Stanley question longest subsequence m increasing then m decreasing alternating runs
interpolation Tracy-Widom Gaussian limit" (extended); web "longest subsequence pattern U^m D^m …
m growing with n limit law"; arXiv API `abs:longest AND abs:subsequence AND abs:Tracy-Widom AND
abs:pattern`, `abs:up-down AND abs:longest AND abs:subsequence`, `abs:"sum of independent
Tracy-Widom"`, `all:Stanley AND all:alternating AND all:Tracy-Widom AND all:crossover`. Found
Abrams et al. (fixed patterns, CLT; their Question 21 asks for growth other than Θ(√n)/Θ(n) for
fixed patterns, not this) and Pinsky arXiv:2411.11482 (132-avoiding, fixed UUD/UUUD; irrelevant).
No treatment of m growing with n. The square-root crossover law: `NO-EARLIER-MATCH`; the log-window
CLT: extension of Abrams et al. to m → ∞ (uniformity in m is the new content).

## 6. Reproducibility

Proofs use no computation. `python3 checks/analytic-stanley-splice-replay.py`: exit 0, 1.1 s,
"Verified 184928 exact splice inequalities." (matches baseline). Added a Reproducibility section.

## 7. Changes made

- 48a8ee2 [Wave 60.7] Credit the fixed-pattern CLT of Abrams et al. and the classical endpoints
- 363aac6 [Wave 60.7] Add replay documentation
- (this commit) [Wave 60.7] Add review report

## 8. Open gaps and coordinator requests

None. `catalog.tsv` credit column: append "Fixed-m CLT is prior (Abrams–Babson–Landau–Landau–
Pommersheim, EJC 2026, arXiv:1204.2872); log-window part extends it to m → ∞." RANKING blurb: add
"; the fixed-m Gaussian law is Abrams et al. (EJC 2026)". Rank 58 looks reasonable (the √n law
is the headline and has no match). If Post-Wave Audit 2.2 has its own ledger row, it should carry
the same Abrams et al. credit.
