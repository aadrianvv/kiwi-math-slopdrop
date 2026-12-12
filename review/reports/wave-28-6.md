---
id: Wave 28.6
rank: 135
path: self-posed/wave-28-6-sharp-stengle-rates-asymmetric-odd-boundaries/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends Stengle 1996 / Henrion arXiv:2512.19141; d=1 upper bound is a special case of Henrion–Safey El Din arXiv:2609.20544 Thm 1 (same Chebyshev device)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The sharp rate e_R = Θ(R^{-2 min(a,b)}) for generalized Stengle problems is correct; the d=1 upper bound was already covered by the September 2026 universal univariate O(1/r^2) theorem of Henrion–Safey El Din, now credited, so what is new is the general lower bound and the R^{-2d} law for d >= 3.
---

## 1. Statement reviewed

Odd $a<m$, $b<n$; $H\ge0$ on $\mathbb R$ with $H(\pm1)>0$; $f=(1-x)^a(1+x)^bH$,
$g=(1-x)^m(1+x)^n$, $K=[-1,1]$, $\min_K f=0$. $e_R=\inf\{\varepsilon: f+\varepsilon=s_0+gs_1,\ s_i$ SOS,
$\deg s_0,\deg gs_1\le2R\}$. Claim: $e_R=\Theta(R^{-2d})$, $d=\min(a,b)$, constants depending on
the data; the moment relaxation has the same value (no duality gap). Self-posed generalization
of Stengle's example ($a=b=1$, $m=n=3$). The scope line is accurate; I added the
Henrion–Safey El Din credit to it.

## 2. Correctness

Read in full (both bounds are short). Checked:
- Upper: $A=a-m+k$, $B=b-n+k$ even, $\ge0$ for even $k\ge\max(m-a,n-b)$; $gs_1=f(tU_{N-1}^2)^k$;
  on $[-1,1]$, $tU_{N-1}^2=\sin^2N\theta\in[0,1]$; outside, $tU_{N-1}^2=-\sinh^2(Nu)$ and $k$ even gives
  $f-gs_1=f(1-\sinh^{2k}Nu)$, negative only where $\sinh Nu<1$, i.e. $\big||x|-1\big|=O(N^{-2})$,
  where $|f-gs_1|\le|f|=O(N^{-2a})$ (right) or $O(N^{-2b})$ (left). Degree
  $\deg f+2kN\le2R$ with $N\asymp R/k$; parity fine ($a+b$, $\deg H$ even). Correct.
- Lower ($a\le b$, $\delta=(R+1)^{-2}$): $s_1\le(f+\varepsilon)/g\le C'\delta^{a-m}$ on $[0,1-\delta]$
  when $\varepsilon\le\delta^a$; Chebyshev extremal inequality with $\ell(1+\eta\delta)=1+O(\delta)$
  and $T_{2R}(1+z)=\cosh(2R\,\mathrm{arcosh}(1+z))=O(1)$ for $z=O(R^{-2})$, uniformly in
  $\eta\le1$; at $1+\eta\delta$: $f\le-c(\eta\delta)^a$, $|g|\le C_g(\eta\delta)^m$, and $s_0\ge0$ forces
  $s_1\ge(c/2C_g)\eta^{a-m}\delta^{a-m}$, contradiction for small fixed $\eta$. So every feasible
  $\varepsilon\ge c'\delta^a$. Correct (uses only $s_1\ge0$, $s_0\ge0$ pointwise and $\deg s_1\le2R$).
- Duality: a measure with positive density on a subinterval of $(-1,1)$ gives positive definite
  moment and localizing matrices (Slater), so the conic duals have equal values. Correct
  (standard).
No error found.

## 3. Edge cases and hypotheses

$a<m$, $b<n$ is used ($a-m<0$) in the lower bound; for $a\ge m$ the rate claim is not made.
$H$ globally nonnegative is needed for $s_1$ to be SOS; $H(\pm1)>0$ for the exterior estimate.
Small $R$ only affects constants. $d$ is odd, so the possible exponents are $2,6,10,\dots$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Henrion, arXiv:2512.19141 (Dec 2025) | context: exact Stengle values | opened (PDF), abstract, intro, conclusion |
| Stengle, J. Complexity 12 (1996) 167–174 (added) | context: original $\Omega(1/r^2)$, $O(\log^2r/r^2)$ | could not access (ScienceDirect 403); content as summarized by Henrion and by Henrion–Safey El Din (Remark 1) |
| Henrion–Safey El Din, arXiv:2609.20544 (added) | prior universal $O(1/r^2)$ upper bound (Thm 1), Chebyshev Lemma 5 | opened (PDF): Thm 1, Lemma 5, Thm 2, Remark 1, Conclusion |
| Baldi–Kočvara, arXiv:2612.07255 (added) | context | opened (PDF), Problem 3 section |
| Chebyshev extremal inequality | lower bound | standard |

## 5. Prior work

Queries: arXiv API (newest first) `abs:Stengle` (19 hits, all titles read; relevant:
2512.19141, 2609.37286 Tran–Toh, 2610.26976 Zhao–Gan, 2605.15821), `au:Henrion AND
abs:Stengle`, `abs:"Positivstellensatz" AND abs:"lower bound" AND abs:univariate` (0); web search
"Stengle example generalization convergence rate degenerate constraint multiplicity" →
**Henrion–Safey El Din 2609.20544** and Blomenhofer et al. 2610.24638 (worst-case bounds,
not this family); Zenodo API `Stengle` (8: He, "Exact moment–SOS values for two semicubical
cusp problems", 10.5281/zenodo.25033373, 10 Dec 2026 — the Baldi–Kočvara cusp problems via
Henrion's identity, not this family; Lee, 10.5281/zenodo.25052677 — Baldi–Kočvara conjectures,
Stengle excluded; Goel, two notes on Putinar degree lower bounds — different), `"moment-SOS" AND
univariate`, `"Stengle" AND "convergence rate"`, `"sum of squares" AND Stengle AND interval`,
`"moment-SOS hierarchy" AND "convergence rate"`. Abstracts of Tran–Toh (Łojasiewicz-based
rates), Zhao–Gan (positivity-margin bounds) read: not this family. Finding: the $d=1$ upper
bound is a special case of Henrion–Safey El Din Theorem 1, whose Lemma 5 is the same Chebyshev
device; the lower bound for general $(a,b,m,n,H)$ and the $R^{-2d}$ law for $d\ge3$ were not
found. Classification NEW-EXTENSION. Original "Prior-art boundary" paragraph kept; header
credit extended.

## 6. Reproducibility

No computation used or bundled.

## 7. Changes made

- ccada44 [Wave 28.6] Credit Stengle 1996 and Henrion-Safey El Din 2026; state what is new

## 8. Open gaps and coordinator requests

No mathematical gap. Requests: `catalog.tsv` credit column: "Stengle 1996 (rate for 1−x² on
(1−x²)³) and Henrion arXiv:2512.19141 (exact values) credited; for d = 1 the upper bound is a
special case of Henrion–Safey El Din arXiv:2609.20544, Thm 1 (universal O(1/r²) in one variable,
same Chebyshev device). New: matching lower bound for all odd a<m, b<n and the R^(−2d) law for
d ≥ 3." `RANKING.md` blurb: append "; d = 1 upper bound already in Henrion–Safey El Din (2026)".
Rank 135 is plausible; slightly lower would also be defensible since the d=1 case is covered.
