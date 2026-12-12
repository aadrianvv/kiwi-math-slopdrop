---
id: Audit 1.1
rank: 42
path: results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — source (arXiv:2507.09276 §8) gives only the m=5 example; no later resolution found
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean proves Open Problem 1 negatively from Gauss's identity, a Poisson-summation identity, the DLMF real Hankel error bounds and an exact witness check; I checked the three analytic premises are faithful standard facts, replayed the witness check, and corrected an unsupported credit line.
---

## 1. Statement reviewed

For every integer $m>4$ the series $\sum_n C'(2,m,n)q^n=\sum_{j\ge0}q^{m(2j+1)}(q^{2j+2},q^{2j+4};q^2)_\infty/(q^{2j+1};q^2)_\infty^2$
has a strictly negative coefficient. Source: Andrews–El Bachraoui, arXiv:2507.09276v1, eq. (1.2)
with $k=2$, and §8 Remark 2 / Open Problem 1 (p. 10): "Are there any positive integers m > 4 ...
for which the series ... is positive?" (opened the PDF; checked verbatim). The entry answers the whole
question (no). The source's $m=5$ data (first negative at $n=688$) agrees with the bundled witness
`5 688 -8`.

**Lean.** `KiwiLean.Audit1_1.openProblemOne (G : GaussTriangular) (P : ShiftedDiskPoisson)
(H : HankelRealRemainder realBesselJ) (finite : FiniteWitnessCheck) {m} (hm : 4 < m) :
∃ n, coeff n (sourceSeries m) < 0`. `sourceSeries`/`sourceFactor` (Audit1_1Source.lean) are exactly
eq. (1.2) at $k=2$ as a `tsum` in the coefficient topology. The theorem is the entry's theorem,
conditional on four premises. I read their statements:
- `GaussTriangular`: $\sum q^{T_u}=(q^2;q^2)_\infty/(q;q^2)_\infty$ — Gauss's identity, correct.
- `HankelRealRemainder`: for $2\le\nu\le5$, $z>0$, $J_\nu(z)=\sqrt{2/(\pi z)}(\cos\omega(1-a_2z^{-2}+a_4z^{-4}+e_E)-\sin\omega(a_1z^{-1}-a_3z^{-3}+e_O))$
  with $|e_E|\le a_6z^{-6}$, $|e_O|\le a_5 z^{-5}$; `hankelA` is DLMF 10.17.1. Checked against
  DLMF §10.17(iii) (fetched): remainder after $\ell$ even (odd) terms bounded by the first neglected
  term when $\ell\ge\max(\nu/2-1/4,1)$ ($\max(\nu/2-3/4,1)$); here $\ell=3$ and $2$, and $\nu\le5$
  gives $2.25\le3$, $1.75\le2$. Faithful.
- `ShiftedDiskPoisson`: for $1\le j\le4$, $n\ge9500$, $s_1,s_2\not\equiv0\pmod 8$,
  $\sum_{a\in\mathbb Z^2}(-1)^{a_1+a_2}\widehat K_j(a-s/8)$ has sum $\sum_a e(s\cdot(a+t)/8)K_j(a+t)$,
  $t=(\tfrac12,\tfrac12)$, $K_j=(R^2-|x|^2)_+^j$, $R^2=2(n+1/4)$. This is Poisson summation for
  $f(x)=K_j(x)e(s\cdot x/8)$ evaluated at $t$; $f$ is continuous with compact support and
  $|\widehat K_j(\xi)|=O(|\xi|^{-j-3/2})$ is absolutely summable on $\mathbb Z^2$ for $j\ge1$, so the
  identity holds pointwise. The transform formula $\widehat K_j=j!\pi^{-j}R^{j+1}\rho^{-j-1}J_{j+1}(2\pi R\rho)$
  I re-derived from Sonine's integral DLMF 10.22.19 ($\mu=0,\nu=j$). Faithful.
- `FiniteWitnessCheck`: $\forall m\in[5,9999]\ \exists n\le60000$, `finiteCoeff m n < 0`, with
  `finiteCoeff` proved equal to the source coefficient (`normalizedCoeff_eq_finiteCoeff`). Discharged by replay (§6).

Badge 🟢 and the SCOPES.md "Checked scope" text are accurate, with one wording nit: the Poisson
premise is a standard identity proved in the writeup rather than a "published analytic input"
(LEAN-REPLAY.md says this correctly). No mismatch requiring action.

## 2. Correctness

Lean covers the reduction and the whole analytic tail $m\ge10000$ given the premises, so I did not
re-read the Poisson–Bessel estimates line by line; I read them for coherence with the Lean modules
(phase selection, odd $r$, $f_0+f_1+f_2$ at index $5m+r$, threshold $n\ge9500$) and spot-checked
$r\ge m-6-4\sqrt{m+1/4}>0.95m$ at $m=10^4$ ($9594>9500$). The parts outside Lean are the four
premises: three checked against their sources above, the fourth replayed exactly. No issue found.

## 3. Edge cases and hypotheses

$m=5$ (smallest) handled by witness $n=688$, matching the source. The Hankel bound is applied only
for $z\ge150$, guaranteed by $n\ge9500$; Poisson only at frequencies avoiding the origin
($s_i\not\equiv0$ mod 8), so $\rho>0$ throughout. Overlap of ranges: finite check to 9999, analytic
from 10000. No gap.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Andrews–El Bachraoui arXiv:2507.09276v1, (1.2), §8 Open Problem 1 | statement | opened and read (PDF) |
| DLMF 10.17.1, 10.17.3, §10.17(iii) | Hankel expansion and error bound | opened and read |
| DLMF 10.22.19 (added) | disk Fourier transform | opened and read |
| Gauss triangular identity | normalization | standard |

## 5. Prior work

Queries (arXiv API, sorted by date): `all:Bachraoui` (50 hits, all titles screened; abstracts read for
2601.19845, 2601.04014, 2611.02389, 2612.08279, 2612.10649, 2607.10576, 2606.30208, 2606.14310,
2512.23391); `abs:oscillating AND abs:Bachraoui`; `abs:"smallest part is odd"`; web search
"Andrews El Bachraoui Open Problem 1 C'(2,m,n) positive m > 4". Closest: Chern–Wang 2601.19845
prove Conjecture 1 ($C'(k,1)$ positive); Banerjee–Bringmann–Keith 2601.04014 ($m=1$, $5\le k\le10$);
Li–Cui 2611.02389 answer a *different* Andrews–El Bachraoui eventual-positivity question ($a'_m,b'_m$).
None treats $C'(2,m)$, $m>4$. Classification NO-EARLIER-MATCH. GitHub search not reachable from
this environment; public-repository comparison not repeated.

The old credit line claimed "public D′ and C′(2,4) positivity results"; I found none (Conjecture 2,
$C'(2,4)\ge0$, and the $D'$ Conjectures 3–5 appear open). Replaced by an accurate line.

## 6. Reproducibility

Theorem-critical: the finite witness list. Ran from `checks/` (clean worktree):
`analytic-andrews-finite-lean-mirror.py` → "Exact Lean recurrence replay passed at all 9995 finite
multiplicities." (2.0 s; recomputes each witness with the Lean `finiteRow` recurrence, which I compared
with Audit1_1Finite.lean: same $F_0=G^2/(1-q^2)$ and the same four updates);
`analytic-andrews-constants.py` (0.03 s, PASS); `analytic-andrews-source-crosscheck.py` (2.1 s, PASS);
`analytic-andrews-finite.py --all | sha256sum` = `ae4c4a03…b2d790`. Lean not built (per brief).
Added a Reproducibility section to the proof with commands, outputs and hash.

## 7. Changes made

- 8037332 [Audit 1.1] Correct prior-work credit and add prior-work and replay sections
- a3b9965 [Audit 1.1] Cite DLMF 10.22.19 for the disk Fourier transform

## 8. Open gaps and coordinator requests

No gaps. `catalog.tsv` row Audit 1.1, credit column, replace with:
"Andrews–El Bachraoui (2025, §8, p. 10) already record negative coefficients at m=5 (first at n=688); retained contribution is the uniform negative answer for all m > 4 with k=2. Positivity of C′(2,m) for m ≤ 3 is their Theorem 2, m=4 is their open Conjecture 2; the later Chern–Wang positivity proof (arXiv:2601.19845) concerns C′(k,1)."
Rank 42 looks appropriate (a complete answer to a posed open problem, Lean-checked modulo standard inputs).
