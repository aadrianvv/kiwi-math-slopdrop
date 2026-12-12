---
id: Wave 37.4
rank: 135
path: results/analysis-probability-and-optimization/wave-37-4-prescribed-conditional-tail-means/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — no work on the iteration found; MRL characterization (Hall–Wellner 1981) is the classical background
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The characterization (iterates of x -> E[X | X >= x] from E X are exactly the positive strictly increasing unbounded sequences, realizable with smooth positive density and entire MGF) is correct and fully answers MO 489275; statement and prior-work sections added.
---

## 1. Statement reviewed

For $X>0$ a.s., atomless, unbounded, with $\mathbb E X<\infty$, set $\mu_0=\mathbb EX$,
$\mu_{n+1}=\mathbb E[X\mid X\ge\mu_n]$. (a) $(\mu_n)$ is positive, strictly increasing, divergent.
(b) Every sequence $0<c_0<c_1<\dots\to\infty$ equals $(\mu_n)$ for some such $X$ with $C^\infty$
density positive on $(0,\infty)$ and entire MGF.

Source: MO 489275 (Olle, 11 Mar 2025; fetched via the Stack Exchange API: 0 answers, 2
comments, both about phrasing). It asks for the maximal growth of $\mu_n$ under $L^{1+\delta}$,
tail assumptions "or even existence of moment generating function", and as a first step whether
$\limsup\log\mu_n/n<\infty$ for $X\in L^{1+\delta}$. "Continuous" there = atomless; the entry's
class matches. The theorem answers the whole question (no envelope under any of these
hypotheses; (a) is the only constraint) and the $L^{1+\delta}$ sub-question negatively. The file
had no quantified statement; added.

## 2. Correctness

Read in full (the proof is one page). Checked:
- Necessity: $m(x)=\mathbb E[X;X\ge x]/P(X\ge x)$ is continuous for atomless $X$ (denominator
  positive by unboundedness) and $m(x)>x$; a bounded increasing orbit would converge to a fixed
  point. Correct.
- Interval data: $p_n=Q_n-Q_{n+1}>0$; $v_n<c_n\iff c_{n+1}>c_n$; $v_n>c_{n-1}\iff
  Q_n(c_n-c_{n-1})>Q_{n+1}(c_{n+1}-c_{n-1})$, the first condition. Recomputed.
- Telescoping: mass of $[c_n,\infty)$ is $Q_{n+1}$, moment $Q_{n+1}c_{n+1}-\lim Q_kc_k$, and
  $Q_kc_k\le 2^{-k}c_ke^{-c_k^2}\to0$; so $\mu_0=c_0$, $\mu_{n+1}=c_{n+1}$.
- Positivity filler: with $H_n<p_n\min(v_n-c_{n-1},c_n-v_n)/(2(c_n-c_{n-1}))$, the residual
  quotient $q_n$ satisfies $(p_n-H_n)(q_n-c_{n-1})\ge p_n(v_n-c_{n-1})-H_n(c_n-c_{n-1})>
  p_n(v_n-c_{n-1})/2>0$, and symmetrically at $c_n$; also $H_n<p_n/2$. The $2^{-j}$ budget over a
  locally finite partition of unity gives a smooth $h>0$ with these masses. The added bump must
  be supported inside $I_n$ (implicit in the text; harmless).
- MGF: $\int_{I_n}e^{|z|x}dP\le Q_ne^{Tc_n}\le2^{-n}e^{Tc_n-c_n^2}$ for $|z|\le T$, summable;
  locally uniform convergence gives an entire function.
No error found.

## 3. Edge cases and hypotheses

$n=0$: $I_0=(0,c_0)$, $c_{-1}=0$, conditions hold. $\ge$ versus $>$ in the conditioning is
immaterial (atomless). Atomlessness is needed for necessity (with atoms $m$ can jump) and is
part of the source's hypothesis.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 489275 (Olle 2025) | the question | opened via Stack Exchange API (body, comments, answer count) |
| open-math-agents PR 166248 | credited finite-moment refutation; not used | PR not accessible (GitHub unreachable); its Lean statement and date (4 Dec 2026) read on lefttosolve.com/p/mo-489275 |
| Hall–Wellner 1981, "Mean residual life" (added, background only) | MRL determines the law | bibliographic record and secondary accounts; not used in the proof |

## 5. Prior work

Queries: Stack Exchange API (MO and Math.SE) "conditional expectation recurrence", "mean
residual life", "mean residual life iteration", "conditional expectation tail recurrence
growth" (nothing relevant), linked/related questions of 489275 (none relevant); arXiv API sorted
by date: `abs:"conditional tail expectation" AND abs:iterat` (0), `abs:"conditional tail" AND
abs:"moment generating function"` (1, irrelevant), `abs:"mean residual life" AND
abs:characterization` (11, reliability/entropy papers, none on the iteration), `abs:"mean excess
function" AND abs:characteriz` (0); Zenodo API (newest first) `"conditional tail mean"`,
`"489275"`, `"conditional tail" AND recurrence AND growth`, `"mean residual life" AND
iteration`, `"conditioned first moments"`, `"Maximal growth of a family"`, `"tail means"`,
`"iterated conditional"`, `"entire moment generating function"`, `creators.name:"He, Zixuan" AND
conditional AND tail` (192 hits by title, none on this iteration), `"mean residual life"` (18,
none relevant) — no matching record; web search for the recurrence and for the MRL
characterization. No earlier match. The result is elementary; the classical MRL inversion
formula gives an alternative route to (b) without the MGF clause. Classification
NO-EARLIER-MATCH.

## 6. Reproducibility

No computation used or bundled.

## 7. Changes made

- ce9dd7c [Wave 37.4] Add precise statement, prior-work and reproducibility sections
- e17e263 [Wave 37.4] Confirm the credited finite-moment refutation via its public record

## 8. Open gaps and coordinator requests

No mathematical gap. The credited refutation was confirmed on lefttosolve.com (Lean statement:
no linear bound on log μ_n for X in L^{1+δ}; accepted 4 Dec 2026); it is implied by part (b).
Optional `catalog.tsv` credit column replacement: "Answers MO 489275 completely; the
finite-(1+δ)-moment refutation (open-math-agents PR 166248, 4 Dec 2026) is a special case. Background: mean residual life
characterization (Hall–Wellner 1981)." Rank 135 seems about right or slightly high for an
elementary one-page construction.
