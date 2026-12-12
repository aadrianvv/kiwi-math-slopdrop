---
id: Wave 53.7
rank: 59
path: results/enumerative-combinatorics/wave-53-7-lis-bivariate-nonholonomic/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Kauers–Wang 2609.02220 pose it (sector k ≥ n/2 D-finite); Gessel 1990, Rains 1998 ingredients
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The Fourier/stationary-phase argument (law of 2 Re tr U on U(k) is singular at all k+1 critical values) rules out uniform recurrences for the LIS array in either single shift direction, which by Kauers–Wang's own definition means the full array is not D-finite; edits state theorems (A)–(C), make that consequence explicit, and add credits.
---

## 1. Statement reviewed

$a_{n,k}=\#\{\sigma\in S_n:\mathrm{LIS}\,\sigma=k\}$. (A) no nonzero $\sum_{j\le r}p_j(n,k)a_{n+j,k}=0$
valid for all $n\ge k$, $k\ge k_0$; (B) no nonzero $\sum_{j\le r}p_j(n,k)a_{n,k+j}=0$ valid for
$n\ge k+r$, $k\ge k_0$; (C) a single-column recurrence of order $r<k$, degree $d$, needs
$d+3r\ge2k+1$. Source: Kauers–Wang arXiv:2609.02220v1 (2 Sep 2026), §1, opened: D-finiteness
"requires" one recurrence of each single-direction form, and "we believe that there are no
such recurrences that hold for all n and k". (A) alone settles that belief, so the array is
not D-finite in KW's sense. The previous scope line ("does not rule out mixed-shift bivariate
D-finite relations") was accurate about mixed shifts but obscured that this is precisely KW's
question; rewritten (no change to what is proved). Mixed-shift whole-array recurrences and
D-finiteness of a generating function in Lipshitz's sense remain untouched; the file says so.

## 2. Correctness

Read the whole argument; checked in full:
- §1: coefficient extraction of $L_kF_k$ (recomputed: coefficient of $t^{2(N+r)}$ is
  $(N!)^{-2}\sum_jp_j(N,k)a_{N+j,k}$), support of the error in degrees $2k..2(k+r-1)$ (needs
  $k>r$), the Euler-factor annihilator, nonvanishing for all but finitely many $k$, Fourier
  swap $t^u\partial_t^v\leftrightarrow\partial_x^ux^v$ keeping orders/degrees bounded, and
  regularity of distributional solutions away from zeros of the leading coefficient. **OK.**
- §2: $\sum_n u_k(n)t^{2n}/(n!)^2=\int_{U(k)}e^{t(\mathrm{tr}U+\overline{\mathrm{tr}U})}dU$ via
  rotation invariance and $E|\mathrm{tr}U|^{2n}=\#\{\mathrm{LIS}\le k\}$ (Rains 1998); $n=0$
  term for $k\ge2$; Weyl density; critical points $\theta_i\in\{0,\pi\}$, values $2(k-2j)$. **OK.**
- §3: phase exactly $\xi_j-\sum_{i\le p}x_i^2+\sum_{i>p}x_i^2$ with $x=2\sin(\cdot/2)$
  (rechecked $2\cos\theta=2-x^2$, $=-2+x^2$ near π); leading amplitude term is the two
  Vandermonde squares (between-cluster chords → 4); decay exponent
  $(k+p(p-1)+q(q-1))/2=(p^2+q^2)/2$; cluster Fresnel factors $(\pm i)^{-m^2/2}\times$ positive
  Gaussian integral; all $\binom kj$ critical points contribute equal coefficients; parity
  disjointness of $\mu_{k-1}$'s critical values. **OK.** The degenerate-amplitude stationary
  phase is standard (Hörmander Thm 7.7.5, lower terms vanish below the amplitude's order);
  the file states it without that reference — added.
- §4: regrouping $\nu_\ell=\mu_\ell-\mu_{\ell-1}$, lowest measure index $K=k+j_0-1$ with
  coefficient $-R_{j_0}$; choice of $\xi$ avoiding the boundedly many zeros of its leading
  coefficient; exponent gap $e_{K+2}-e_K=K+1$ beats the bounded operator orders. **OK.**
- (C): order/degree count $d+3r$ for $D_k$, $2k+1$ singular points of $\nu_k$. **OK.**

Confidence medium only because the analytic steps (stationary phase with degenerate
amplitude, distributional ODE regularity) are applied as standard black boxes without
written-out remainder estimates; I found no error.

## 3. Edge cases and hypotheses

$k>r$ needed in §1 (holds for large $k$); (C) treats $r\ge k$ separately (automatic).
$k\ge2$ for $\nu_k$ to be a difference of two Weyl pushforwards. Fourier conventions affect
only constants.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Kauers–Wang arXiv:2609.02220v1 §1–2 | question, definition, Gessel determinant | opened and read |
| Gessel, JCTA 53 (1990) | column D-finiteness, determinant | via KW's citation [1] |
| Rains, EJC 5 (1998) R12 | unitary moment = #LIS ≤ k | standard (added credit); re-derived via Schur–Weyl/RSK as in file |
| Weyl integration; Hörmander I Thm 7.7.5 | torus density; stationary phase | textbook |

## 5. Prior work

Queries: arXiv `abs:"longest increasing subsequence" AND abs:"D-finite"`, `abs:"longest
increasing" AND abs:recurrence AND abs:permutations`, `all:Kauers AND all:Wang AND
abs:increasing` (only the source), `abs:trace AND abs:unitary AND abs:density AND
abs:singular`, `abs:"not D-finite" AND abs:"stationary phase"`; web: "number of permutations
with longest increasing subsequence exactly k bivariate D-finite not holonomic recurrence
uniform in k", "distribution of the trace of a random unitary matrix density singularities
…". Nothing proves KW's expectation or the singular-support statement. NO-EARLIER-MATCH.
GitHub not reachable from this environment.

## 6. Reproducibility

No computation used or bundled; the file now says so.

## 7. Changes made

- 0c623e8 [Wave 53.7] State theorems (A)-(C), quote Kauers-Wang's D-finiteness definition, add prior-work section

## 8. Open gaps and coordinator requests

No gaps. Scope clarification (not a narrowing): please update `catalog.tsv` Wave 53.7.
Scope column → "No uniform polynomial recurrence in either single shift direction (n alone
or k alone) for the full LIS array; by Kauers–Wang's definition (2026, §1) the array is
therefore not D-finite on its full domain, answering their stated expectation. Mixed-shift
whole-array recurrences are not ruled out." Credit column → "Kauers–Wang (2026) prove
D-finiteness on the sector k ≥ n/2 and pose the full-array question; Gessel (1990) and Rains
(1998) supply the unitary-integral representation. Retained scope: whole-array nonexistence
of single-direction recurrences, hence non-D-finiteness in Kauers–Wang's sense."
`RANKING.md` blurb → "Rules out uniform polynomial recurrences in either single shift
direction, so the full array is not D-finite in Kauers–Wang's sense; mixed-shift relations
are not addressed." The rank (59) was set reflecting "the single-direction obstruction only";
since that obstruction is exactly KW's notion, a modest upward move could be considered.
