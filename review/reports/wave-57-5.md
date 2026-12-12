---
id: Wave 57.5
rank: 94
path: results/enumerative-combinatorics/wave-57-5-nested-binomial-polynomial-conjectures/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 468413 (2024, unanswered) poses the assertions; Stanley EC1 Prop. 4.2.3 reciprocity and classical Legendre facts are the tools
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Classification of palindromic h_{t,d}, refutation of even-t real-rootedness for every even t≥4 and of shifted log-concavity for every odd t≥3 (large d) are correct; edits quote the MO clauses, mark the parts left open (t=2 real-rootedness, even-t shifted log-concavity, higher nesting), credit the reciprocity theorem and OEIS rows, and point the unshifted clause to Wave 59.2.
---

## 1. Statement reviewed

With $p(n)=\binom{\binom nt}d=\sum_kA_k\binom nk$, $N=td$, $f(x)=\sum_kA_kx^{N-k}$, $h(x)=f(x-1)$:
(i) for all $t,d\ge1$, the nonzero part of $h$ is palindromic iff $t$ is even or $\min(t,d)=1$;
(ii) for $d=2$, $f_{t,2}$ (degree $t-1$) has exactly one real root ($x=-1$, simple) for even
$t\ge2$ and none for odd $t\ge3$, so real-rootedness fails for every even $t\ge4$;
(iii) for every odd $t\ge3$ there is $d_0(t)$ with $h_1^2<h_0h_2$ for all $d\ge d_0$; $(3,8)$ is
an instance.

Source: MO 468413 (CHUAKS, 2024-04-05, 0 answers; body and comments fetched via the Stack
Exchange API). It asks: unshifted log-concavity of $A_{t,d,k}$ (Wave 59.2); "for $t$ even
$f_{t,d}(x)$ are real rooted"; "In all cases, $h_{t,d}(x)$ … is always log-concave and
palimdormic", example $h_{2,4}=15x^4+75x^3+15x^2$; and similar behaviour for higher nesting. The
entry refutes the two universal claims and classifies palindromicity — a correct answer to the
assertions as stated. It does not decide real-rootedness at $t=2$ or shifted log-concavity for
even $t$ (both numerically true on small grids, see §3), which the file now says explicitly.
Catalog scope "full shifted palindromicity classification and infinite refutations" is accurate;
its tail "unshifted log-concavity remains open" is outdated since Wave 59.2 (request in §8).

**Lean** (`formalization/KiwiLean/Wave57_5.lean`): `newton` (binomial-basis expansion with
$A$ as forward differences), `shifted_counterexample` ($h_{3,8}$: $h_1^2<h_0h_2$, $h_0=1$,
$h_{19}=45$, degree 19, hence non-palindromic) and `even_nonreal_root` ($f_{4,2}$ has a root with
nonzero imaginary part). These are concrete instances only; the 🟡 badge and SCOPES text
("prior concrete counterexamples and the Newton expansion; not the retained classifications or
infinite families") are accurate.

## 2. Correctness

Read in full the parts Lean does not cover:
- §1 reciprocity: checked $h(x)=x^NB(1/x)$ from $B(z)=\sum_kA_kz^k(1-z)^{N-k}$; the even-$t$
  identity $p(-n)=p(n+t-1)$ gives $G(1/z)=-z^{1-t}G(z)$ and $B(z)=(-1)^Nz^{N+t}B(1/z)$ with $N$
  even. Odd $t$: $(-1)^Np(-n)=b_n$ (signs checked: $\binom{-n}{t}=-\binom{n+t-1}t$,
  $(-1)^N=(-1)^d$), $h_0=b_1=1$; palindromy forces $p(n)=(-1)^Np(\nu-1-n)$, and the
  coefficient of $n^{N-1}$ ($-cN(t-1)/2$, since lower terms of $\binom{\binom nt}d$ in
  $\binom nt$ have degree $\le N-t<N-1$) forces $\nu=t$, impossible for $d\ge2$. Correct.
- §2: two-edge count and Legendre identity (replayed for $t\le12$); the real-root count via
  $y=1+2/x$ (bijection real $x\ne0$ ↔ real $y\ne1$, multiplicities preserved), $P_t>1$ on
  $(1,\infty)$, $|P_t|<1$ on $(-1,1)$, parity on $(-\infty,-1)$, simple root at $y=-1$ for even
  $t$ ($P_t'(-1)=-t(t+1)/2$). Correct; for $t=2$ the degree is 1, so no refutation there — the
  entry correctly says "even $t\ge4$".
- §3: $\deg_d b_2=t$, $\deg_d b_3=\binom{t+2}2-1$, $\deg_d(h_0h_2)=t(t+3)/2>2t=\deg_d h_1^2$
  for $t>1$, leading coefficient of $b_3$ positive. Correct. Values $(1,140,20485)$ recomputed.

## 3. Edge cases and hypotheses

$t=1$ or $d=1$: $f=h=1$, palindromic (included). $t=2$: real-rootedness not refuted; exact
real-root count (sympy) finds $f_{2,d}$ real-rooted for $2\le d\le11$. Even $t$: shifted
log-concavity of $h$ holds for $t=2,d\le11$ and $t\in\{4,6\},d\le7$ (my computation, recorded
as remarks in the file). Odd $t$, small $d$: e.g. $h_{3,2}=1+3x+6x^2$, $h_{3,3}$ log-concave;
the threshold $d_0(t)$ is not made explicit (not claimed).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 468413 + comments | definitions, assertions, covering interpretation | opened (SE API) |
| Stanley EC1 2nd ed. Prop. 4.2.3 (added) | $\sum_{n\ge1}p(-n)z^n=-G(1/z)$ | standard; statement confirmed as cited in arXiv 2301.00405 (book not opened) |
| DLMF 18.5, 18.10, 18.14.1 | Legendre expansion about 1, Laplace integral, $\lvert P_t\rvert\le1$ | standard facts; links checked by section number |
| OEIS A054548, A216805 (added) | $t=2$ rows of $A$ | opened |
| open-math-agents Lean work (header) | credited for the concrete counterexamples | could not open (GitHub unreachable from this environment) |

## 5. Prior work

Queries: web "\"nested binomial\" coefficients log-concave palindromic real-rooted MathOverflow
468413"; web "open-math-agents nested binomial MO468413 Lean counterexample"; arXiv API
`all:"nested binomial"` (6 hits, all physics/statistics), `abs:hypergraph AND abs:covers AND
abs:polynomial AND abs:roots`, `abs:"no isolated vertices" AND abs:"real-rooted"`,
`abs:"binomial basis" AND abs:palindromic`, `abs:"edge covers" AND abs:"log-concave"`,
`abs:"set covers" AND abs:"real roots"`, `abs:"Legendre polynomial" AND abs:covers` (sorted by
date, none relevant, nothing from Oct–Dec 2026 on this topic); OEIS for rows
`15,135,330,315,105` (→ A216805, Govindarajan 1203.4419 triangle = $A_{2,d,k}$; A054548),
`1,10,65,120,80,4`, `1,22,338,2004,5175`, `4,100,480,945,840,280`, `1,205,3600,22820`,
`35,70,45,10`, `1,140,20485` (no match). No answer on MO; no paper treats the real-rootedness or
palindromicity assertions. NO-EARLIER-MATCH; ingredients (reciprocity, Legendre) now credited.

## 6. Reproducibility

`python3 results/…/checks/nested-binomial-replay.py` → exit 0, 0.45 s, expected line (matches
baseline). Code read: exact integer forward differences and shift, grid $t\le12,d\le13$ for the
classification, Legendre identity $t\le12$ via sympy, $(3,8)$ witness. SANITY-ONLY. Added a
Reproducibility section with command, output and runtime.

## 7. Changes made

- d1c66bf [Wave 57.5] Quote the MO clauses, delimit what stays open, add prior-work and replay sections

## 8. Open gaps and coordinator requests

No mathematical gaps. `catalog.tsv` scope column, replace with: "MO468413: full shifted
palindromicity classification; refutes even-t real-rootedness (every even t≥4, d=2) and shifted
log-concavity (every odd t≥3, large d). t=2 real-rootedness and even-t shifted log-concavity
remain open; unshifted log-concavity is Wave 59.2." Credit column unchanged except: the
open-math-agents attribution could not be traced (GitHub unreachable); keep it visible for the
owner to confirm. Rank 94 is reasonable (Wave 59.2, the main clause, ranks higher).
