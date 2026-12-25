---
id: Audit 2.5
rank: 1874
path: results/graphs-and-algorithms/audit-2-5-feigenbaum-simple-spectrum/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Flanagan–Lacasa–Nicosia (J. Phys. A 2019) §3.1 conjecture from numerics; no later proof found
replay: formalization/replays/check-audit-2-5-cold.sh — strict two-module cold replay, seven allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The dyadic Schur recurrence, zero-pivot kernel argument and backward invariant r+2>2|d| with the norm step correctly prove that A_n has simple spectrum for all n≠1 (n=1 triangle is the exception); edits add the precise statement and source quote, clarify that "earlier work" is an internal draft, and document the replay.
---

## 1. Statement reviewed

$F_n$ on $\{0,\dots,2^n\}$, edges $\{q2^j,(q+1)2^j\}$; claim: $A_n$ has $2^n+1$ distinct eigenvalues
for $n\ne1$; $n=1$ has $-1$ double. Source arXiv:1903.00754 §3.1, read in the PDF: "evidence
suggests instead that $q(A_n)=V_n=2^n+1$, i.e. all eigenvalues seem to be distinct, something
that we leave as a conjecture"; their $F_n=F_n^1$ ($k=1$). The edge description agrees with the
source's inflation $F_n=F_{n-1}\otimes F_{n-1}$ (checked by direct construction against the
recurrence charpoly for $n\le5$ in the replay). Literal conjecture false at $n=1$ only; header
scope line says so.

## 2. Correctness

Read in full (no Lean): Schur recurrence ($a_{j+1}=a_j-d_j^2/y_j$, off-diagonal
$-1-d_j^2/y_j$) and identity (1) re-derived by hand; nonzero-pivot case — nullity equals that of
the final $2\times2$ block, so a double eigenvalue forces $y_n=-x$, $d_n=0$; then
$y_{n-1}=-x-2=-d_{n-1}^2<0$ (strict because $y_{n-1}$ is a nonzero pivot); predecessor map
$r_*=r-2d+2$, $d_*^2=r_*(1-d)$ and $(r_*+2)^2-4d_*^2=r_*(r+2d+2)+4$ re-expanded; positivity of
$r+2d+2$ from the invariant; conclusion all conjugates in $(-2,0)$, norm of $x+1$ forces
$x=-1$, then $y_1=1$ contradicts $y_1<0$ for $n\ge2$. Zero-pivot case: $d_j\ne0$ via the
$\sqrt2$-embedding and $d_{j-1}=1+d_{j-2}^2/y_{j-2}\le1$; kernel injects into
$\ker B^\top$ (dimension 1) since the path incidence $B$ has full column rank. All conjugations
are legitimate (the quantities are rational functions of $x$ over $\mathbb Q$, conjugates are
eigenvalues hence real). No issue found.

## 3. Edge cases and hypotheses

$n=0$ (edge, $\pm1$) simple; $n=1$ triangle exception recovered by the argument (chain has only
index 0); $n\ge2$ uses index 1 in the chain. Independent float check (numpy, graph built from the
edge list): minimal eigenvalue gap positive for $n=0,2,\dots,11$ ($2.35\cdot10^{-5}$ at $n=11$),
$\approx10^{-15}$ at $n=1$.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| Flanagan–Lacasa–Nicosia arXiv:1903.00754 | conjecture, Theorem 5, definition of $F_n$ | opened and read §2.1, §3.1 |
| Flanagan PhD thesis (QMUL), §5.3.1 | "still a conjecture" | could not access (bot-protected repository page) |

## 5. Prior work

Queries: arXiv `all:"Feigenbaum graph"`, `all:"Feigenbaum graphs"`, `abs:"horizontal
visibility" AND abs:spectrum`, `all:"ruler sequence"`; Semantic Scholar citations of 1903.00754
(11 works, titles on HVGs, Haros graphs, ruler sequence; none on spectral simplicity); OpenAlex
for the published version. No proof found. `NO-EARLIER-MATCH`. The phrase "present in the
earlier work" in the file reads like a citation of prior literature; it refers to an internal
draft, now stated (hedged) in the file.

## 6. Reproducibility

`python3 checks/structure-feigenbaum-replay.py` from the entry folder: exit 0, 0.35 s, last line
`n=7: degree 129, repeated-factor gcd 1` (matches baseline). Code read: clears denominators of
the recurrence, compares with SymPy charpoly of the explicitly built graph for $n\le5$, checks
$\gcd(f,f')$ for $n\le7$. SANITY-ONLY. Command/role/expected output added to the file.

## 7. Changes made

- f865fec [Audit 2.5] Add precise statement, source quote, prior-work and replay notes
- ff5a35b [Audit 2.5] Hedge the reading of 'earlier draft'

## 8. Open gaps and coordinator requests

None. Rank 52 reasonable.

## Ranked-closure campaign audit (2026-12-25)

Added `audit_2_5_ranked_closure`, packaging simplicity at every `n≥2` and at `n=0`, the exact level-one polynomial and a direct proof that its roots are not nodup, and the dyadic edge characterization. The spectral statement concerns the actual zero-one adjacency matrix defined from `Adj`.

The strict two-module cold replay exited zero with seven reports using only `propext`, `Classical.choice`, and `Quot.sound`. External polynomial and numerical checks remain sanity-only. See `formalization/AUDIT-2-5-SCOPE.md`.
