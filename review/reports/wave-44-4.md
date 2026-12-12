---
id: Wave 44.4
rank: 135
path: results/analysis-probability-and-optimization/wave-44-4-covariance-of-word-powers/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — mean is Kjos-Hanssen (MO 160202, 2014); overlap step is Fine–Wilf 1965; limit laws are classical; n<=4 matrices Lean-checked on Left to Solve
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The exact indicator covariance of power occurrences in random words, the uniform bound Var O_k <= 26 E O_k and the large-k ratio 1+2/(q-1) are correct (formula checked against brute force including the source's matrices); credits for the mean formula, Fine–Wilf and the classical limit theorems added.
---

## 1. Statement reviewed

Uniform word of length $n$ over $q\ge2$ letters; $O_k$ = number of pairs (start, root length
$d$) forming a $k$th power (nonprimitive roots allowed). For intervals $I,J$ of lengths
$kd,\ell e$ with overlap $h$ and $g=\gcd(d,e)$, $\mathrm{Cov}(1_I,1_J)=
q^{-[(k-1)d+(\ell-1)e]}(q^{(h-d-e+g)_+}-1)$. Consequences: $\mathrm{Var}\,O_k\le26\,\mathbb EO_k$,
$0\le\mathrm{Cov}(O_k,O_\ell)\le26\sqrt{\mathbb EO_k\mathbb EO_\ell}$ for all $n,k,\ell,q$;
$\mathrm{Cov}=nC_{k,\ell,q}+O(1)$ with $C>0$; $\mathrm{Var}\,O_k/\mathbb EO_k\to1+2/(q-1)$ as
$k,n-k\to\infty$; plus a multivariate CLT (fixed exponents) and a compound Poisson limit
($np^{k-1}\to\lambda$).

Source: MO 166303 (Kjos-Hanssen, 15 May 2014; fetched via the Stack Exchange API: 0 answers,
2 comments, one by A. Quas suggesting the answer is yes via Alon–Spencer). Binary alphabet;
question: are the entries of $\Sigma_n$ "rather small compared to the means". The entry answers
for all $q$: same linear order as the means, bounded by 26 times them. The occurrence
convention matches the source (the formula reproduces $\Sigma_2,\Sigma_3,\Sigma_4$ exactly);
convention paragraph added to the file.

## 2. Correctness

Checked in full:
- Joint probability $=q^{C-|I\cup J|}=q^{\delta}q^{-(k-1)d-(\ell-1)e}$ with $\delta=h-d-e+C$
  the cycle rank; $\delta=(h-d-e+g)_+$ is Fine–Wilf (sharp length $d+e-g$) in graph form. The
  direct proof of Fine–Wilf given is a sketch; the statement is the classical theorem, so
  nothing depends on the sketch.
- Variance bound: joint $=q^{-ke+g-r}$ when $\delta>0$; $kj+1$ shifts with $r=0$, at most 2 per
  $r>0$; $q^{-e+g}\le q^{-j}$; $1+2/(q-1)\le3$; the double sum $\le2[3+(2k+6)x/(1-x)]$ using
  $\sum2^{-j}=\sum j2^{-j}=2$; $x/(1-x)\le1$, $kx/(1-x)\le k/(2^{k-1}-1)\le2$ for $k\ge2$
  (equality at $k=2$) — total 26. $\mathbb EO_k\ge Mx$. All recomputed.
- Large-$k$ ratio: $d=e=1$ terms $Mx(1-x)+2\sum_{r\le\min(k-2,M-1)}(M-r)(xq^{-r}-x^2)$ (the
  covariance vanishes for $r\ge k-1$ since then $h\le1$); higher periods $O(Mkx^2)$ from the same
  bound; $\mathbb EO_k/(Mx)\to1$. Correct.
- Linear asymptotics and $C>0$ ($d=e=1$, equal starts, $\delta=\min(k,\ell)-1\ge1$). Correct.
- CLT and compound Poisson: read for coherence. Blocking/truncation argument and the marked
  run-start factorial moments are standard; first-moment bound for root length $\ge2$,
  $np^{2(k-1)}/(1-p^{k-1})\to0$, and the mark law $\theta p^{j-1}$ with total intensity
  $\theta\lambda$ recomputed.
Brute force (scratch, exact rationals, all pairs $(k,\ell)$): formula equals the true covariance
for $q=2$, $n\le8$ and $q=3$, $n\le6$; max $\mathrm{Var}/\mathbb E$ observed 1.81. No error found.

## 3. Edge cases and hypotheses

$k\le n$ needed for $\mathbb EO_k\ge Mx$ (stated). $d=e$, nested and disjoint intervals are
covered by the formula (checked by brute force). Exponent 1 excluded (deterministic).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 166303 | the question, $\Sigma_2..\Sigma_4$ | opened (API), matrices reproduced |
| MO 160202, Kjos-Hanssen answer 160216 (added) | mean formula | opened (API), formula read |
| Fine–Wilf, Proc. AMS 16 (1965) (added) | overlap length $d+e-g$ | standard theorem, statement known; paper not opened |
| Hoeffding–Robbins, Duke 1948 (added) | CLT for $m$-dependent sequences | standard; not opened |
| Čekanavičius–Novak, Probab. Surveys 19 (2022) 271–350 (DOI 10.1214/22-PS8, already linked) | compound Poisson for runs | DOI metadata resolved; contents not read |
| Left to Solve / open-math-agents PR 207665 | prior Lean check of $n\le4$ | lefttosolve.com/p/mo-166303 opened: Lean statement is exactly the 14 entries of $\Sigma_2..\Sigma_4$, accepted 7 Dec 2026; PR itself not reachable (GitHub) |

## 5. Prior work

Queries: arXiv API (newest first) `abs:squares AND abs:"random word" AND abs:variance` (0),
`abs:"number of squares" AND abs:random AND abs:words` (1, subpalindromes), `abs:"squares" AND
abs:"random words"` (3, irrelevant), `abs:"powers" AND abs:"random words" AND abs:occurrences`
(0), `abs:repetitions AND abs:"random words" AND abs:"central limit"` (0), `abs:"tandem repeats"
AND abs:random AND abs:"compound Poisson"` (0), `au:Kjos-Hanssen` (67; none on powers in random
words); Zenodo API `"166303"`, `"powers in a word"`, `"random word" AND squares AND covariance`,
`"Fine-Wilf" AND covariance`, `"kth powers" AND "random words"`, `"random words" AND squares`,
`repetitions AND "random words"`, `"Kjos-Hanssen"` — no relevant record; MO linked questions
(160202 only); web search on variance/covariance of square counts in random words (word-
statistics CLT literature, e.g. arXiv:2012.00742, but nothing on powers). Pattern-occurrence
theory (correlation polynomials, Guibas–Odlyzko) treats a fixed pattern, not the union over all
roots. Classification NO-EARLIER-MATCH; ingredients credited in the file.

## 6. Reproducibility

No bundled code; proof uses none. Brute-force comparison done in scratch (≈10 s), described
in the file as not bundled.

## 7. Changes made

- 2b4af5e [Wave 44.4] Credit the mean formula, Fine-Wilf and classical limit theorems; state conventions

## 8. Open gaps and coordinator requests

No mathematical gap. Optional `catalog.tsv` credit column replacement: "Mean formula:
Kjos-Hanssen (MO 160202 answer, 2014); overlap step: Fine–Wilf (1965); n≤4 matrices
Lean-checked by open-math-agents PR 207665 (7 Dec 2026). New here: general covariance formula,
uniform 26 bound, large-k ratio." Rank 135 looks reasonable.
