---
id: Wave 15.3
rank: 103
path: results/enumerative-combinatorics/wave-15-3-derangement-proportion-interval/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — Z. He, Zenodo 10.5281/zenodo.24799219 (3 Dec 2026), Thm 1 (same statement incl. common growth rate, closely similar construction); S. Schubr, Zenodo 10.5281/zenodo.25076633 (10 Dec 2026, after this collection's public release), Thm 1.1
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The proof that every x in [0,1] is a limiting derangement proportion of an infinite permutation class at one common growth rate is correct, but the same theorem with a closely parallel construction is Theorem 1 of He's Zenodo preprint of 3 Dec 2026 (and, without the common growth rate, Schubr's of 10 Dec 2026); credit rewritten, k/(k+1) re-credited to Zhang–Ma.
---

## 1. Statement reviewed

For every real $x\in[0,1]$ there is an infinite permutation class $C$ with
$|C_n^\circ|/|C_n|\to x$; moreover one $r\in(1/26,1/4)$ works for all $x$, with
$|C_n|^{1/n}\to1/r$. Source: Vatter, arXiv:2602.16355v4 (25 Nov 2026; DMTCS 28:1), §4 p. 18,
the follow-up right after Question 4.3: "What values in [0, 1] are achievable?" (PDF opened).
The entry answers that follow-up completely; Q4.3 itself (which classes converge) is not
addressed, as the file says. The header link says "Q4.3"; the file now quotes the exact
follow-up. The old header credit "Vatter v4 already records nonconvergence" was inaccurate in
emphasis: v4 records nonconvergence (Av(12)) in the body and, in the Updates, Zhang–Ma's
$k/(k+1)$ — replaced.

## 2. Correctness

Targeted read, all sections. Checked in full:
- $r$ bounds: $i_{13}\ge12!=479001600>4^{13}=67108864$ (first entry maximal ⇒
  sum-indecomposable), $P(1/26)\le\sum(1/2)^j<1$; dominant simple pole of $1/(1-P)$.
- Transfer lemma: $\alpha\in L$ with $|\alpha|>M$ has ≥2 sum blocks, hence is
  skew-indecomposable and is the first skew component — uniqueness; displacements of $\alpha$
  in $[-(M-1),M-1]$; fixed points from $\beta$ impossible for $n>2j-1$; for $j<M$ the
  block $1$ ($j=0$) or $23\cdots(j+1)1$ (displacement $-j$) must be absent, lowering growth.
  Formula $1-K/T(r)$, $K=\sum_{j<M}t_jr^j$, correct; dominated convergence justified by
  $L_s\le Ar^{-s}$ and $T(r)<\infty$ (growth of $T\le4<1/r$).
- Digits: tagged $u_m\oplus\tau$ form an antichain (sum-indecomposable $u_m$ lies in one
  summand; $m>p$); $T$ is a class for any subset; interval
  $\{\sum d_kr^k\}=[0,p!/(1-r)]$ needs $p!\,r/(1-r)\ge1$, true for $p\ge5$, $r>1/26$;
  $W_p=p!\,r^{2p+14}/(1-r)\to\infty$; $t_j=j!$ for $j<M\le p$ so $K$ is fixed.
- Denominator grid $N_A=L\oplus A$: unique split before the first large sum block; gaps
  $r^q\le r^{M+1}$; $s_q\ge(q-1)!$ gives divergence; derangements negligible (singleton
  blocks of the $L$ prefix are fixed points).
- Mixing: for large $n$ members of $N_A$ are sum-decomposable, nontrivial skew sums are not;
  overlap is $L$ (the $\beta=\emptyset$ term), so the count is $a r^{-n}(T(r)+J_A)$ and the
  fraction $(T(r)-K)/(T(r)+J_A)$; solvability for $J_A$ on the grid for large $p$ checked.
- Endpoints ($L$: 0; $L\ominus L$: 1, $\Theta(nr^{-n})$ vs $O(r^{-n})$) and the rational
  section ($a/b$ exactly for $n>2b$) recomputed by hand.
No error found.

## 3. Edge cases and hypotheses

$x=0,1$ handled separately; $a=0$ in the rational section gives 0. $p\ge\max(5,M)$ needed for
both the digit condition and $K$ independent of $p$ — the proof takes $p$ large. The double-
ended fork family exists at every length $\ge$ some $m_0$ (inflated increasing oscillations).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Vatter, arXiv:2602.16355v4 §4 + Updates | the question; Zhang–Ma $k/(k+1)$ | opened (PDF), text quoted |
| Albert–Brignall–Ruškuc–Vatter, arXiv:1602.00672 §9 | double-ended fork antichain $U\subset$ Av(321) | opened; §9 "Well-Quasi-Ordered Subclasses", Fig. 10, antichain $U$ — correct |
| Vatter arXiv:0807.2815; Bevan arXiv:1410.3679 (added) | antichain + digit-interval method | standard; cited by both preprints for this |
| He, Zenodo 24799219 (added) | — (prior statement) | opened PDF: abstract, intro, Theorems 1–2, construction |
| Schubr, Zenodo 25076633 (added) | — (prior statement) | opened PDF: abstract, Theorem 1.1, strategy |

Original novelty wording (removed from the file, wrong attribution): "Vatter already gives the
fractions $k/(k+1)$ from bounded decreasing tails in the final updates; the rational
construction is an elementary extension and not a separate result. Variation on antichains and
use of digit intervals have precedents in permutation-class *growth-rate* spectra. The
candidate contribution is the transfer lemma and the denominator grid that together give the
entire spectrum, not the antichain or digit lemma in isolation. Targeted searches by author,
question, interval and antichain did not find a matching derangement-spectrum result. The
parent convergence classification remains open here."

## 5. Prior work

Queries: arXiv API (sorted by date) `abs:derangements AND abs:"permutation classes"`,
`… "permutation class"`, `abs:derangement AND abs:proportion AND abs:pattern`,
`abs:"fixed points" AND abs:"permutation classes"`, `au:Vatter`, `abs:derangements AND
abs:Vatter` (hits: Vatter survey; Dougherty-Bliss et al. 2608.27583 separable derangements;
Zhou–Yu 2609.29392; Pantone–Vatter 2610.30369 — none on the spectrum); web "derangements
permutation classes limiting proportion every value in [0,1] Vatter Question 4.3", "Wenlin
Zhang Haobo Ma derangements" (found Falgas-Ravry et al. 2610.34328 on first-order limit sets —
different property); Zenodo API `"derangement proportion"`, `derangements AND "permutation
classes"`, `Vatter AND derangements` → **He (2026-12-03)** and **Schubr (2026-12-10)**.

He, Theorem 1: "There is a finite number γ>1 such that every p∈[0,1] is p(C) for a proper
infinite permutation class C with lim|C_n|^{1/n}=γ" — exactly the entry's theorem. Method: base
of direct sums of short sum-indecomposables (length ≤20), $(\mathcal B\oplus\mathcal F)\cup
(\mathcal B\ominus\mathcal D)$, antichain of inflated increasing oscillations, overlapping
intervals — the same architecture as the entry (which uses $L\ominus T$ and $L\oplus A$,
$M=13$). He additionally proves identical enumeration (Thm 2). Schubr, Theorem 1.1: every
$x\in[0,1]$ by a different construction (marked singletons, $M/(M+q\rho)$, Vatter's
growth-rate classes), no common growth rate. He's preprint (3 Dec) predates the repository's
initial release (9 Dec). Classification KNOWN-RESULT; what remains specific is an independent
write-up of the same method.

## 6. Reproducibility

`python3 …/checks/replay_derangement_proportion.py` → exit 0, 0.18 s, expected line (matches
baseline). Code read: toy $M=2$ base (layered permutations), exhaustive set comparisons for
$n=10..16$, plus exact-rational digit greedy. It checks a toy analogue, not the $M=13$
construction; SANITY-ONLY. Added a Reproducibility section.

## 7. Changes made

- 61dec04 [Wave 15.3] Credit the December 2026 preprints that contain the theorem; quote the source question

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Known result: Theorem 1 of Z. He, Zenodo 10.5281/zenodo.24799219 (3 Dec 2026) — full [0,1] spectrum at one common growth rate, same method; also S. Schubr, Zenodo 10.5281/zenodo.25076633 (10 Dec 2026, after this collection's public release), different construction. k/(k+1): Zhang–Ma (Vatter v4 Updates). This entry is an independent exposition."
- `catalog.tsv` scope / `RANKING.md` blurb: "Every real number in [0,1] is an attainable limiting derangement proportion of an infinite permutation class, at one common growth rate (answers the follow-up to Vatter Q4.3) — independent proof of a result of He (Zenodo, Dec 2026); the convergence classification Q4.3 remains open."
- Rank 103 looks too high for an independent re-proof of a preprinted theorem; suggest moving it down with the other KNOWN-RESULT entries.
