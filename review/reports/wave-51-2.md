---
id: Wave 51.2
rank: 1672
path: results/analysis-probability-and-optimization/wave-51-2-berzunza-ojeda-janson-zero-radius-forests/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — leaf concentration is Janson 2012 Thm 10.4/7.11; the answer to BOJ Problem 3.4 is a short corollary
replay: formalization/replays/check-wave51-2-cold.sh — strict 16-module cold replay, 15 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The exact conditional hypergeometric singleton law and the elementary radius-zero leaf concentration are correct, giving a positive (stronger) answer to Berzunza Ojeda–Janson Problem 3.4; credits sharpened (Janson Thm 10.4 already gives the concentration).
---

## 1. Statement reviewed

Let $\varphi=(\varphi_k)$ be weights with $\varphi_0>0$, some $\varphi_k>0$ with $k\ge2$, and $\Phi(z)=\sum\varphi_kz^k$ of radius of convergence $0$. Let $\mathcal T^\varphi_{n,m}$ be the random ordered forest of $m$ plane rooted trees with $n$ vertices in total, chosen with probability proportional to $\prod_v\varphi_{d^+(v)}$, for $n$ with positive partition function. Claims:

(a) (exact, any weights, any $n>m\ge1$) conditionally on the outdegree histogram $(n_j)$, the number $S$ of one-vertex trees is hypergeometric: $m-1$ draws from $n-1$ objects of which $n_0$ are marked; $S=m$ if $n=m$.

(b) (radius zero) $N_0/n\to1$ in probability, uniformly in $m$; for fixed $m$, $P(S=m-1)\to1$, i.e. w.h.p. the forest is one tree on $n-m+1$ vertices plus $m-1$ singletons. This implies Lemma 3.1 of the source (largest tree $n-O_p(1)$, others $O_p(1)$) in the radius-zero case, which is exactly what Problem 3.4 of arXiv:2009.00572 conjectures.

## 2. Proof read

- Weight is a function of the histogram; conditional law is uniform on forests with that histogram. OK.
- Cycle-lemma count $\frac mn\frac{n!}{\prod n_j!}$. OK (standard; verified by brute force, §6).
- Removing $k$ prescribed singleton components: bijection onto forests with $m-k$ trees, $n-k$ vertices, $n_0-k$ leaves. OK. Recomputed the ratio by hand: $\frac{m-k}{m}\frac{n}{n-k}\frac{(n_0)_k}{(n)_k}=\frac{m-k}{m}\frac{(n_0)_k}{(n-1)_k}$; so $E\binom Sk=\binom{m-1}k\frac{(n_0)_k}{(n-1)_k}$. OK. These are the binomial moments of the stated hypergeometric law; both laws live on $\{0,\dots,m-1\}$ (for $n>m$ some vertex has positive outdegree, so $S\le m-1$ and $n_0\le n-1$), so binomial moments $k=0,\dots,m-1$ determine them. OK. (Added the ratio display to the file.)
- Concentration: normalising $\varphi_0=1$ is an equivalence ($a=1/\varphi_0$, $b=1$) that does not change the forest law. Choice of $d$ uses $\limsup\varphi_d^{1/d}=\infty$. Batch replacement $d\times$(degree $j$) $\to$ $j\times$(degree $d$) $+(d-j)\times$(degree 0) preserves $\sum n_j=n$ and $\sum jn_j=n-m$; the new histogram is realisable (cycle-lemma count positive). Number of batches $\ge\varepsilon n/(2d)$ for $n\ge2d/\varepsilon$; per-batch factor $>\exp(d(2\log4+2)/\varepsilon)$; total factor $>4^ne^n$. Recomputed. Number of forests $<\binom{2n-m-1}{n-1}<4^n$ via preorder degree sequences. So $P(n_j\ge\varepsilon n)\le e^{-n}$ for $n\ge2d/\varepsilon$, independent of $m$. OK. (Added the batch computation to the file.)
- $\sum_{j>K}n_j\le(n-m)/(K+1)$, so $N_0/n\to1$; for fixed $m$, $\binom{n_0}{m-1}/\binom{n-1}{m-1}\ge((n_0-m)/(n-1))^{m-1}\to1$ in probability, bounded, so $P(S=m-1)\to1$. OK.
- §7 remark: $\mathcal T_{n,2}$ of the source is $\mathcal T^\varphi_{n,2}$ with $\varphi_k=w_{k+1}/k!$ (source (6.2), (7.3)); the conclusion applies when that $\varphi$ has radius zero. Clarified in the file.

## 3. Edge cases and hypotheses

$n=m$ (all singletons, handled); $m=1$ (trivial, $S=0$ for $n>1$); $\varphi_j=0$ (bad event empty); gaps in the support of $\varphi$ (the argument only uses $j$ with $\varphi_j>0$ and some $d$ with $\varphi_d$ huge); sizes $n$ with zero partition function excluded as in the source. The "w.h.p." statement is along admissible $n$; uniformity in $m$ of the bound $P(n_j\ge\varepsilon n)\le e^{-n}$ checked.

## 4. Cited results

| Citation | What is used | How verified |
|---|---|---|
| Berzunza Ojeda–Janson, arXiv:2009.00572v2 §3.1, §3.4, Lemma 3.1, Problem 3.4, §7 | model and the open problem | opened and read (PDF); Problem 3.4 quoted verbatim into the proof file |
| Cycle lemma (Janson survey Lemma 14.3; Takács/Wendel/Pitman) | forest count by histogram | opened Janson Lemma 14.3; also brute force $n\le14$ |
| Janson, Probab. Surveys 9 (2012), Thm 7.11(ii), Thm 10.4 (case $\rho=0$, §13) | not used by the proof; credited as prior source of $N_0/n\to1$ | opened and read (arXiv:1112.0510) |

CPC publication data (31(3) (2022) 368–410) taken from OpenAlex.

## 5. Prior work

Queries: arXiv API by id; web searches "simply generated forest radius of convergence zero largest tree small trees tight condensation", "Berzunza Janson Problem 3.4 simply generated forests radius of convergence 0 solved", "simply generated forest fixed number of trees radius of convergence 0 singleton"; OpenAlex/Semantic Scholar citing lists of the source (Semantic Scholar returned none; OpenAlex listed none relevant). Read Janson's survey §§7, 10, 13, 14, 18.7.

Finding: Janson's Theorem 10.4 (balls in boxes, $\rho=0$: $\pi_0=1$) applies to the forest histogram directly, because by the cycle lemma the histogram of $\mathcal T^\varphi_{n,m}$ has the same law as the occupancy histogram of $B_{n-m,n}$; hence $N_0/n\to1$ is known, and the entry's elementary concentration proof is an alternative proof. The exact singleton hypergeometric law, and the explicit resolution of Problem 3.4, were not found anywhere. Classification NO-EARLIER-MATCH, with the caveat (now in the file) that the resolution is a short corollary of Janson 2012 plus the exact law. Public AI-proof repositories on github.com were not searched in this review.

## 6. Reproducibility

The proof needs no computation. Added `checks/check-forest-singleton-law.py` (SANITY-ONLY, standard library): exhaustive enumeration of all plane forests with $n\le12$, exact comparison of the cycle-lemma count and the conditional singleton law (2421 point probabilities, 0 mismatches, ~2 s); I also ran it with bound 14 (5219 point probabilities, 0 mismatches, ~14 s). Part 2 prints exact $P(S=m-1)$ for $\varphi_k=k!$: e.g. $m=2$: 0.8225, 0.9331, 0.9720, 0.9868 at $n=10,20,40,80$ (computed via $E\binom S{m-1}=m\,Z(n-m+1,1)/Z(n,m)$, $Z(n,m)=\frac mn[z^{n-m}]\Phi^n$; cross-checked with an inclusion–exclusion version, same values).

## 7. Changes made

- d179b5b [Wave 51.2] Add self-contained statement and spell out two computations
- 49efc99 [Wave 51.2] Credit Janson's Theorem 10.4 and the cycle lemma precisely
- b397907 [Wave 51.2] Add sanity-only brute-force check of the singleton law
- (this report) [Wave 51.2] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. Status changed ⬜→⚙️ (sanity-only check added). Requested `catalog.tsv` edits for `Wave 51.2`: `status`/`has_checks` → `⚙️`; `credit_and_scope_notes` →
"Source arXiv:2009.00572 / CPC 31 (2022) Problem 3.4. Leaf concentration N_0/n→1 is prior (Janson 2012, Thm 7.11 for trees; Thm 10.4 applies to forests via the cycle-lemma histogram identity); retained contribution is the exact conditional hypergeometric singleton law and the resulting (stronger) positive answer to Problem 3.4."

## Ranked-closure campaign audit (2026-12-25)

Added `wave51_2_ranked_closure`, containing both the exact finite histogram-conditional hypergeometric law and the stronger zero-radius recursive plane-forest limit. The latter proves probability tending to one for exactly `m−1` singleton components and one component of size `n−m+1`, for every fixed positive `m` and every size sequence tending to infinity through positive-partition-function sizes. This is precisely the source's admissible-size restriction, including possible gaps in weight support.

The wrapper was converted to legacy module style to match the existing development and warm-checked before replay. The final strict 16-module cold replay exited zero with 15 reports using only `propext`, `Classical.choice`, and `Quot.sound`; no external theorem or computation is a premise. See `formalization/WAVE51-2-FOREST-SCOPE.md`.
