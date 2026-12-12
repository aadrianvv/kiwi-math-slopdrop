---
id: Wave 32.5
rank: 194
path: results/enumerative-combinatorics/wave-32-5-alpha-comb-two-level-321-asymptotic/PROOF.md
date: 2026-12-12
verdict: SCOPE-CHANGED
correctness_basis: targeted read
scope_change: retained theorem is the asymptotic constant, a_s ~ binom(3s,s)/8 for 321-avoiding extensions of the alpha comb K_{s,2}; the growth rate 27/4 is credited to He, Zenodo 24700781
prior_work: NEW-EXTENSION — growth constant 27/4 at t=2 is Thm 3 of Z. He, Zenodo 10.5281/zenodo.24700781 (created 1 Dec 2026); entry adds the constant 1/8
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The asymptotic a_s ~ binom(3s,s)/8 is correct (both survival probabilities and the generating identities recomputed); the growth rate 27/4, i.e. the answer to Defant's question at t=2, is Theorem 3 of a Zenodo record of 1 Dec 2026, so the entry is narrowed to the constant.
---

## 1. Statement reviewed

$a_s=A_{321}(K^\alpha_{s,2})$ (OEIS A234282): 321-avoiding linear extensions of the comb with spine $1<\dots<s$ and teeth $a<a+s$. Claim: $a_s\sim\frac18\binom{3s}{s}\sim\frac{\sqrt3}{16\sqrt{\pi s}}(27/4)^s$. Source: Defant, arXiv:1608.03951, §4 ("it would be interesting to find the true value of the growth rate $\lim\sqrt[s]{A_{321}(K^\alpha_{s,t})}$"; Theorem 3.4 bounds, $3+2\sqrt2\le\cdot\le27/4$ at $t=2$), opened. The entry answers the $t=2$ case and refines it to a constant. The growth rate alone is Theorem 3 of He, Zenodo 24700781 (record created 2026-12-01 00:56:38 UTC; the listed record 24700783 is about $\beta$ combs and does not overlap); see `review/notes/zenodo-compare-pre-dec2.md` §5. Statement section, scope note, credit line and new title added.

## 2. Correctness

Read in full and recomputed: Vandermonde normalization $\sum_k\binom sk\binom{2s}k=\binom{3s}s$ and the mode $k/s\to2/3$; the reformulation of (1) as two one-sided constraints on partial sums of i.i.d. $X-1$ (front) and $X$ (back, after the reversal $i'_\ell=2s+1-i_{k-\ell+1}$, $j'_\ell=s+1-j_{k-\ell+1}$, which turns $i_\ell-j_\ell\le s-1$ into $i'_\ell-j'_\ell\ge1$); the law $P(X=x)=\frac27(2/3)^x$, $P(X=-x)=\frac27(1/3)^x$ and $\mathbb E\tau^X=\frac{2/9}{(1-2\tau/3)(1-1/(3\tau))}$; the roots $5/6$ (for $X-1$: $6\tau^2-11\tau+5=0$) and $1/2$ (for $X$: $2\tau^2-3\tau+1=0$); the ruin formula $\tau^r(\tau-v)/(1-v)$ from the stopped martingale with geometric overshoot (the negative tails of both $X$ and $X-1$ are geometric on all crossing values, so memorylessness applies for every reserve $r\ge0$); survival $1/4$ and $\sum_{j\ge1}\frac27(2/3)^j(1-\frac14 2^{1-j})=\frac27(2-\frac14)=\frac12$; Stirling $\binom{3s}s\sim\sqrt{3/(4\pi s)}(27/4)^s$. Read for coherence: the local Bernoulli limits at both ends, the hypergeometric order-statistic deviation bound (margin $1.5\ell$ vs $\ell$ for the lower constraint, symmetric for the upper), the uniform tail $O(e^{-cL})$, and the averaging over the concentrating $k$. No error found.

## 3. Edge cases and hypotheses

$k=s$ contributes 0 (needs $i_s\ge2s>2s-1$). The argument is asymptotic only; no finite-$s$ claim is made. Numerically $a_s/\binom{3s}s=0.1234$ at $s=150$, with error about $c/s$ (extrapolation 0.1249).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Defant, arXiv:1608.03951, Thm 3.3, Thm 3.4, §4 | width-two bijection; bounds; the question | opened (PDF) |
| OEIS A234282 | terms 1–13 | opened (JSON, revision 21, Nov 2025) |
| He, Zenodo 10.5281/zenodo.24700781 (added) | — (prior statement of the growth rate) | opened record JSON and PDF; Thms 2–3, §§1, 5–6 read |
| He, Zenodo 10.5281/zenodo.24700783 (added, as non-overlap) | — | opened record and PDF; type-β only |

## 5. Prior work

Queries. Local file of He's Zenodo titles/abstracts: `comb` + `321|linear extension` → 24700781 (alpha), 24700783 (beta), others unrelated; `Defant` (23 hits, none other on combs); `234282` → 0. Zenodo API (newest, 25): `comb AND "321-avoiding" AND "linear extensions"` → 24700783, 24700781; `A234282` → 0; `"alpha comb" OR "α comb" OR "type-alpha comb"` → 24700781; `1608.03951` → 0; `comb AND 321 AND asymptotic` → 2 unrelated; `Yakoubov` → 1 unrelated. arXiv API: `abs:comb AND abs:"linear extensions" AND abs:321` → 0; `abs:"comb poset"` → Defant 2016, arXiv:2611.11259 (support enumerators, unrelated), 2011 Tamari paper; `all:"321-avoiding linear extensions"` → 0. OEIS A234282 still lists only Defant's bounds. GitHub not reachable from this environment.

Classification NEW-EXTENSION: the growth rate is in a record created before 2 December 2026; the constant $1/8$ is not there and is not a corollary of its trimmed-subset bound.

## 6. Reproducibility

`python3 results/enumerative-combinatorics/wave-32-5-alpha-comb-two-level-321-asymptotic/checks/alpha_comb_321_asymptotic.py` → exit 0, 0.7 s (baseline 2.0 s), last line `s= 150 … 0.1234167750233033` as in the baseline. Code read: prefix-sum recursion over constraint (1) by rank, asserts the 13 published values (agree with OEIS), checks the two endpoint constants in exact rationals. SANITY-ONLY. Replay section added.

## 7. Changes made

- 988a8b5 [Wave 32.5] Rescope to the constant 1/8; credit Zenodo 24700781
- db2a33d [campaign] Compare Wave 32.5 with Zenodo 24700783

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` title: `The asymptotic constant 1/8 for 321-avoiding two-level alpha-comb extensions`.
- `catalog.tsv` scope_summary: `Asymptotic equivalent for 321-avoiding linear extensions of the tooth-length-2 alpha comb (OEIS A234282): a_s ~ binom(3s,s)/8 ~ sqrt(3)/(16 sqrt(pi s)) (27/4)^s, the constant is the product of two boundary-survival probabilities 1/4 and 1/2. The growth constant 27/4 alone is in He, Zenodo 10.5281/zenodo.24700781 (1 Dec 2026).`
- `catalog.tsv` credit_and_scope_notes: `Uses Defant (2016) Thm 3.3 (width-two bijection) and Thm 3.4 (growth bounds). The growth constant 27/4 at tooth length 2 is Theorem 3 of He, Zenodo 10.5281/zenodo.24700781 (created 1 Dec 2026), which also counts all alpha combs by flagged determinants; the beta-comb growth is in He, Zenodo 10.5281/zenodo.24700783. Specific here: the asymptotic constant 1/8, a_s ~ binom(3s,s)/8.`
- `RANKING.md` blurb: `321-avoiding extensions of the two-level alpha comb: a_s ~ binom(3s,s)/8 (the growth rate 27/4 is in He, Zenodo 24700781, 1 Dec 2026).`
- Rank 194: move down moderately (about 30 places); the source question at t=2 is answered in an earlier record, the constant is a genuine refinement.
- `review/ZENODO-OVERLAPS.md`: point Wave 32.5 to 24700781 (not only 24700783).
