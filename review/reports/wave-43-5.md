---
id: Wave 43.5
rank: 149
path: partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/PROOF.md
date: 2026-12-11
verdict: SCOPE-CHANGED
correctness_basis: targeted read
scope_change: the catalog/ranking clause "linear-density log-count within O_epsilon(n) of the universal upper bound" is not proved anywhere in the entry and is dropped; the file's theorem (k <= n/100 expansion and fixed-k 1/n term) is unchanged and verified
prior_work: NO-EARLIER-MATCH — pairs: Moon 1964 (Poisson(2) overlap, A291952); no asymptotic for k >= 3 found
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The change-of-measure proof of log(T_k(n)/n^{k(n-2)}) = -k(k-1) - k(k-1)(2k-1)/(3n) + O(k^2/n + k^4/n^2) for k <= n/100, and of the fixed-k 1/n term -k(k-1)(8k-7)/(12n), is correct; the ranked description also claims a linear-density result that the entry does not contain, so that clause should be removed; Moon citation fixed.
---

## 1. Statement reviewed

$T_k(n)$ = number of ordered $k$-tuples of pairwise edge-disjoint spanning trees on $[n]$,
$p_{n,k}=T_k(n)/n^{k(n-2)}$. (i) Uniformly for $1\le k\le n/100$, $\log p_{n,k}=-k(k-1)-
k(k-1)(2k-1)/(3n)+O(k^2/n+k^4/n^2)$. (ii) For fixed $k$, $\log p_{n,k}=-k(k-1)-
k(k-1)(8k-7)/(12n)+O_k(\log^2n/n^2)$.

Source: MO 280443 (G. Kalai, 5 Sep 2017; fetched via the Stack Exchange API: 0 answers; comments
by McKay (Moon's book/paper), Alekseyev (A291952), Bogdanov (Nash-Williams)). Q1 asks for
$T_k(n)$; trees span $[n]$ (Kalai: $T_1(n)=n^{n-2}$). The entry gives asymptotics, not an
enumeration, and says so ("Partial Theorem"). Scope issue: `catalog.tsv`, `RANKING.md`,
`partials/README.md` add "linear-density log-count within $O_\varepsilon(n)$ of the universal
upper bound". The file contains no such statement (checked all versions back to the initial
release), and the file's error term at $k=n/100$ is $\Theta(n^2)$, not $O(n)$. That clause is
unsupported; removal requested (section 8). A sentence saying nothing is proved for linear $k$
was added to the file.

## 2. Correctness

Read in full; this is the analytic core, checked line by line:
- $a(H)=\tau(K_n-H)/n^{n-2}=\prod_{j\ge2}(1-\lambda_j(H)/n)$ (complement Laplacian $nI-L_H$ on
  $\mathbf 1^\perp$); factors in $[0,1]$; AM–GM with $\mathrm{tr}L_H=2i(n-1)$ gives the upper
  bound; its expansion gives $-2\sum i-(2/n)\sum i^2+O(k^2/n+k^4/n^2)$ for $2k/n\le1/50$.
- Change of measure: sequential law (uniform tree of the unused graph) has density
  $\prod_i a(H_i)$ relative to the independent law on disjoint tapes; restricting to Good gives
  the lower bound. Correct.
- Degree control: before stopping $\|L_H\|\le2D$, $L_G\ge(n-2D)I$ on $\mathbf1^\perp$;
  $\mathbb E(z^{C_v}\mid H)=\det(I+(z-1)L_G^{-1/2}S_vL_G^{-1/2})$ with spectrum in $[0,1]$, so
  $C_v$ is a Bernoulli sum with mean $\le2(n-1)/(n-2D)\le c$; $\mathbb E e^{C_v}\le e^{c(e-1)}$;
  second-moment recursion $\mathbb ED_{i+1}^2\le\mathbb ED_i^2+2c\,\mathbb ED_i+c+c^2$ gives
  $c^2i^2+ci$. Union bound: $n\exp(-D+6.88k)\le n^{-4}$ for $D\ge12k+5\log n$, $c\le4$
  ($D<n/4$ for $k\le n/100$, large $n$). Correct.
- Quadratic term: $\log(1-u)\ge-u-u^2/(2(1-u_0))$ on $[0,u_0]$; $\mathrm{tr}L_H^2=\sum\deg^2+2m$
  ($H$ simple); Jensen on the conditional law given Good; expansion with $c=2+O(D/n)$ gives
  $-2\sum i-(2/n)\sum i^2+O(k^2/n+k^3D/n^2+n^{-4})$; the split $k<\log n$ / $k\ge\log n$
  absorbs $k^3\log n/n^2$. Correct.
- Fixed $k$: $\mathrm{tr}S_v=2d$, $\mathrm{tr}S_v^2=d^2+3d$ (star spectrum $0,1^{d-1},d+1$);
  $S_v/n\le S_v^{1/2}L_G^{-1}S_v^{1/2}\le S_v/(n-2D)$ gives mean $2+O(D/n)$, $\sum\mu^2=1+O(D/n)$,
  $\mathbb EC_v^2=5$ (consistent with $1+\mathrm{Poisson}(1)$ degrees); $\mathbb ED_i^2=4i^2+i$;
  $\mathbb E\,\mathrm{tr}L^2=n(4i^2+3i)$; $1/n$ coefficient $\sum_{i<k}(i/2-2i^2)=
  -k(k-1)(8k-7)/12$ recomputed; cubic remainder $O_k(D^2/n^2)$; bad histories $\le n^{-4}$
  since $\prod a\le1$. Correct.
No error found. The main term $e^{-k(k-1)}$ and the $k=2$ value $-3/(2n)$ agree with the exact
pair counts (replay below).

## 3. Edge cases and hypotheses

$k=1$: both sides 0. $k=2$ checked numerically against Moon's exact counts up to $n=256$. The
uniform theorem needs $n$ large enough that $D<n/4$; the fixed-$k$ statement is not uniform in
$k$ (stated). Nothing for $k>n/100$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Moon, Mathematika 11 (1964) 95–98, DOI 10.1112/S0025579300004290 (link fixed) | pair counts (context, check) | reference confirmed via OEIS A291952 and Bóna–Burghart–Wagner; paper not opened. Original link was a journal listing page: `https://www.cambridge.org/core/journals/mathematika/listing?pageNum=90` |
| OEIS A291952 | pair counts | opened (JSON): data and Moon formula match the script |
| Bóna–Burghart–Wagner arXiv:2501.18570 (added) | Poisson(2) overlap of two trees | opened (PDF): abstract, intro, k-tree intersection remark |
| Burton–Pemantle, Ann. Probab. 21 (1993) (added) | Bernoulli-sum structure | standard; not opened |
| Matrix-tree theorem (weighted) | throughout | standard |

## 5. Prior work

Queries: arXiv API `abs:"spanning trees" AND abs:disjoint AND abs:random AND abs:labelled`,
`abs:"spanning trees" AND abs:disjoint AND abs:"complete graph" AND abs:asymptotic`,
`abs:"spanning trees" AND abs:"common edges"` (11; relevant: 2501.18570), plus hyphenated
variants (0 hits); Zenodo API `"280443"`, `"edge-disjoint" AND "spanning trees" AND random`,
`"edge-disjoint trees"`, `"Cayley trees" AND disjoint`, `"disjoint spanning trees"` (5, all
structural packing notes), `"spanning trees" AND disjoint AND "complete graph" AND asymptotic`,
`Kalai AND trees AND disjoint` — nothing relevant; MO answers/comments read; OEIS A291952 (no
k ≥ 3 sequence linked); web search for k-tuples of edge-disjoint spanning trees asymptotics
(only packing/intersecting-family papers, e.g. arXiv:2502.08128). No asymptotic for $k\ge3$
found. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

Both scripts run with no arguments (matches `replay-baseline.tsv`): `replay-disjoint-cayley-
small.py` exit 0, 0.44 s; `replay-disjoint-cayley-dense.py` exit 0, 0.55 s, outputs as listed
in the new Reproducibility section. Code read: Prüfer enumeration with a uniqueness assert,
exact integer Bareiss determinants, exact forest inclusion–exclusion asserting A291952 values;
they test the classical ingredients and the $k=2$ instance of (ii). SANITY-ONLY.

## 7. Changes made

- 0cab61c [Wave 43.5] Fix Moon citation, add prior-work and replay sections, bound the scope

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` scope column, `RANKING.md` blurb and `partials/README.md` row: replace with
  "MathOverflow 280443 Q1: uniform asymptotic for ordered k-tuples of edge-disjoint Cayley trees
  for k ≤ n/100, with cubic correction −k(k−1)(2k−1)/(3n), and the full 1/n term for fixed k.
  Exact enumeration, linear densities and the other five questions remain open."
- `catalog.tsv` credit column: "Pairs: Moon 1964 (Poisson(2) overlap; A291952)."
- Rank 149 is reasonable for a sound partial asymptotic.
