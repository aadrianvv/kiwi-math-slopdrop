---
id: Wave 41.1
rank: 113
path: self-posed/wave-41-1-bounded-degree-adjacency-joint-law/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — leading order e^{-1-2E/n} is a standard Poisson limit (cf. Sheehan–Wright 1977 for cycles); Diaconis–Evans–Graham 2014 treat G=P_n exactly; the 1/n correction with label term was not found
replay: NONE-NEEDED
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The first-order joint signed Poisson expansion for fixed points and G-adjacencies (bounded degree, E≥cn) is correct — all four first-order cluster terms and the signed summation were recomputed, and two independent numerical checks (A288208, d=1; a C=0 graph by exact DP to n=20) match; prior-work and reproducibility sections added, the unbundled checks flagged.
---

## 1. Statement reviewed

$G_n$ simple on labels $1..n$, max degree $\le\Delta$, $E=|E(G_n)|\ge cn$; $P=\sum_v\binom{\deg v}2$,
$C=|E(G_n)\cap E(P_n)|$. For uniform $\pi\in S_n$, with $X$ = fixed points and $Y$ = consecutive
positions holding a $G$-edge, $\Pr(X=Y=0)=e^{-1-2E/n}[1+(2E^2/n-2E-2P-C)/n^2+O(n^{-2})]$, the
constant depending on $c,\Delta$ only; also the bivariate PGF to $O(n^{-2})$ uniformly on compacts.
Corollary for the $d$-th power of the path: $e^{-1-2d}[1-(d^2-d+1)/n+O(n^{-2})]$. Self-posed;
the $d=1$ case is OEIS A288208 (fixed-point-free, no originally adjacent pair adjacent). The
file correctly disclaims any answer to a recurrence request.

## 2. Correctness

Targeted read. Recomputed in full:
- $t=v=0$: $\binom{n-2s}{r}(n-2s-r)!=(n-2s)!/r!$; $(n-2s)!/n!=n^{-2s}(1+s(2s-1)/n)$; position
  matchings $\binom{n-s}{s}\approx\frac{n^s}{s!}(1-\frac{3s^2-s}{2n})$ minus $2rs/n$ for removed
  sites; value matchings $\frac{E^s}{s!}(1-\frac{s(s-1)}{2E}-\frac{Ps(s-1)}{E^2})$. Product gives
  exactly $\frac{s(s-1)}{2n}-\frac{2rs}{n}-\frac{s(s-1)}{2E}-\frac{Ps(s-1)}{E^2}$ as stated.
- $t=1$: $P\binom{E}{s-2}/\binom Es$ times orientation ratio $1/2$ → $Ps(s-1)/(2E^2)$. ✓.
- $u=v=1$: $s\cdot2\cdot r/n$ with two adjacency directions → $+2rs/n$ (cancels the $-2rs/n$). ✓
- $u=2$: $C\cdot(s/E)\cdot(r(r-1)/n^2)\cdot(n/2)$ → $sr(r-1)C/(2nE)$; both fixed consecutive
  labels are automatically adjacent. ✓
- Signed summation: $\sum(-1)^{r+s}\frac{\lambda^s}{r!s!}s(s-1)=\lambda^2e^{-1-\lambda}$,
  $\sum(-1)^{r+s}\frac{\lambda^s}{r!s!}s\,r(r-1)=-\lambda e^{-1-\lambda}$ → correction
  $\frac{2E^2}{n^2}(\frac1n-\frac1E-\frac P{E^2})-\frac C{n^2}$ ✓; PGF version likewise ✓.
- $d$-power corollary: $E=dn-\binom{d+1}2$, $P=d(2d-1)n+O(1)$, $C=n-1$ give
  $(-2d^2-1)/n$ in the bracket and $+d(d+1)/n$ from the exponential: $-(d^2-d+1)/n$ ✓.
Read for coherence only: the bound on $t+v\ge2$ clusters ($O((C_1m^3/n)^{t+v})$), the
"exceptional $S$" estimate and the global exponential-moment envelope $E\binom Ys\le(3e\Delta)^s/s!$;
they are sketched but plausible and standard. Numerical checks (§6) test the final formula in
two cases with different $C$, so confidence in the stated constants is good; `medium` reflects
the sketched error bounds.

## 3. Edge cases and hypotheses

$E\ge cn$ is needed so that $1/E=O(1/n)$; the $C$ term is absolute (no linearity of $C$ needed),
as the file notes. $\Delta$ fixed is used for all collision counts.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| OEIS A288208 | $d=1$ data | opened; b-file to $n=30$ used |
| Diaconis–Evans–Graham, Adv. Appl. Math. 61 (2014) 102–124 (tech report 822) | context | landing page + Crossref |
| Du–Ji, FCNT 2 (2026) 75–79 (aimsciences link) | context | landing page opened; exact identities only |
| Claesson, ALCO 5(6) (2022) 1257 | context | landing page opened |
| Sheehan–Wright, Glasgow Math. J. 18 (1977) 35–37 (added) | leading order for cycles | landing page only (statement image not accessible; theorem as summarized by search: $H\sim e^{-2q/n}(n-1)!/2$ for $\beta=o(n)$) |

## 5. Prior work

Queries: web "number of Hamiltonian paths in complement of bounded degree graph asymptotic
exp(-2E/n) correction term permutations forbidden adjacencies" (→ Sheehan–Wright); arXiv
`abs:successions AND abs:"fixed points" AND abs:permutations` (DEG refinements 2404.00607,
2402.02743; nothing asymptotic), `abs:"Hamiltonian cycles" AND abs:complement AND abs:"bounded
degree" AND abs:asymptotic` (0), `abs:permutations AND abs:adjacencies AND abs:Poisson`,
`abs:"unseparated pairs"`; Zenodo `"fixed points" AND successions` (→ He, Zenodo 25065871,
10 Dec 2026: exact factorial sum for A288208, no asymptotics), `Hertzsprung`, `"forbidden
adjacencies"`. No second-order expansion with label-overlap term found. NO-EARLIER-MATCH; the
leading-order and exact-case literature is now credited.

## 6. Reproducibility

Nothing bundled; the proof is analytic. The file's prose describes two checks (subset DP to
$n=18$ for $d=1,2,3$; mixed-moment check for orders 4–9) that are not bundled — now stated
explicitly. Campaign checks (scratch, not bundled): (a) A288208 b-file: $n(e^3a(n)/n!-1)$ =
−1.198, −1.121, −1.086, −1.067, −1.055 at $n$=10..30 → −1 ✓. (b) $G$ with edges $\{i,i+2\}$
($C=0$, predicted −2 relative to $e^{-1-2E/n}$): C++ bitmask DP $n\le20$ (~2 min), values
−1.589, −1.640, −1.680 at $n$=16, 18, 20; Richardson in $1/n$: −2.04, −2.03 ✓. Both results
written into the file.

## 7. Changes made

- 69be9d7 [Wave 41.1] Add prior-work and reproducibility sections; mark the unbundled checks

## 8. Open gaps and coordinator requests

No mathematical gap. `review/ARCHIVE-REQUESTS.md` (unbundled replays): Wave 41.1 — the subset-DP
script ($d=1,2,3$, $n\le18$) and the one-succession mixed-moment script (orders 4–9) described
in the proof are not bundled. Catalog credit line fine; optionally append "Leading order is a
standard Poisson limit (cf. Sheehan–Wright 1977; Diaconis–Evans–Graham 2014 for G=P_n)." Rank
113 is reasonable for a technical self-posed refinement.
