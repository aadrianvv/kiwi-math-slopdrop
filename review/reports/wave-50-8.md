---
id: Wave 50.8
rank: 1166
path: results/enumerative-combinatorics/wave-50-8-elizalde-troyka-uniform-cycle-descents/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Elizalde–Troyka JCTA 165 (2019) prove special cases; no later full proof found
replay: formalization/replays/check-wave50-8-cold.sh — strict 31-module cold replay, 88 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The ribbon-character convexity argument with Fomin–Lulov and Rasala proves Elizalde–Troyka Conjecture 5.1 with the stated 1/n+O(n^-2) rate and exact odd-n value; fixes were a Rasala citation that did not contain the needed partition list, Fomin–Lulov's exact form, and exposition.
---

## 1. Statement reviewed

With $\beta_n(I)=\#\{\pi\in S_n:\mathrm{Des}\,\pi=I\}$ and $\beta_n^{\rm cyc}(I)$ the $n$-cycles
among them, $M_n:=\max_{\emptyset\ne I\subsetneq[n-1]}|n\beta_n^{\rm cyc}(I)/\beta_n(I)-1|$
satisfies $1/(n-1)\le M_n$ for all $n\ge3$, $M_n\le 1/n+O(n^{-2})$ for large $n$, and
$M_n=1/(n-1)$ for all sufficiently large odd $n$. In particular $M_n\to0$, which is exactly
Conjecture 5.1 of Elizalde–Troyka (arXiv:1710.05103v3 §5.1; JCTA 165 (2019) 360–391), whose
max is over $\emptyset\subsetneq I\subsetneq[n-1]$ — checked verbatim.

## 2. Proof read

- Ribbon character $\chi_I=\sum_{J\subseteq I}(-1)^{|I|-|J|}\,\mathrm{Ind}_{S_{\alpha(J)}}1$; value at
  1 is $\beta_n(I)$. **OK.**
- $\chi_I(g_d)=(-1)^{|I|-|I/d|}\beta_{n/d}(I/d)$: fixed ordered set partitions are unions of cycles;
  reindex $J\subseteq I\cap d\mathbb Z$. Recomputed by hand and by brute force (n ≤ 9). **OK.**
- ET Thm 3.1(c) ⇒ signed error $=\sum_{1<d|n}\mu(d)\chi_I(g_d)$. Checked against the paper. **OK.**
- Schur positivity, trivial and sign absent for nontrivial I, convex-average reduction. **OK.**
- Fomin–Lulov: the bound is on the number of $d$-rim-hook tableaux; $|\chi^\lambda(g_d)|$ is at most
  that by Murnaghan–Nakayama. File said "theorem on equal-length cycles" without this step; added.
  Stirling step re-derived with explicit $C=e$. **OK** (also asserted numerically for all λ, n ≤ 40).
- $f\ge n-1$ ⇒ $O(n^{-1/4})$ per divisor ⇒ conjecture (needs only $\tau(n)=n^{o(1)}$). **OK.**
- Rasala step: the cited ANT 2015 Lemma 3.1 gives the *values* $d_1..d_7$ only, not which λ attain
  them, so it does not by itself give "only these four rows have degree $o(n^3)$". The needed
  statement is Rasala's Result 3 with partitions (quoted as Tong-Viet arXiv:1103.3939 Lemma 2.1,
  n ≥ 15): $d_1,d_2,d_3$ attained exactly by $(n-1,1),(n-2,2),(n-2,1^2)$ and transposes, $d_4=
  n(n-1)(n-5)/6$. Citation repaired; the mathematics is unchanged. Exponent arithmetic
  $-5/2+5/(2d)\le-5/4$, $\varepsilon=1/8$ ⇒ $O(n^{-9/8})=o(1/n)$. **OK.**
- On-list characters: recomputed $E$ for each. Standard: $E=1$, transpose $E=1$ (the
  $n=2M$, $M$ odd case: $\sum\mu(d)s_d=2\sum_{e|M}\mu(e)=0$). $(n-2,2)$: $|E|/f=1/(n-3)$ (even),
  0 (odd). $\wedge^2V$: $+1$ at $d>2$, $1-n/2$ at $d=2$; $|E|=1$ (odd), $n/2-1$ or (transpose,
  $n/2$ odd) $n/2+1$. All **OK**; I added the explicit list. Max on-list $\le1/n+5/n^2+O(n^{-3})$.
- $I=\{1\}$: $r_{(1,n-1)}=h_1h_{n-1}-h_n=s_{(n-1,1)}$, error exactly $1/(n-1)$. **OK.**

## 3. Edge cases and hypotheses

Small n behave differently: brute force gives $M_6=2/5$ (equal to the normalized error of $(3,1^3)$, the transpose of $(4,1,1)$),
and for $n\in\{6,8,9,10,12,14\}$ some off-list irreducible has normalized error above $1/(n-1)$;
from n = 15 to 40 none does. So the odd-n equality holds for odd 15 ≤ n ≤ 39 (and 3..13 by brute
force/table), consistent with "sufficiently large"; the threshold in the proof is ineffective
(divisor bound). The lower bound holds for all n ≥ 3 (made explicit). No claim for even-n
maximizer — matches the file.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Elizalde–Troyka arXiv:1710.05103v3 (JCTA 165, 2019) Thm 3.1(c), Conj. 5.1, Lemma 5.3, §5.2 | identity; statement | opened and read |
| Fomin–Lulov, Zap. POMI 223 (1995) / J. Math. Sci. 87 (1997) | $f^\lambda_d\le m!d^m(n!)^{-1/d}(f^\lambda)^{1/d}$ | full text not obtainable (Math-Net.ru PDF blocked); statement read in Petri arXiv:1409.5349 Thm 5.7; inequality checked numerically for every λ, n ≤ 40 |
| Rasala, J. Algebra 45 (1977), Result 3 | λ of degree < n(n−1)(n−5)/6, n ≥ 15 | via Tong-Viet arXiv:1103.3939 Lemma 2.1 (opened); ANT 9:3 (2015) Lemma 3.1 opened (values only); numerically: min off-list degree ≥ n(n−1)(n−5)/6 for 13 ≤ n ≤ 40 |
| Gessel–Reutenauer; Schur positivity of ribbons | background of Thm 3.1 / multiplicities | standard |

## 5. Prior work

Queries: web "Elizalde Troyka conjecture cyclic permutations descent set asymptotically 1/n all
descent sets proof", "'Elizalde and Troyka' conjecture proved n-cycles descent set character bound
ribbon"; arXiv `all:"descent set" AND cycles AND asymptotic`; Semantic Scholar citations of
arXiv:1710.05103 (16 works; read the relevant ones: Liu 2508.02432, Gessel–Zhuang 2001.00654,
Omar–Troyka 2407.12719, Elizalde–Roichman 1909.04460). None proves Conjecture 5.1. Classification
NO-EARLIER-MATCH; ingredients credited (ET, Fomin–Lulov, Rasala, Gessel). GitHub comparison not
repeatable from this environment.

## 6. Reproducibility

The proof uses no computation. Added `checks/sanity_cycle_descent.py` (SANITY-ONLY, stdlib):
brute force n ≤ 9 of β, β^cyc and the character identity; Murnaghan–Nakayama for every λ ⊢ n ≤ 40
with exact Fomin–Lulov assertion and on/off-list maxima. Run: `python3 sanity_cycle_descent.py 40`,
85 s, PASS, sha256 7fb48fa5…; `checks/REPLAY.md` added. Status ⬜→⚙️ (sanity check only).

## 7. Changes made

- 4e9bac3 [Wave 50.8] Add precise statement of Conjecture 5.1 and fill expository steps
- cd56cf9 [Wave 50.8] Make the Fomin-Lulov and Rasala citations precise; expand credit section
- ee8f5f2 [Wave 50.8] Add SANITY-ONLY character-sum check and REPLAY.md

## 8. Open gaps and coordinator requests

No open gaps. Shared-file requests:
- `catalog.tsv` row Wave 50.8: `status` → `⚙️`, `has_checks` → `⚙️` (sanity only);
  `credit_and_scope_notes` → `Elizalde–Troyka (arXiv 2017; JCTA 2019) prove the identity and special cases; retained scope is the full conjecture with sharp uniform error. Uses Fomin–Lulov (rim-hook bound) and Rasala's Result 3 (minimal degrees, n ≥ 15). Clarified that the exterior-square standard character is +1 for every cycle length d > 2 here.`
- `RANKING.md` row for Wave 50.8: status column ⬜ → ⚙️.

## Ranked-closure campaign audit (2026-12-25)

Added `wave50_8_ranked_closure`, packaging the uniform limit and the sharp eventual lower/upper error bounds together with the exact value at every sufficiently large odd `n`. The audited `beta`, `betaCycle`, `nontrivialCuts`, and `maximumError` definitions use actual permutation `Nat.card` counts and exact descent sets, so the closure is not merely a character-estimate corollary.

The strict 31-module cold replay exited zero with 88 reports using only `propext`, `Classical.choice`, and `Quot.sound`. The separate published-input character companion is not a premise. See `formalization/WAVE50-8-SCOPE.md`.
