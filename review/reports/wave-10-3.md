---
id: Wave 10.3
rank: 1111
path: results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NEW-EXTENSION — extends Sun–Yang–Zeng arXiv:2608.06391 (uniform entries) and upgrades Hunter–Kwan–Sauermann arXiv:2603.15856 Thm 1.4 (bounds) to the exact limit
replay: formalization/replays/check-wave10-3-cold.sh — strict 22-module cold replay, 98 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Sun–Yang–Zeng Lemmas 2.1, 3.1 reproved inline)
summary: The proof that per(A_n) is asymptotically uniform on F_p for independent atom-capped entries (hence the Barbados 0/1 mod-3 question) is correct; exposition and credit (HKS Thm 1.4) were added.
---

## 1. Statement reviewed

Fix an odd prime $`p`$ and $`\eta\in(0,1)`$. For each $`n`$ let $`A_n=(\xi_{ij})`$ be an $`n\times n`$
random matrix over $`\mathbb F_p`$ with independent entries (laws may differ entry to entry)
such that every atom of every entry has probability at most $`\eta`$. Then
$`\sup\max_x|\Pr(\mathrm{per}A_n=x)-1/p|\to0`$ as $`n\to\infty`$, the supremum over all such
entry laws. With $`p=3`$ and entries uniform on $`\{0,1\}`$ this answers Thomassé's
Barbados 2017 problem 4 ("the number of perfect matchings is 0 mod 3 with probability 1/3
asymptotically"; source page opened, item 4 quoted verbatim in the proof file). Not
claimed: a rate (supporting file), uniformity in $`p`$, prime powers with non-uniform
entries, Esperet's regular model.

## 2. Proof read

Notation: $`R_n=\mathbb F_p[x]/(x_i^2)`$, $`\gamma_{n,k}`$ = sup probability that a product of
$`n-k`$ independent allowed forms in $`n`$ variables vanishes.

- Encoding $`L_1\cdots L_n=\mathrm{per}(A)x_{[n]}`$: OK (only injective choices survive).
- $`s=\dim U\ge k+1`$: OK. For $`j\notin S`$, $`[x_{S\cup j}](x_{j'}G)=[x_S]G\,\delta_{jj'}`$ for
  $`j'\notin S`$, so the $`(k+1)\times(k+1)`$ block is diagonal and nonzero. Checked by hand and
  by the bundled script ($`n\le4`$).
- Quadratic functional $`f(u)=[x_{S\cup\{a,b\}}](u^2G)`$: well defined on $`U`$
  ($`(u+w)^2G=u^2G`$ when $`wG=0`$), vanishes at each $`v_i`$ ($`x_i^2=0`$), equals $`2[x_S]G\ne0`$ at
  $`v_a+v_b`$ ($`p`$ odd). OK; needs $`k\ge1`$ for $`a\ne b\notin S`$, as stated.
- Estimate (1), case $`G=0`$: trivial. Case $`s>\frac12\log_pn`$: pick $`s`$ indices whose $`v_i`$
  form a basis (the $`v_i`$ span $`U`$), condition on the rest: at most one admissible tuple,
  probability $`\le\eta^s\le n^{-\log_p(1/\eta)/2}`$. OK.
- Low-rank case: at most $`p^s\le\sqrt n`$ distinct $`v_i`$; rare coordinates $`\le K\sqrt n`$,
  $`K=\lceil(\log n)^2\rceil`$. Near-uniformity of the frequent sum on $`W`$: each basis value
  is carried by $`\ge K`$ independent coordinates; one-coordinate TV $`\le(p-1)\rho^K/2`$
  (recomputed via Fourier inversion), product over $`r\le s`$ coordinates, additional
  independent shifts in $`W`$ do not increase TV. $`\rho<1`$ by compactness plus injectivity of
  nontrivial characters of $`\mathbb F_p`$ (recomputed; this is where primality is used). OK.
- Case A ($`f|_W\ne0`$): Schwartz–Zippel gives $`\le2p^{r-1}`$ zeros; Cauchy–Schwarz
  $`n^2D\ge(u_nn)^2/m`$; bound $`p^{-r}+o(1)\le(2/p)u_n^{-2}D+o(1)`$. Recomputed: OK.
- Case B ($`f|_W=0`$): $`W\ne U`$ because $`f\ne0`$ on $`U`$; some rare $`v_i\notin W`$; probability
  $`\le\eta(p^{-r}+o(1))`$ and $`D\ge u_n^2/p^r`$. OK.
- Conclusion of (1) with $`\max(2/p,\eta)<a<1`$: OK; all errors depend only on $`(p,\eta,n)`$,
  not on $`k`$ or the laws. Written out in the file.
- Collision identity $`\mathrm{Ann}(x_i-x_j)=(x_i+x_j)R_n`$: recomputed by the four-part
  decomposition (also Sun–Yang–Zeng Lemma 3.1); the quotient is $`R_{n-1}`$; the new
  coefficient $`\xi_i-\xi_j`$ has atoms $`\le\eta`$ (convolution bound, added to the file).
  $`\mathbb ED\le1/n+\frac{n-1}n\gamma_{n-1,k}`$: OK.
- Recurrence (2) and the limsup argument: $`L_k\le aL_k+(1-a)L_{k+1}`$ gives $`L_k\le L_{k+m}`$,
  and the geometric bound $`\gamma_{n,k}\le\eta^{k+1}/(1-\eta)`$ (first failure at stage $`m`$
  has conditional probability $`\le\eta^{n-m}`$ since the rank is $`\ge n-m`$) forces $`L_k=0`$.
  Checked; the edge case $`n-k=1`$ ($`G=1`$) and $`\gamma_{n,n}=0`$ are consistent.
- Section 3: $`\mathbb ED(G)\le1/n+\gamma_{n-1,1}\to0`$ for $`G`$ = product of $`n-2`$ rows; $D\ge
  p^{-s}$`; bilinear form rank `$=s$` by nondegeneracy of the degree-`$(1,n-1)$ top pairing
  (also checked by the script); entropy count needs $`\delta\le1/2`$ (added). Final Fourier
  step and the order of limits ($`n`$, then $`s_0`$, then $`M`$) written out in the file. OK.

No mathematical error found. Supporting rate sketch (power saving) checked at sketch level
only: path-weight identity $`\mathbb E\eta^X=\beta^T`$, error accumulation $`T\cdot O(n^{-\delta})`$,
and the finish look right; it is not claimed by the entry and is labelled as a sketch.

## 3. Edge cases and hypotheses

- $`p=2`$ excluded (needed for $`f(v_a+v_b)=2[x_S]G\ne0`$ and truly false: per = det).
- Prime $`p`$ needed for $`\rho<1`$ (for $`\mathbb F_q`$, $`q=p^e`$, entries supported on a
  subfield coset have $`|\mathbb E\chi|=1`$ for some $`\chi`$).
- $`\eta<1`$ fixed; the $`o(1)`$ depends on $`(p,\eta)`$; inhomogeneous laws handled since
  $`\gamma`$ is a supremum over laws.
- Small $`n`$: exact law for 0/1 matrices, $`n\le4`$: $`P(0)=0.5,0.5625,0.5547,0.5238`$; Monte
  Carlo $`n=14`$: $`(0.329,0.336,0.335)`$. Sparse Bernoulli(0.2) is far from uniform at $`n=14`$
  (empty rows), consistent with an asymptotic statement.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Barbados 2017 open-problem list, item 4 (Thomassé) | the question | page opened; text quoted |
| Sun–Yang–Zeng arXiv:2608.06391v2, Lemmas 2.1, 2.4, 3.1, 3.2, Prop 4.1, Thm 1.2 | encoding, collision identity, recurrence (all reproved inline) | PDF opened and read (Sections 1–4) |
| Hunter–Kwan–Sauermann arXiv:2603.15856, Thm 1.3, Thm 1.4, Lemma 3.7, Cor 2.4 | prior bounds; same averaging mechanism | PDF opened, Sections 1 and 3 read |
| Ghasemi–Gross–Kopparty arXiv:2512.03221 / APPROX-RANDOM 2025 | uniform-model conjecture (context) | via the reference lists of both papers; not opened |
| Esperet arXiv:2205.14904v2, Conjecture 4 | different (regular) model | PDF opened |
| Kopparty, Oberwolfach Rep. 1/2017 Problem 9 | context | not opened (cited from HKS/SYZ) |
| Lyapkov–Sevast'yanov 1996; Vinh 2012 | other regimes | from SYZ's discussion; not opened |
| Schwartz–Zippel; Cauchy–Schwarz; binomial entropy bound | standard | standard |

## 5. Prior work

Queries: arXiv API `all:permanent AND all:random AND all:"finite field"`,
`abs:permanent AND abs:"perfect matchings" AND abs:modulo`,
`abs:permanent AND abs:random AND abs:uniform AND abs:modulo`, `all:Thomasse AND all:permanent`,
`abs:permanent AND abs:Bernoulli AND abs:prime`, recent `abs:permanent AND abs:random`
(sorted by date to Dec 2026), `abs:permanent AND abs:"finite field"`, `ti:permanent`
(latest), author listings Sauermann / Zeng / Kopparty; web searches "number of perfect
matchings random bipartite graph modulo 3 uniform", "permanent random Bernoulli matrix
modulo p equidistribution 2026". arXiv v2 of 2608.06391 checked (AI-use declaration only).
Closest: Sun–Yang–Zeng (uniform entries, all odd prime powers, rate) and HKS Thm 1.4
(i.i.d. general entries, only $`1/p\pm C/p^3`$; their remark says the general-distribution
limit is not reached). No work found giving the limit for 0/1 entries or for atom-capped
entries. The entry did not cite HKS Thm 1.4 and its supporting note wrongly said HKS
"likewise use uniform whole-field entries"; corrected. Classification NEW-EXTENSION: the
statement for uniform entries is Sun–Yang–Zeng's; the atom-capped/Bernoulli extension
and the Barbados answer are what is added. github.com comparison of public AI-proof
repositories was not attempted.

## 6. Reproducibility

The proof uses no computation (SANITY-ONLY). Bundled `replay_random_permanent_lemmas.py`:
read; it exhaustively tests the algebraic lemmas for $`n\le4`$, $`p\in\{3,5\}`$ (skipping
degrees with $`>10^4`$ coefficient vectors); ran from the clean worktree, output matches,
<1 s. Added `sanity_permanent_distribution.py` (independent Ryser mod $`p`$, checked against
brute force on 200 random matrices; exact $`n\le4`$; seeded Monte Carlo), ~90 s; and
`checks/REPLAY.md` with verbatim output.

## 7. Changes made

- 0f9c6a4 [Wave 10.3] Add precise statement, notation and missing proof details
- 5abf3f4 [Wave 10.3] Credit Hunter-Kwan-Sauermann Thm 1.4 and add prior-work section
- ff12c68 [Wave 10.3] Add replay instructions and an independent sanity check

## 8. Open gaps and coordinator requests

No open gaps. Requested shared-file edits (credit only):

- `catalog.tsv`, Wave 10.3, `credit_and_scope_notes` → "Credit arXiv:2608.06391 (Sun–Yang–Zeng, Jul 2026) for field-uniform equidistribution over odd prime powers via the same square-zero algebra, and arXiv:2603.15856 (Hunter–Kwan–Sauermann, Thm 1.4) for bounds 1/p ± C/p³ with i.i.d. non-constant entries over F_p. Retained novelty: exact limit 1/p for independent atom-capped entries over F_p (p odd prime), answering Barbados 2017 problem 4."
- `RANKING.md` row 1 blurb: append "Prior bounds 1/p ± C/p³ for i.i.d. entries: Hunter–Kwan–Sauermann (2026); uniform-entry case: Sun–Yang–Zeng (2026)."

## Ranked-closure campaign audit (2026-12-25)

Added `wave10_3_ranked_closure`, packaging the general fixed-odd-prime uniform law for actual mathlib permanents under every independent atom-capped entry law together with the literal uniform-`0/1` modulo-three workshop model. The explicit product-law semantics and all weight axioms are checked locally.

The strict 22-module cold replay exited zero with 98 reports using only `propext`, `Classical.choice`, and `Quot.sound`. External scripts remain sanity-only. See `formalization/WAVE10-3-SCOPE.md`.
