---
id: P3b
rank: 27
path: projects/sarkozy-sos-problem-7-1/01-ordered-total-zero.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — ordered-count analogue of Hegarty 2008 Thm 2.1(ii) (class counts) for zero-total lists, same greedy method
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: 04-ordered-divisibility.md (necessity of C_0) inside the group; 05-signed-families.md (P3d) cites 01 for its C_0 = 1 family
summary: The existence criterion, the every-target realization of large multiples of M and the sharp large-constant divisor C_0 were checked line by line and by computation (gcd of pure increments = C_0 on all 105 small lists; finite runs of both schedules); only expository additions were made.
---

## 1. Statement reviewed

Notation: $`k_1,\dots,k_\ell`$ nonzero integers with $`\sum k_i=0`$ (indexed); $`A\subseteq\mathbb Z_{>0}`$ infinite; $`R_A(n)`$ = number of ordered $`\ell`$-tuples from $`A`$ with $`\sum k_ix_i=n`$, $`n>0`$; $`m_a`$ = multiplicity of value $`a`$; $`M=\prod m_a!`$; $`C_0=\prod_pp^{\min_{p\nmid a}v_p(m_a)}`$.

**(A)** Some $`A`$ has $`R_A(n)`$ equal to a finite positive constant for all large $`n`$ iff (i) $`\gcd(k_i)=1`$ and (ii) no nonempty proper sublist sums to $`0`$.
**(B)** Under (i)–(ii), every sufficiently large multiple $`c`$ of $`M`$ admits $`A`$ with $`R_A(n)=c`$ for **every** $`n\ge1`$.
**(C)** Under (i)–(ii), a sufficiently large $`c`$ is attainable iff $`C_0\mid c`$. Small multiples are undecided.

**04 (necessity, any list with a positive coefficient).** If $`R_A`$ is eventually a finite positive constant $`c`$, then the gcd of the coefficients is $`1`$; no nonempty zero-sum sublist leaves a positive coefficient outside it; and $`C_0\mid c`$. The prime-by-prime orbit divisibility holds for every $`A`$ at every $`n`$ with $`p\nmid n`$ and $`R_A(n)<\infty`$.

## 2. Proof read

- Necessity (01, 04 (1)–(2)): OK. The complement of a proper zero-sum sublist is zero-sum, nonempty and has a positive entry; letting that slot go to infinity while the zero-sum slots share a common value gives infinite counts.
- 04 (3) orbit argument: OK. A pair $`(k,u)`$ with $`p\nmid k`$ and $`p\nmid m_{k,u}`$ exists because $`p\nmid n`$; peeling identity recomputed.
- Grouping/types and the formula $`R_A(n)=\sum_q\sum_{h\mid n}\mu(q,h)H_A(q,n/h)`$: OK. I checked that a configuration is a value-to-label map and $`\mu`$ counts maps from slots to labelled positions. $`\mu(q_*,1)=M`$ and $`\mu(q_*,h>1)=0`$ hold (only the singleton partition has $`\ell`$ groups), also checked by computer.
- Controlled extension lemma: OK. A generic $`v\in\ker q`$ exists because $`\mathbf 1\in\ker q`$. Fresh proper-slot vectors have nonzero sum, hence are not proportional to $`q`$, hence have nonzero slope. An all-fresh vector proportional to $`q`$ is $`\lambda q`$ with $`\lambda\in\mathbb Z`$, and a positive output gives exactly the prescribed configuration. Distinctness holds, with the case $`e_i-e_j\propto q`$ handled.
- Bounds $`B_s`$, $`D=JKB_{\ell-1}`$: OK. Thanks to the cutoff, each signed subform target gets contributions from one stage only, and patterns number at most $`(\ell+1)^\ell`$.
- Schedule for (B): OK. Each primitive target receives incidental configurations from at most one extension. Counts at targets at most $`n`$ are frozen. $`L_n\le TW`$, $`M\mid L_n`$, and the final fill is an integer at least $`D`$.
- Sharp divisor (C): pure-profile facts (full absolute weight, hence $`h=1`$) OK; $`p^{E_p}\mid\mu(s)`$ by the orbit argument applied to a finite set isolating one configuration, OK. I re-derived the reverse divisibility. The Frobenius congruence $`L_a^{p^e}\equiv L_{pa}^{p^{e-1}}\pmod{p^e}`$ holds. The terminal profile is a pure primitive profile. The latter case is divisible by $`p^{v+1}`$ via the binomial peeling. In the former case the residual count is a $`p`$-unit; the text's phrase "each gets one slot" needs the largest-magnitude induction, which I wrote out as an expansion. Valuation exactly $`E_p`$: OK. The $`C_0`$-schedule bound and the semigroup fill: OK.

## 3. Edge cases and hypotheses

- $`\ell=2`$: $`(1,-1)`$, $`M=C_0=1`$, classical; consistent.
- $`(1,1,-2)`$: $`M=C_0=2`$. $`(1,1,1,-3)`$: $`M=6`$, $`C_0=3`$; the $`C_0`$ schedule realized the odd constant $`33`$ on $`n\le6`$ in a finite run. $`(-3,-1,2,2)`$: $`M=2`$, $`C_0=1`$; $`c=7`$ realized on $`n\le6`$.
- Target $`0`$ is excluded (infinite diagonal count), and the file now says so. Translation invariance holds for zero-total lists.
- Part 1 of the check: for all 105 admissible lists of length at most 5 with $`|k_i|\le6`$, the gcd of the primitive pure increments equals $`C_0`$.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Sárközy–Sós 1997, Problem 7.1 | question | opened (PDF p. 17) |
| Hegarty 2008 (arXiv 0712.4399), Thm 2.1(ii), Rem. 2.2, Thm 3.4 | comparison/credit | opened and read (statements and equivalence definition (2.3)) |
| Táfula 2026, Monatsh. Math. (arXiv 2607.20753) | comparison (distinct coordinates) | abstract read, DOI checked via Crossref |
| Rué–Spiegel 2020 §1 (parity for $`a+a'`$) | credit for 04 (3) | opened |
| Rué 2013 Thm 1 | distinction | opened |

## 5. Prior work

Queries: the arXiv API searches and zbMATH queries listed in the P3a report, plus `abs:"zero-sum" AND abs:"representation" AND abs:"linear form"` (no hits beyond Táfula). I located no ordered exact-constant existence theorem for zero-total lists of length at least 3. Hegarty counts equivalence classes; for zero-total lists a class of type $`(q,h)`$ contains $`\mu(q,h)`$ ordered tuples, so his theorem gives no constant. His Thm 3.4 excludes partition-irregular lists. Táfula 2026 treats distinct coordinates and density bounds. The extension method is Hegarty/Nathanson-style greedy construction. Classification: **NEW-EXTENSION** (beyond $`(1,-1)`$, which is classical). The divisor $`C_0`$ in 04 generalizes the classical parity observation; no earlier general statement found.

## 6. Reproducibility

The proofs use no computation. Added `checks/p3b_zero_total_check.py` (SANITY-ONLY, stdlib, seeded) and `checks/REPLAY-P3b.md`. Ran: ALL PASS, about 1.4 CPU-minutes (2–5 min wall on the shared machine), stdout sha256 `306747c18b7166bad82ec542a688ae9bc39844912690602a2e17a8f89b32f051`. The schedule runs use small constants instead of the proof's $`T,c`$ (which are astronomically large). The runs would abort, not silently pass, if an old count exceeded its target. The final verification is a brute-force count on the final finite set.

## 7. Changes made

- f48412e [P3b] Add independent sanity checks and replay instructions
- 6d00e72 [P3b] Make the zero-total and divisor files self-contained

## 8. Open gaps and coordinator requests

None. The README table entry and the catalog P3 scope remain accurate. Cross-entry note: `05-signed-families.md` (P3d) uses the $`C_0=1`$ case and cites this file; it is unaffected.
