---
id: P3d
rank: 74
path: projects/sarkozy-sos-problem-7-1/05-signed-families.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — ordered-count extension of Hegarty 2008 Thm 2.1(ii)/Rem. 2.2/Thm 3.4 (class counts), same greedy method
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: P3b (01-ordered-total-zero.md for the zero-total case; 04-ordered-divisibility.md for C_0); external: none beyond Hegarty-style greedy construction
summary: The safe-block construction and the three applications are correct; the three "separate" families are nested (distinct coefficients and gcd(P,N)=1 both imply C_0=1), so the note proves one theorem, every large constant for admissible mixed-sign lists with C_0=1, which is now stated with credit to Hegarty's class-count theorems.
---

## 1. Statement reviewed

The group consists of the single note `05-signed-families.md` (README register row "Mixed-sign existence for distinct weights, coprime sign totals, or $`C_0=1`$"; the zero-total half of that row is P3b).

Notation: indexed list $`(k_1,\dots,k_r)`$ of nonzero integers of both signs; $`A\subseteq\mathbb Z_{>0}`$ infinite; $`R_A(n)`$ = number of ordered $`r`$-tuples from $`A`$ with $`\sum k_ia_i=n`$; $`P,N`$ the positive and negative magnitude totals; $`m_k`$ multiplicities, $`M=\prod m_k!`$, $`C_0`$ as in 04. *Admissible*: gcd one and no nonempty zero-sum sublist leaving a positive coefficient outside it (both necessary, 04).

**Theorem.** For an admissible mixed-sign list, there is $`A`$ with $`R_A(n)=c`$ for **every** $`n\ge1`$ (some finite positive $`c`$) if (1) the coefficients are pairwise distinct, or (2) $`\gcd(P,N)=1`$, or (3) $`C_0=1`$. In case (3) with $`P\ne N`$ every sufficiently large integer $`c`$ occurs.

**Nesting (new remark in the note).** (1) ⇒ $`M=1`$ ⇒ $`C_0=1`$. If $`p\mid C_0`$ then every $`p`$-unit coefficient value has $`p\mid m_k`$, so $`p\mid P`$ and $`p\mid N`$; hence (2) ⇒ $`C_0=1`$. The note is therefore one theorem: *admissible mixed-sign with $`C_0=1`$ ⇒ every sufficiently large $`c`$ is attainable on all of $`\mathbb Z_{>0}`$* (zero-total case via P3b). With the necessity $`C_0\mid c`$ (04) this is sharp for large constants when $`C_0=1`$. Lists with $`C_0>1`$ and nonzero total (e.g. $`(1,1,-4)`$, $`(2,2,-3,-3)`$) are not covered. Nothing was false in the statement, so the verdict is not SCOPE-CHANGED, but the README/RANKING description "separate exact sufficient conditions" overstates the breadth (section 8).

Relation to the source: Sárközy–Sós Problem 7.1 allows integer coefficients and asks for which lists an eventually constant count exists. The note answers that question (existence, plus all large constants) for the stated subfamily of mixed-sign lists.

## 2. Correctness

Read in full (the note is short; everything is load-bearing):

- *Essential tuples*: every full tuple with a positive output is essential, by admissibility. OK.
- *Block*: integer point on $`s\cdot u=n`$ exists by primitivity; a strictly positive integer kernel direction exists because $`s`$ has both signs; the generic direction avoids the finitely many hyperplanes $`v^\perp\cap\ker s`$ for fresh net vectors $`v\not\propto s`$. Distinctness of fresh coordinates: $`e_i-e_j\propto s`$ would force $`s=\pm(1,-1)`$, total zero, excluded. OK.
- *Proportional fresh vectors*: $`v=\lambda s`$, $`\lambda\in\mathbb Z`$ by primitivity, $`|\lambda|\le1`$ by $`\sum|v_j|\le P+N=\sum|s_j|`$; equality needs all slots on fresh values with no cancellation, and $`P-N\ne0`$ gives $`\lambda=1`$. So the intended tuples are exactly the $`\mu(s)`$ same-sign allocations, and no mixed allocation can produce the vector $`s`$ (I note this resolves the only ambiguity in the definition of $`\mu(s)`$; machine-checked on 1010 lists). OK.
- *Uniform bounds* $`B_j=(r+1)^jB_{j-1}`$: patterns $`\le(t+1)^j`$; the old part of an essential tuple is an essential tuple of the old-slot subform (net coefficients at old values unchanged); for fixed pattern and output the old output is determined; new outputs of each subform avoid its old outputs, so every output of a subform is fed by one stage only. OK.
- *Scheduling*: each unprocessed positive target receives incidental full tuples from at most one block (later blocks avoid old positive full outputs and processed targets), so its count is $`\le B_r`$ and divisible by $`D`$ by hypothesis; the semigroup fill (numerical-semigroup argument, correct as written) reaches $`c`$. Counts are final in the union. OK.
- *Situation 1*: singleton profile, $`\mu=1`$, primitive. OK.
- *Situation 2*: every profile has gcd dividing $`P`$ and $`N`$, hence primitive; tuples grouped by values and per-value signed subtotals form classes of size exactly $`\mu(s)`$. OK.
- *Situation 3*: the merging procedure terminates, keeps a $`p`$-unit coefficient (its multiplicity is reduced by multiples of $`p`$), and the terminal list is primitive (each terminal entry is $`p^e`$ times an original coefficient and every original value occurs this way). Frobenius $`L_k^p\equiv L_{pk}\pmod p`$ in $`\mathbb F_p[X_j^{\pm1}]`$ gives $`\mu(s)\equiv`$ the coefficient in the terminal product, which is a product of factorials of multiplicities $`<p`$. OK.

Recomputed: the nesting argument; $`C_0`$, $`D`$ and the claims above on 1010 lists (section 6). Nothing needed repair.

## 3. Edge cases and hypotheses

- $`P=N`$ is delegated to 01 (P3b), correctly: a proper zero-sum sublist of a zero-total list has a zero-total complement containing a positive coefficient.
- $`r=2`$: $`(a,-b)`$ coprime, $`a\ne b`$, falls under situation 1; consistent with P3c.
- Profiles always have $`t\ge2`$ labels of both signs.
- The note gives no information on small constants (e.g. $`c=1`$ for distinct coefficients with equal subset sums, which Hegarty Rem. 2.2 excludes in $`\mathbb Z`$).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Sárközy–Sós 1997, Problem 7.1, p. 145 | the question | link as in P3a/P3b reports, not re-opened |
| 01-ordered-total-zero.md, 04-ordered-divisibility.md (P3b) | zero-total existence; $`C_0`$ | verified by P3b; read for the statements used |
| Hegarty 2008, arXiv 0712.4399, Thm 2.1(ii), Rem. 2.2, Thm 3.4 | credit (added) | PDF opened; statements and the class definition (1.6) read |

## 5. Prior work

Queries (2026-12-11). arXiv full-text search sorted by announcement date: `"representation function" "linear form"`, `"representation functions" "linear forms"`, `"Sarkozy" "Sos" representation`, `"linear form" "negative coefficients" representation`, `asymptotic bases linear forms`, `Sidon linear forms`, `"unique representation" "linear form"`, `"eventually constant" "representation function"`, `"constant representation function"`. arXiv author listings, newest first: Csaba Sándor, Sándor Z. Kiss, Christian Táfula (the Oct–Dec 2026 items are 2610.40489 on difference functions $`b-a`$ under density constraints, 2611.26555 multiplicative Sidon bases, 2611.20799/2611.20783 Erdős' last equation; none concerns linear-form representation constants; abstracts read). Zenodo API (title and full-text): `Sárközy`, `Sarkozy "linear forms"`, `"representation function" "linear form"`, `"representation function(s)"`, `"linear forms" AND representation`, `"eventually constant"`, `"Left to Solve"`, `"Evidence Press" additive`, `"ordered representations" "linear form"`: no matching release (closest: unrelated Erdős–Sárközy items). Web search (extended): mixed-sign coefficients + Sárközy–Sós; Kiss–Sándor Oct–Dec 2026. GitHub was not reachable from this environment and was not searched.

Closest works: Hegarty 2008 (class counts; Thm 2.1(ii) one class per integer in a half-line for primitive mixed-sign forms; Rem. 2.2 ordered constant 1 iff distinct subset sums; Thm 3.4 arbitrary class counts on $`\mathbb Z`$ for forms with no zero-sum subset); Nathanson 2007 (binary); Táfula 2026 (2607.20753, zero-sum forms with distinct coordinates; 2609.11848, bounded positive bases); Kiss–Sándor 2025 (positive forms, count 1). None controls ordered counts with unequal class sizes. Classification **NEW-EXTENSION**: Hegarty's method with ordered-class bookkeeping; the new points are the profile increments, the Frobenius gcd argument and the resulting sharpness for $`C_0=1`$. The family structure is narrower than advertised (one family, not three).

## 6. Reproducibility

The proof uses no computation; no script was bundled for it before. Added `checks/p3d_signed_families_check.py` (SANITY-ONLY, stdlib) and `checks/REPLAY-P3d.md`. Ran from the worktree: `python3 checks/p3d_signed_families_check.py` → `ALL PASS`, exit 0, 0.5 s, stdout sha256 `d59f294f…`. On all 1010 admissible nonzero-total lists checked, the gcd of primitive increments equals $`C_0`$ (881 with $`C_0=1`$). The root scripts do not concern P3d.

## 7. Changes made

- `43f5167` [P3d] Add sanity replay for profile increments of mixed-sign lists
- `92aaa74` [P3d] Add statement, nesting remark and prior-work credit
- (this report) [P3d] Add review report

## 8. Open gaps and coordinator requests

No open gaps. **Dependency for P3c discharged:** P3c uses the safe-block construction of this note (`#a-safe-block-construction`), which is verified here.

Requests (shared files):
- `RANKING.md` rank 74 blurb: replace "Separate exact sufficient conditions for distinct weights, coprime sign totals and the stated divisor-one regime; no general mixed-sign classification." with "For admissible mixed-sign lists with divisor $`C_0=1`$ (which includes distinct coefficients and coprime sign totals), every sufficiently large constant is attainable; ordered-count extension of Hegarty's class-count theorems. No general mixed-sign classification."
- Project `README.md` table row: replace "Mixed-sign existence for distinct weights, coprime sign totals, or $`C_0=1`$" with "Mixed-sign existence and all large constants when $`C_0=1`$ (includes distinct weights and coprime sign totals)".
- Project `PRIORITY.md` row "Mixed-sign criteria in arbitrary arity (distinct coefficients, coprime sign totals, C₀ = 1, …)": append "The first two families are special cases of C₀ = 1."
- Rank: plausible; if anything slightly high, since the result is one family obtained by the standard greedy method.
