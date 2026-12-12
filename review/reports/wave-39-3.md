---
id: Wave 39.3
rank: 266
path: self-posed/wave-39-3-ribbon-transition-integral-powers/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — P11869 dimension and the rational Jordan form are R. Blanco Gómez, Zenodo 23173123 (created 2026-10-05); integral similarity is McNinch arXiv:math/0207001 Prop. 16/Thm 17; blocks are Wilson (1990); the all-powers integral formula is a short consequence
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The integral diagonal form of (C_n(R,H) − I)^d is correct (exact Smith invariants agree for m ≤ 7, all d), but it is a short combination of McNinch's formal-group conjugacy, Wilson's diagonal form and the ribbon expansion, and the base question (Campbell's OEIS conjecture, TheoremDB P11869) was already solved with the full Jordan form by Blanco Gómez in October 2026.
---

## 1. Statement reviewed

$`C=C_n(R,H)`$ (ribbon to complete homogeneous, $`2^m\times2^m`$, $`m=n-1`$). For $`0\le d\le m`$,
$`T=\lfloor(m-d)/2\rfloor`$: $`(C-I)^d`$ has an integral diagonal form with nonzero entries
$`d!\binom{j+d}{d}`$, $`j=0..T`$, multiplicities $`2\binom{m}{T-j}`$ ($`m-d`$ odd) or $`\binom{m+1}{T-j}`$
($`m-d`$ even); zero for $`d>m`$. Source: TheoremDB P11869 asks only $`\dim\ker(C-I)=\binom{n-1}{\lfloor(n-1)/2\rfloor}`$
(the page lists no source; it is J. M. Campbell's 2018 conjecture in the OEIS A001405 comments).
The entry explicitly does not claim the dimension and presents the integral all-powers formula
as an explicit corollary; header and scope line agree. No Lean badge.

## 2. Correctness

Read in full. Ribbon expansion $`R_I=\sum_{J\succeq I}(-1)^{\ell(I)-\ell(J)}H_J`$ ✓; $`D\mu D`$ with
$`D=\mathrm{diag}((-1)^{|S|})`$ is the zeta matrix, complementation fixes the orientation, so
$`C-I`$ is signed-permutation similar to $`Z-I`$ and so are all powers ✓. Substitution
$`x_i\mapsto x_i\prod_{j<i}(1+x_j)`$: well defined ($`y_i^2=0`$), triangular hence unimodular,
$`\sum y_i=\prod(1+x_i)-1`$ ✓. $`u^d`$ on degree $`r`$ is $`d!\,W_{r,r+d}^{\top}`$ ✓; complement to
$`t=\min(r,m-r-d)`$ ✓; Wilson's theorem (entries $`\binom{t+d-i}{d}`$, multiplicity
$`\binom mi-\binom m{i-1}`$, $`t\le m-t-d`$) ✓; telescoping in both parities recomputed ✓;
Smith invariants from a diagonal form by per-prime sorting ✓.
Independent check (scratch): built $`C_n(R,H)`$ from compositions and the ribbon expansion,
computed the exact Smith invariants of $`(C-I)^d`$ by integer elimination (validated against
sympy on one case) for $`m\le7`$, all $`0\le d\le m+1`$: all agree with the formula.

## 3. Edge cases and hypotheses

$`m=0`$ ($`C=[1]`$), $`d=0`$ (identity, multiplicities sum to $`2^m`$), $`d>m`$ (zero) ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| GKLLRT, arXiv:hep-th/9407124 | ribbon expansion | standard; recomputed |
| Wilson, Europ. J. Combin. 11 (1990) 609–615 | diagonal form of $`W_{t,k}`$ | Crossref metadata (DOI resolves to this paper); statement as standard |
| McNinch, *Adjoint Jordan blocks*, arXiv:math/0207001 (catalog cited "2004 Prop. 16 / Thm. 17") | (credit) same substitution argument | PDF opened, §4.1 read: Prop. 16 (automorphism $`Y_i\mapsto Y_i(\xi_i+f_i)`$), Thm 17 ($`\phi\otimes1+1\otimes\psi\simeq F(\phi\otimes1,1\otimes\psi)`$). The "2004" date could not be tied to a publication; cited by arXiv id. |
| Blanco Gómez, Zenodo 23173123 (added) | — (P11869 and rational Jordan form) | record description read; PDF not opened |
| OEIS A001405 (added) | origin of the conjecture | entry read (Campbell comment, 30 Mar 2018) |

## 5. Prior work

arXiv: `abs:"transition matrix" AND abs:ribbon AND abs:noncommutative` (0), `abs:"noncommutative
symmetric functions" AND abs:"eigenspace"` (0), `abs:"ribbon basis" AND abs:"kernel"` (1,
unrelated), `abs:"Smith normal form" AND abs:"Boolean lattice"` (0), `abs:"differential poset" AND
abs:"Smith normal form"` (3; Young's lattice and differential posets, not the Boolean zeta powers),
`au:McNinch` (16). OEIS: ribbon/noncommutative searches → A001405 comment. Zenodo: `ribbon AND
noncommutative AND transition` (4: Blanco Gómez 23173123), `"ribbon basis"` (1, same),
`P11869` (0), `"Boolean" AND "Smith normal form"` (8, unrelated: sandpile groups, Boolean
tensor contractions). MO/MSE search (none). One web search.
Findings: Blanco Gómez (5 Oct 2026, before 2 Dec) proves P11869 and gives the rational Jordan
form. The integral formula for all powers is not stated anywhere found, but it is a short
consequence of McNinch's conjugacy (over Z) and Wilson's theorem, as the entry's header already
said. Classification NEW-EXTENSION (extends the characteristic-zero Jordan form to integral
diagonal forms of all powers); every ingredient is known.

## 6. Reproducibility

`python3 checks/ribbon_transition_powers.py` → exit 0, 0.3 s, "140 independent direct
prime-power diagonal checks passed" (baseline identical). Code read: tests $`(Z-I)^d`$ (Boolean
zeta, not $`C`$) modulo small prime powers, so it checks the Wilson/telescoping part and not the
reduction $`C\leadsto Z`$; my exact-SNF scratch check covers $`C`$ itself. SANITY-ONLY. Added credits
and a Reproducibility section to the proof file.

## 7. Changes made

- 71ea6de [Wave 39.3] Credit Blanco Gómez and McNinch precisely; add replay notes

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "[Demoted before release: explicit corollary] P11869 (Campbell's OEIS A001405 conjecture) and the rational Jordan form: R. Blanco Gómez, Zenodo 10.5281/zenodo.23173123 (5 Oct 2026). Integral similarity: McNinch, Adjoint Jordan blocks, arXiv math/0207001, Prop. 16 / Thm 17; blocks: Wilson (1990). Retained only as an explicit closed-form corollary (integral diagonal forms of all powers)."
- `RANKING.md` blurb: "Explicit integral diagonal forms of all powers of the ribbon-to-homogeneous transition minus identity, a short corollary of McNinch's conjugacy and Wilson's diagonal form; the kernel dimension (P11869) was proved earlier by Blanco Gómez (Oct 2026)."
- Rank 266 (last place) is appropriate; could be removed from the ranked list.
