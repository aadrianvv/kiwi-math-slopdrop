---
id: Wave 19.1
rank: 32
path: results/discrete-geometry-and-tilings/wave-19-1-product-simplex-exact-triangulation-denominator/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — Stapledon arXiv:2311.17273 Thm 1.5/Cor 1.6/Ex 3.11; Elia–Kim–Supina Ann. Comb. 2024 Thm 1.2 (N=1 cube, different question)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Stapledon 2023 Thm 1.5, Cor 1.6, Lemma 3.2, Def 2.24)
summary: For H of order m acting regularly on both factors of Δ_H×Δ_H, an (H×H)-invariant triangulation in the 1/N lattice exists iff m|N (regular when it exists), refuting the first clause of Stapledon's Q3.10; the abelian companion (effectiveness at the exponent) is also correct.
---

## 1. Statement reviewed

Let $`H`$ be a finite group of order $`m`$, $`\Delta_H\subset\mathbb R^H`$ with the regular
permutation action, $`P=\Delta_H\times\Delta_H`$ with the affine lattice of integer points with
coordinate sums 1, and $`G=H\times H`$ acting factorwise. Then a $`G`$-invariant triangulation of
$`P`$ with vertices in $`\frac1N M`$ exists iff $`m\mid N`$, and then a regular one exists. For
$`H=(\mathbb Z/p)^r`$, $`r\ge2`$, $`N=\exp(G)=p`$ this answers the first clause of Stapledon's
Question 3.10 (arXiv:2311.17273v3, p. 23) negatively. Companion proposition: for abelian
$`H_1,H_2`$ and $`\exp(H_1\times H_2)\mid N`$, $`h^*_N(P,\rho;t)`$ is effective — so the second clause
of Q3.10 holds for this family, and (2) ⇏ (1) in Stapledon's Corollary 1.6 at the exponent.

I checked the wording of Q3.10 in the downloaded v3: it asks both "exists a $`G`$-invariant
regular triangulation with vertices in $`\frac1N M`$" and "is $`h^*_N`$ effective" when
$`\exp(G)\mid N`$. The entry answers only the first clause (negatively), as now stated in its
Scope line.

## 2. Proof read

- **Necessity.** $`(b,b)`$ lies in the relative interior of a unique simplex $`\sigma`$, which is
  therefore $`G`$-invariant; each vertex orbit averages to $`(b,b)`$ (I added the one-line
  justification: orbit average = group average, and the regular action averages every point of
  $`\Delta_H`$ to $`b`$); two different orbits would give two barycentric representations, so
  there is one orbit $`(H x)\times(H y)`$; if both factors have $`\ge2`$ elements,
  $`(x,y)+(x',y')=(x',y)+(x,y')`$ is an affine dependence; so one factor is $`H`$-fixed, i.e. equals
  $`b`$ with coordinates $`1/m`$. Works for irregular triangulations too. OK.
- **Sufficiency.** Faces are $`\Delta_A\times\Delta_B`$; the setwise stabiliser of $`A`$ in $`H`$
  acts freely on $`A`$ (left multiplication), so orbits have equal size $`s\mid m`$ and
  $`s\mid |A|`$; weights $`1+\frac{N-|A|}{s}`$ on one orbit, 1 elsewhere, are integers when $`m\mid N`$
  and stabiliser-invariant. Equivariant choice on face orbits: OK. Derived subdivision is an
  invariant triangulation; regularity via successive stellar refinements in decreasing
  dimension (Stapledon Lemma 3.2 style perturbations), with commuting refinements within a
  dimension. OK.
- **Companion.** Fourier diagonalisation; $`V`$ has weights $`(\chi,1)`$, $`(1,\psi)`$ nontrivial and
  one trivial, $`\dim V=m_1+m_2-1=\dim R`$. Stratum argument: on the stratum with supports
  $`I,J`$, the monomials $`x_{\chi_0}^Ny_{\psi_0}^N`$, $`x_{\chi_0}^{N-1}x_\chi y_{\psi_0}^N`$,
  $`x_{\chi_0}^Ny_{\psi_0}^{N-1}y_\psi`$ have weights trivial, $`(\chi/\chi_0,1)`$, $`(1,\psi/\psi_0)`$
  (using $`\chi_0^N=1`$, i.e. $`\exp\mid N`$), all distinct, giving $`|I|+|J|-1`$ independent
  conditions against a stratum of dimension $`|I|+|J|-2`$. Generic choice is an hsop; Cohen–Macaulay
  ⇒ regular sequence; Hilbert series of the quotient is $`\det(1-s^NV)\mathrm{Ehr}(P,\rho;s)`$,
  matching Stapledon Def. 2.24. OK.

## 3. Edge cases and hypotheses

- $`m=1`$: trivial ($`P`$ a point). $`m=2`$: $`\exp=m`$, no gap; consistent with Thm 1.5.
- Nonabelian $`H`$: the Theorem holds for any $`H`$ (only regularity of the action is used);
  the companion is stated only for abelian groups and does not claim more.
- Smallest counterexample: $`H=(\mathbb Z/2)^2`$, $`\dim P=6`$, $`N=2`$. Matches the text.

## 4. Cited results

| Citation | Used for | Verification |
|---|---|---|
| Stapledon arXiv:2311.17273v3, Q3.10 | the question | opened and read |
| Stapledon Thm 1.5, Cor 1.6, Remark 3.9, Ex 3.11 | context / credit | opened and read |
| Stapledon Lemma 3.2 | stellar refinements stay regular | opened and read |
| Stapledon Def 2.24 | $`h^*_N`$ | opened and read |
| Elia–Kim–Supina arXiv:2205.05900 (Ann. Comb. 2024), Thm 1.2 | prior N=1 counterexample (credit) | opened and read |
| Clarke arXiv:2610.17988 | effectiveness counterexamples, order-2 groups | abstract only |

## 5. Prior work

Queries: arXiv API title/abstract searches for "invariant triangulation", "effectiveness
conjecture" + equivariant Ehrhart, author Stapledon + equivariant; web searches for "Stapledon
Question 3.10" and "equivariant Ehrhart invariant triangulation exponent". Closest: Stapledon's
own Ex. 3.11 (positive case), Elia–Kim–Supina Thm 1.2 (integral triangulations of the cube; a
different question), Clarke (Oct 2026; order-two groups where $`\exp=|G|`$). The catalog's "cf.
Haase et al. Oct 2026" could not be located; the only October 2026 paper found on this topic is
Clarke's single-author arXiv:2610.17988. The original entry also attributed "Techniques in
Equivariant Ehrhart Theory" to "Clarke et al."; corrected to Elia–Kim–Supina. Classification
`NO-EARLIER-MATCH`.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave19_1Closure.lean` packages the complete denominator membership iff, least denominator in ordinary and regular modes, and unbounded exponent-gap statement. `formalization/replays/check-wave19-1.sh` now rebuilds all eight local modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 21 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE19-1-SCOPE.md`.

Proof is computation-free. Bundled `checks/replay_regular_simplex_product.py` re-run from the
clean worktree: stdout sha256 `2c6ed123…5e0`, identical to the recorded value, <0.5 s. I added
`checks/independent_abelian_effectiveness.py` (stdlib; independent code path, cyclic and
noncyclic abelian groups including unequal factors, with three negative controls where
$`\exp(G)\nmid N`$, which correctly fail) and `checks/REPLAY.md` with commands and hashes. Coverage
note: both scripts test only the companion proposition and the face weights; the main theorem's
necessity is a pure argument. Character multiplicities in the added script are floats asserted
within $`10^{-9}`$ of integers before signs are read. Status already ⚙️.

## 7. Changes made

- `e785c58` [Wave 19.1] Correct scope line and prior-work credit
- `17b6530` [Wave 19.1] Add precise statement, source question and setup
- `ba57a0e` [Wave 19.1] Add replay instructions and an independent abelian-group check
- (this commit) [Wave 19.1] Add first-read review report (adds the campaign header line)

## 8. Open gaps and coordinator requests

No open gaps. Shared-file requests:

- `catalog.tsv`, Wave 19.1, `credit_and_scope_notes` → `Scope is the first clause of Q3.10 (invariant triangulation with vertices in the 1/exp(G) lattice), answered negatively; the second clause (effectiveness of h*_N at the exponent) is not refuted and is proved for this family when H is abelian. Builds on Stapledon Thm 1.5, Cor 1.6, Def 2.24; the N=1 cube counterexample is Santos–Stapledon via Elia–Kim–Supina (Ann. Comb. 2024).`
  (Drops the inaccurate "half-lattice" wording and the unlocatable "cf. Haase et al. Oct 2026".)
- `has_checks` already ⚙️; `RANKING.md` row 32 blurb is accurate; no change.
