---
id: Wave 1.1
rank: 9
path: results/discrete-geometry-and-tilings/wave-1-1-nill-local-ehrhart-proof/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: PARALLEL-WORK — same theorem in He, Zenodo 10.5281/zenodo.24858577 (created 5 Dec 2026); Nill arXiv:2608.03635 Thms. 1.1–1.2 (ordinary h* for all polytopes; local h* for simplices only)
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Katz–Stapledon 2016; Averkov–Hofscheier–Nill 2023; Nill 2026 Lemmas 2.1–2.2)
summary: Both proofs of Nill's Conjecture 1.3 (local h* of every full-dimensional lattice polytope of large width is real-rooted, with l*/V = A_d/d! + O_d(1/w), sharp) check out; I made the file self-contained and added a sanity check.
---

## 1. Statement reviewed

For each $`d\ge1`$ there is $`C_d`$ such that every full-dimensional lattice polytope
$`P\subset\mathbb R^d`$ of lattice width $`w>C_d`$ has local $`h^*`$-polynomial
$`\ell^*(P;t)=\sum_{k=1}^d\ell^*_kt^k`$ with $`\ell^*_1,\dots,\ell^*_d>0`$, a simple zero at $`0`$
and $`d-1`$ distinct negative zeros; moreover coefficientwise
$`\ell^*(P;t)/V(P)=A_d(t)/d!+O_d(w^{-1})`$ with $`V=d!\,\mathrm{vol}`$, and the exponent $`-1`$ is
sharp.

Source check: I downloaded arXiv:2608.03635 (only v1 exists, 4 Aug 2026). Conjecture 1.3 reads
"Theorem 1.2 also holds for lattice polytopes", and Theorem 1.2 is exactly the displayed
root/positivity statement for simplices of width $`>C^\square_d`$. Nill normalizes by
$`\mathrm{vol}`$ (limit $`A_d(t)`$); the writeup normalizes by $`V=d!\,\mathrm{vol}`$ (limit
$`A_d(t)/d!`$), which is equivalent. The theorem is the conjecture verbatim plus a rate.

## 2. Proof read

The entry contains two proofs; both were read line by line.

**First proof (§§1–3, rate $`w^{-1/2}`$).**
- §1 Subdivision inequality. KS Lemma 7.12(4) expresses $`\ell^*(P)`$ over cells of a regular
  lattice subdivision with nonnegative factors (KS Thms 6.1, 7.17); full-dimensional cells have
  multiplier 1 (I checked this in the proof of KS Cor. 4.6, and added the citation, since the
  original only asserted it). $`\ell^*\le h^*`$ from Lemma 7.3(2) and formula (8). OK.
- §2 AHN Cor. 2.2 (opened): every convex body contains an $`\mathbb R`$-unimodular copy of
  $`\frac{\mathrm{width}}{\mathrm{Flt}(d)d}\Delta_d`$; the simplex $`a\Delta_d`$ contains a cube of side
  $`a/d`$, giving $`L=w/(d^2\mathrm{Flt}(d))`$. OK. Shrinking $`P'=(1-\delta)P+\delta c`$ and the
  Minkowski inclusion: OK. Volume bound $`(1-\delta)^d`$: OK.
- §2 Regular subdivision with heights $`\sum f(x_i)`$, $`f`$ the PL interpolation of $`s^2`$ at
  $`m\mathbb Z`$: the lower-support argument exposes each full mesh cube as a cell. OK. The second
  perturbation by $`-\sum_{i<j}x_ix_j`$ on the vertex set: I checked that the weights
  $`0,\dots,d-1`$ give a lower support touching exactly the staircase simplex (sum of $`k`$
  distinct weights $`\ge\binom k2`$ with equality only for the first $`k`$), and that finitely many
  strict inequalities survive a small perturbation. OK. Each staircase simplex is unimodularly
  $`m\Delta_d`$. OK.
- §3 Box formula for $`\ell^*(m\Delta_d)`$ (KS Ex. 7.4): stars-and-bars count recomputed by hand
  and by machine (see §6); the Eulerian limit with $`O(1/m)`$ error: OK. With $`m\approx\sqrt L`$
  the error terms are $`O(\delta)+O(1/m)=O(w^{-1/2})`$. OK.
- Real roots: $`A_d(t)/t`$ has $`d-1`$ simple negative roots; coefficientwise perturbation keeps
  one sign change in each of $`d-1`$ disjoint intervals (Nill Lemma 2.2 / IVT); degree count gives
  exactly these roots; $`\ell^*_0=0`$ (KS Lemma 7.3(4)) and $`\ell^*_1>0`$ give the simple zero.
  OK; I spelled the degree count out in the file.

**Second proof (§4, sharp rate; formerly only in `supporting/01b`).**
- (1) $`\sum_{F<P}V(F)g([F,P];1)\le C_d\sum_G V(G)`$: the $`\ell^1`$-norm induction on KS Def. 3.7
  (truncation to degrees $`<n/2`$, chain-prefix counting) and the flag-charging argument (charge
  $`V(\sigma_f)`$ to the top facet simplex, multiplicity $`\le(d+1)d!`$, each charge
  $`\le V(\sigma_{d-1})`$ by the integral-height identity). OK.
- §4.2 Maximal-volume inscribed simplex, $`|\lambda_i|\le1`$, $`w\le2(d+1)(h_P(u)-u(c))`$, pyramid
  identity with lattice-normalized heights (valid for nonlattice $`c`$). OK.
- §4.3 $`0\le h^*-\ell^*\le\sum_{F<P}V(F)g([F,P];1)=O_d(V/w)`$ coefficientwise, and
  $`h^*/V=A_d/d!+O_d(1/w)`$ via Nill Lemma 2.1 (Basu–Oertel) applied to $`iP`$, $`1\le i\le d`$,
  plus $`V(P)\ge w/[2(d+1)]`$ for the $`i=0`$ term; the alternating-sum identity
  $`\sum_{i}(-1)^{j-i}\binom{d+1}{j-i}i^d=\langle{d\atop j-1}\rangle`$ checked. OK.
- §4.4 Sharpness via $`m\Delta_d`$: a coordinate facet contributes $`\gtrsim m^{d-1}`$ to
  $`h^*(1)-\ell^*(1)`$, so $`1-\ell^*(1)/V\gtrsim1/m`$. OK (also visible numerically: the scaled error
  stays near 1–2.7, not tending to 0).

Uniformity: every constant ($`\mathrm{Flt}(d)`$, $`N_d`$, $`C_d`$ in (1), the root-stability
radius) depends only on $`d`$; no step uses a property of $`P`$ beyond width and dimension. OK.

## 3. Edge cases and hypotheses

- $`d=1`$: $`\ell^*(P)=(w-1)t`$; the theorem holds for $`w\ge2`$, no negative-root intervals.
- Full-dimensionality is necessary for $`\ell^*_0=0`$ in the stated form and is assumed.
- Lower-dimensional faces in §1 are never identified; only nonnegativity is used. OK.
- The first proof needs $`m>d+1`$ for the box formula and $`\delta<1`$; both hold for large $`w`$.

## 4. Cited results

| Citation | Used for | Verification |
|---|---|---|
| Nill, arXiv:2608.03635v1, Thm 1.2, Conj 1.3 | statement | opened and read |
| Nill, Lemma 2.1 (Basu–Oertel) | lattice points vs volume, §4.3 | opened and read (Nill's statement) |
| Nill, Lemma 2.2 | stability of simple real roots | opened and read |
| Katz–Stapledon arXiv:1411.7736, Def 3.7, formula (8) | toric $`g`$, nonnegativity | opened and read |
| KS Thm 6.1, Thm 7.17, Lemma 7.12(4), Cor 4.6 proof | subdivision formula, multiplier 1 | opened and read |
| KS Def 7.2, Lemma 7.3(2),(3),(4), Ex 7.4 | $`\ell^*`$, face expansion, box formula | opened and read |
| Averkov–Hofscheier–Nill arXiv:1911.03511, Cor 2.2 | simplex inside wide body | opened and read |

## 5. Prior work

Queries (December 2026): arXiv API title/abstract searches for "lattice width" AND real-rooted;
"local h*" AND width; "box polynomial" AND width; author Nill AND "large width"; web search for
"Nill Conjecture 1.3 local h* polynomial large width". Only Nill's own note (Aug 2026) appeared;
no later proof or counterexample. Classification `NO-EARLIER-MATCH`: the conjecture was open at
posting; the simplex case (Nill Thm 1.2) and the ordinary-$`h^*`$ case (Thm 1.1) are credited in the
new "Prior work and what is new" section.

## 6. Reproducibility

The proof uses no computation. I added `checks/sanity_local_hstar.py` (`SANITY-ONLY`, stdlib +
sympy) computing $`\ell^*`$ from the face-sum definition for $`m\Delta_d`$ and $`m[0,1]^d`$, $`d\le6`$,
$`m\le80`$. Result: box formula = definition; $`m\cdot`$error bounded (max 2.68 for simplices, 1.0
for cubes, $`m\ge10`$); positive and real-rooted for all $`m\ge d+1`$ (simplex) and $`m\ge2`$
(cube) up to 80. Command `python3 checks/sanity_local_hstar.py`, 2.3 s, output hash in
`checks/REPLAY.md`. Status ⬜→⚙️.

## 7. Changes made

- `5b3759b` [Wave 1.1] Add statement, sharp-rate proof and prior-work section
- `10fdafc` [Wave 1.1] Correct scope line
- `7664ae3` [Wave 1.1] Add sanity-only local h* check and replay instructions
- (this commit) [Wave 1.1] Add first-read review report (also adds the campaign header line)

No mathematical repairs; additions are exposition (Statement, KS Cor. 4.6 citation, explicit
root count, §4 copied from `supporting/01b` with light editing).

## 8. Open gaps and coordinator requests

No open gaps. Shared-file requests:

- `catalog.tsv`, Wave 1.1, `credit_and_scope_notes` → `Nill (2026) Thms. 1.1–1.2 prove the ordinary-h* case for all lattice polytopes and the local case for simplices, and pose Conj. 1.3; retained scope is the proof of Conj. 1.3 for all lattice polytopes, with a sharp uniform coefficientwise rate O_d(1/w).`
- `catalog.tsv`, Wave 1.1: `status` ⬜ → ⚙️, `has_checks` — → ⚙️.
- `catalog.tsv` `scope_summary`: replace "Yes in the draft:" by "Yes:" (optional).
- `RANKING.md` row 9: status ⬜ → ⚙️.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.24858577 (record created 5 December 2026, 09:51 UTC, before this
repository's first commit), Theorems 1–2, states Nill's Conjecture 1.3 for all full-dimensional lattice
polytopes with the same $O_d(1/w)$ coefficientwise rate, proved as in the entry's second proof (§4:
toric contributions charged to facet volumes, facet volume $O_d(V/w)$). The sharpness of the exponent
and the subdivision-based proof of §§1–3 are not in the record. The verdict is unchanged; the prior-work
class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.

## Addendum (25 December 2026): complete Lean ranked closure

`KiwiLean.Wave1_1.wave1_1_ranked_closure` now packages all three ranked obligations: the explicit coefficientwise inverse-width rate, positivity and the complete actual root-multiset statement for arbitrary full-dimensional lattice polytopes, and scaled-simplex sharpness. The formal ambient dimension convention and the ordinary-versus-factorial volume normalizations were audited against the manuscript; they cover every positive dimension and differ only by the stated factorial scaling.

The strict source-hashed 141-module cold replay passed with warnings as errors and `--error=hasSorry`. All 213 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, and the scan found no `sorry`, `admit`, `native_decide`, or custom axioms. See `formalization/WAVE1-1-SCOPE.md` and `formalization/replays/check-wave1-1-cold.sh`.
