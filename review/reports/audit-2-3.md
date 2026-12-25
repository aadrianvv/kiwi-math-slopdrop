---
id: Audit 2.3
rank: 1633
path: results/discrete-geometry-and-tilings/audit-2-3-sextic-minimum-monomial-covers/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
replay: formalization/replays/check-audit2-3-cold.sh — strict 16-module cold replay, 28 allowed-axiom reports
scope_change: none
prior_work: NEW-EXTENSION — extends Merino et al. 2010 (n≤4) and Merino–Antonio 2022 (degrees 4, 5-odd) to degree 6 for all n
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (uses Merino–Antonio Props. 2.1, 3.7–3.8 only for the necklace reformulation)
summary: An LP dual solution plus three integer parity/mod-3 defect inequalities proves that the colour-1 class is a minimum degree-6 monomial cover for every n; every step checks, and no step uses the MILP screen.
---

## 1. Statement reviewed

For $n\ge1$ variables $x_0,\dots,x_{n-1}$, $\tau_{6,n}$ = least number of degree-6 monomials
such that every degree-5 monomial divides one of them (= $f(6,n)$ of Merino et al. =
$\tau_n(6)$ of Geramita–Gregory–Roberts). Claim: $\tau_{6,n}=T(n)$, the number of sextics
with $\sum_i i e_i\equiv1\pmod n$. With Merino–Antonio Prop. 3.8 this gives
$f(6,n)=\bar f(6,n)=L_2(6,n)$, the degree-6 clause of Merino–Noble–Ramírez-Ibáñez–Villarroel
Conjecture 5.6 (arXiv:1008.2031, opened; verbatim: "Conjecture 5.6. f(r,d) = f̄(r,d) =
L2(r,d)", $r$ = degree, $d$ = number of indeterminates). The proof covers **all** $n$
(no finite range).

## 2. Proof read

1. *Dual weights and slacks.* OK. Recomputed by hand for all 11 sextic types (e.g. 2211:
   30+30+42+42=144; 42: 64+53=117, slack 27; 6: 91, slack 53) and by script.
2. *Identity (1).* OK; double count of weighted incidences (now written in the file).
   $L(n)$ formula recomputed symbolically against the type counts for $n\le40$.
3. *(2) variable parity, $n$ odd.* OK. Both coverage equations recomputed (sextics
   divisible by $x_i^5$: types 6, 51; by $x_i^4x_j$: 51 once, 42 once, 411 twice).
   Difference: $n-2+S_{41,i}-S_{5,i}=2X_{411,i}+X_{42,i}-X_{6,i}$; parity gives the claim;
   summing uses unique largest exponents.
4. *(3) pair parity, $n$ odd.* OK. Recomputed both equations ($x_i^3x_j^2$: 42, 33, 321;
   $x_i^2x_j^2x_k$: 321 at $i$ or $j$, 222, 2211 twice); summing over pairs: each 222
   counted 3 times, each 32 and 221 quintic at exactly one pair.
5. *(4) variable mod 3, $3\nmid n$.* OK. Re-derived the elimination
   $6X_{3111,i}=n^2-6n+6+2S_{311,i}-S_{41,i}+S_{5,i}-2S_{32,i}-X_{6,i}+2X_{33,i}+3X_{42,i}$
   term by term; $n^2-6n+6\equiv1\pmod3$.
6. *Combination (5).* OK. Coefficients $21I\cdot(2)+6I\cdot(3)+8J\cdot(4)$ give charges
   $N_{42}:27I$, $N_{222}:18I$, $N_{33}:16J$, $N_6:21I+8J\le29\le53$,
   $S_{41},S_5:\le29\le53,91$, $S_{32}:\le14\le64$, $S_{221}:6I\le42$, $S_{311}:8J\le38$ —
   all within (1)'s budget.
7. *Colour-1 class count.* OK. $N_{33}=J(n-I)/2$ (for $n$ even, $3^{-1}\bmod n$ is odd so no
   diagonal), $N_6=IJ$, $N_{42}=I(n-J)$, $3N_{222}+N_{42}=I\binom n2$; final identity
   $144(T-L)=I(6\binom n2+21n)+8Jn+24IJ$ recomputed and checked for $n\le40$.
8. *Rounding.* $|\mathcal C|\ge T-IJ/6>T-1$. OK.
9. *Consequence for Conjecture 5.6.* Added: $\tau\le\bar f\le T$ (every colour class is a
   cover), so the theorem gives $f=\bar f=T=L_2(6,n)$.

## 3. Edge cases and hypotheses

$n=1$ ($T=1$), $n=2$ ($T=3$), $n=3$ ($T=9$): the inequalities degenerate correctly (absent
types count as zero; $(2)$ with $n-2=-1$ odd is still valid). Exhaustive branch and bound
confirms $\tau_{6,n}=T(n)$ for $n\le3$; HiGHS reports no cover of size $T-1$ for
$n=4,\dots,7$. Colour convention ($\sum i e_i$, variables indexed $0..n-1$) matches Merino
et al. and Merino–Antonio. The type-33 count for even $n$ needs $3^{-1}$ odd — true.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Merino–Noble–Ramírez-Ibáñez–Villarroel, arXiv:1008.2031 (EJC 2012), Conj. 5.6, Thm 5.5, §6 | statement of the target; known small cases | opened and read §5.1 and §6 |
| Merino–Antonio, Morfismos 26 (2022), Prop. 2.1, Thm 3.6, Props. 3.7–3.8, Conj. 3.4, Thm 7.1 | colour classes are covers; class 1 minimal; $=L_2$; prior regimes | opened and read §§2–3, 7–8 |
| Geramita–Gregory–Roberts, JPAA 40 (1986) | origin of $\tau_n(d)$; $n=3$ and $d=3$ values | not opened; as recorded in Merino–Antonio Thm 3.1 |
| Elashvili–Jibladze–Pataraia (1999) | behind Props. 3.6–3.7 | not opened (credit only) |
| Hulett–Will (1999) | LP method for related $\rho_n$ | not opened; as described in Babcock–Van Tuyl arXiv:1109.5847 (opened) |

## 5. Prior work

Queries: web "τ_{d,n} minimum number of monomials … aperiodic necklaces conjecture Merino",
"covering number spreading number monomials Geramita Gregory Roberts exact values",
"monomial covering … 2023–2026"; arXiv API for 2607.13733, 2010.11112, 1109.5847.
Closest: Merino et al. 2010 (degree 6 with $n\le4$ already settled via their §6
statement), Merino–Antonio 2022 (degrees 4 and 5-odd), Babcock–Van Tuyl 2013,
Machacek 2020 (domination number conjecture on the same graphs), Zabokritskiy 2026
(arXiv:2607.13733, packings/spreading side, not covers). No earlier proof of degree 6 for
general $n$ found. Classification NEW-EXTENSION: the new content is $n\ge5$; the file now
says so (previous scope line did not mention that $n\le4$ was known in degree 6).

## 6. Reproducibility

Computation role: SANITY-ONLY. I read the proof for any reliance on the MILP: none (the
argument is a closed-form inequality chain valid for every $n$).
- `checks/covers-sextic-screen.py` (bundled, exploratory): floating-point HiGHS
  feasibility of a cover of size $T-1$. Ran $n=4,5,6,7$ (90 s limit): "infeasible" each,
  2–8 s. Its neighbourhood mode (argv[3]) is self-labelled non-proof; not run.
- Added `checks/sextic_charge_identities.py` (standard library, independent): slack table,
  $L(n)$, $T(n)=L_2(6,n)$, closed-form $144(T-L)$ and slack-type counts for $n\le40$;
  identity (1) and inequalities (2)–(5) on ~1300 random covers for $n\le8$; exact minimum
  for $n\le3$. PASS, ~4 s. (An $n=4$ branch and bound was too slow and was dropped.)
- Added `checks/REPLAY.md`.

## 7. Changes made

- 45abc6b [Audit 2.3] Add precise statement, Conjecture 5.6 verbatim and notation
- 9c2ae33 [Audit 2.3] Credit known small cases and the colour-class construction
- 1852dab [Audit 2.3] Add independent identity check, label the MILP screen, add REPLAY.md
- (this report) [Audit 2.3] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. Requested catalog.tsv `credit_and_scope_notes` for Audit 2.3:

> Merino et al. (2010) settle f=f̄ for ≤3 variables and for 4 variables in degree ≤6 (so degree 6 with n≤4 was known; also GGR 1986 for n=3, Merino–Antonio 2022 for n=4); the colour-class cover and its necklace count are Merino–Antonio Props. 2.1, 3.7–3.8. Retained scope: optimality in degree 6 for every n (new for n≥5); other degrees remain open.

## Ranked-closure campaign audit (2026-12-25)

Audited the Lean semantics rather than relying on the existing verified badge. `minimumCover` is the minimum over cardinalities of all finite `IsCover` families of actual `Sym (ZMod n) 6` objects, and `IsCover` requires every degree-five multiset to divide a member. Added `audit_2_3_ranked_closure`, packaging the minimum-cover equality, smallest/explicit colour-class equalities, and integer `L2 n` formula for every positive `n`.

The strict 16-module cold replay exited zero from empty local oleans with source hashes, warnings as errors, and `--error=hasSorry`. All 28 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. The older Python/MILP checks remain sanity-only. See `formalization/AUDIT2-3-SCOPE.md`.
