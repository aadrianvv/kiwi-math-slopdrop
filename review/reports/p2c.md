---
id: P2c
rank: 61
path: projects/speyer-g-polynomial-and-panzer-n2/proofs/low-rank.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends the known rank/corank ≤ 3 case (Larson 2026 notes, Cor 5.39); Gao–Xie and Wang (Sept 2026) state rank ≥ 4 open
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: P2a (quadratic.md, theorem and identity (1) at i=3), P2b (penultimate.md), Berget–Fink Thm E; Maia–Lemos 2001 Thm 1.2; Lemos–Oxley 2000 Thm 1.5
summary: The cubic correction of identity (1) is nonnegative whenever a circuit of M\e spans M/e, and the two circumference theorems supply such an e in every 3-connected matroid of rank 5 or 6 (one spike exception handled by hand), so g_3 ≥ 0 for d ≤ 6 and all coefficients for d ≤ 5 follow from P2a, P2b and ω ≥ 0.
---

## 1. Statement reviewed

$`M`$ a matroid with $`n`$ elements, rank $`r`$, corank $`c`$, $`d=\min(r,c)`$, $`g_i=[t^i]g_M`$ (FSS normalisation). (a) If $`d\le5`$, all $`g_i\ge0`$. (b) If $`d\le6`$, $`g_3\ge0`$. This is the case $`d\le5`$ of Speyer's positivity conjecture (Speyer 2009, Conjecture; FSS v2 Conjecture 1.2) plus one coefficient at $`d=6`$. The ranking blurb ("All coefficients through min(rank, corank) five and the cubic through six … does not include the rank-six quartic") and the README register row say exactly this. The note had no explicit statement; I added one.

## 2. Correctness

Read in full:

* **Bookkeeping.** For $`d\le4`$ the coefficients are $`g_1=\beta`$, $`g_2`$ (P2a), $`g_{d-1}`$ (P2b) and $`g_d`$ (Berget–Fink): exhaustive for $`d=2,3,4`$. For $`d=5`$ only $`g_3`$ remains. For $`d=6`$, $`g_3`$ is claimed and $`g_4`$ is not.
* **Reductions.** Duality; loops/coloops give 0; direct sums: $`[t^3]\,(g_Ag_B)=g_1g_2+g_2g_1`$ since constant terms vanish. 2-sums: $`[t^3]\,(g_Ag_B/t)=g_1g_3+g_2g_2+g_3g_1`$, with factors connected, smaller, of rank $`\le r(M)`$ (since $`r(B)\ge1`$). Connected matroids on $`\le3`$ elements have zero cubic. 3-connected with $`|E|\ge4`$ gives $`M\setminus e`$, $`M/e`$ connected. All correct; the induction is on $`n`$ over all matroids of rank $`\le5`$ (resp. $`\le6`$), so D (rank $`r`$, $`n-1`$ elements) is covered by induction and K (rank $`r-1`$) by the lower-rank result.
* **Correction term.** Identity (1) of `quadratic.md` at $`i=3`$ gives $`g_3(M)-g_3(D)-g_3(K)=\langle c_{r-3}(\mathcal S_D^*)e_1(y'_D),K\rangle=\deg((c_1(\mathcal Q_D)-\alpha)\ast Y)`$ with $`Y=\mathrm{Berg}(K)\cap_{\rm stab}\mathrm{Crem}^*\mathrm{Berg}^3(D^*)`$ effective (FSS Thms 2.11, 3.6, Cor 2.12). Checked dimensions: $`(r-1)-(r-3)=2`$. The sign convention of the piecewise-linear action is Allermann–Rau. I confirmed it on $`\mathrm{Berg}(U_{1,2})`$: weight $`+1`$. It gives $`\deg(f\ast Y)=\sum w_F f(1_F)`$ for $`f`$ vanishing on $`\mathbb R\mathbf1`$. I recomputed $`f(1_F)=-(|F|-r_D(F))`$ (the cobasis meets $`F`$ in $`|F|-r_D(F)`$ elements, and $`\alpha(1_F)=0`$ for proper $`F`$). The shift vanishes on $`\mathbf1`$: $`-(n-r-2)+(n-1-r)-1=0`$. The shifted value is $`r_D(F)-|I\cap F|-\mathbf1_{a\in F}`$, and it is $`\ge0`$ because the unique circuit of $`I\cup a`$ is $`C\not\subseteq F`$. Correct.
* **Existence of $`e`$.** Opened both sources (below). Maia–Lemos (as Lemos–Oxley EJC Thm 11): every 3-connected $`M`$ with $`r\le5`$ has $`c(M)=r+1`$, except $`U_{1,1},F_7^*,AG(3,2),Z_5\setminus\{e,t\},Z_5\setminus t`$. The first three have rank $`\le4`$. $`Z_5\setminus\{e,t\}`$ has 9 elements, so $`d=4`$ and P2b covers its cubic. I checked the explicit treatment of $`Z_5\setminus t`$ by hand and by machine: columns $`I_5`$ and $`J-I_5`$; $`2\oplus4\oplus8\oplus16=30`$ is a circuit; its span $`\langle e_2,\dots,e_5\rangle`$ omits column 1. The spanning-circuit case needs $`M`$ not a circuit, which holds since circuits with $`\ge4`$ elements are not 3-connected. Rank six uses Lemos–Oxley 2000 Thm 1.5 ($`c(M)\ge6`$). Sizes 6 (hyperplane span) and 7 (spanning) are both handled; no larger circuit exists in rank six.

Issues found: none mathematical. Expository: no statement, citations by link only (fixed).

## 3. Edge cases and hypotheses

Covered: $`d\le1`$ (trivial); small connected matroids; the two spike exceptions; the excluded rank-$`\le4`$ exceptions. Identity (1) requires $`M,D,K`$ connected, $`D`$ and $`K`$ on at least two elements, and $`2\le i\le r`$. All of these hold. The rank-five step uses P2b for rank-four contractions with corank 3 or 4. That is legitimate, since P2b is all-rank.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| `quadratic.md` identity (1) (P2a) | cubic correction | reviewed and VERIFIED in p2a; statement re-read |
| `penultimate.md` (P2b) | $`g_{d-1}`$ | VERIFIED in p2b |
| Berget–Fink arXiv:2412.11759 Thm E | $`g_d\ge0`$ | as in p2b (opened there) |
| FSS v2 Thms 2.11, 3.6, Cor 2.12 | effectivity of $`Y`$ | statements as quoted in quadratic.md; checked in p2a |
| Maia–Lemos, CPC 10 (2001), Thm 1.2, via Lemos–Oxley EJC (2023) Thm 11 | spanning circuit in rank $`\le5`$ | opened Lemos–Oxley PDF (oxley site), read Thm 11 verbatim; original CPC paper not opened |
| Lemos–Oxley, Discrete Math. 220 (2000), Thm 1.5 | $`c(M)\ge6`$ in rank $`\ge6`$ | opened PDF, read abstract and Thm 1.5 |
| Fink–Speyer 2012 Thm 9.3 | 2-sum rule | as in p2a |

## 5. Prior work

Queries:
* arXiv API: `abs:"g-polynomial" AND abs:matroid`, `abs:Speyer AND abs:matroid AND abs:positivity`, `abs:"Speyer" AND abs:"g-polynomial"`, `abs:"omega invariant"`, `abs:"Speyer" AND abs:"rank four"` / `"rank five"`, `cat:math.CO AND abs:matroid AND abs:Speyer`.
* Web: "Speyer g-polynomial matroid nonnegativity rank four 2026".

Read: Gao–Xie arXiv:2609.35550 §1 ("Nonnegativity of all coefficients is known for matroids of rank at most three [Larson, Cor 5.39] … but remains open in general"); Wang arXiv:2609.30597 §1 ("It remains open in rank four and higher"). No later preprint (Oct–Dec 2026) on low-rank positivity was found; the newest hit, Hasani arXiv:2611.22754, is on subdivisions. Earlier P2a/P2b searches (see p2a.md §5) are not repeated.

Classification **NEW-EXTENSION**: extends rank $`\le3`$ positivity to $`d\le5`$ (and $`g_3`$ to $`d\le6`$). The $`d=4`$ case is an immediate corollary of P2a+P2b. The new step of this note is the positivity of the cubic correction under a spanning circuit, combined with the circumference theorems. This is a negative search, not a priority certificate.

## 6. Reproducibility

No computation is used (the one finite fact is a hand check). VERIFICATION.md's "Low rank" line cites no replay. A scratch SANITY check (not bundled; it imports the bundled `checks/verify-quadratic-penultimate-small.py` for $`g_M`$) ran in two runs (16 s and 144 s, same seed):
* $`Z_5\setminus t`$: $`g=14t+54t^2+60t^3+20t^4+t^5`$. It is 3-connected. For all 10 elements a circuit of $`D`$ spans $`K`$, and the cubic correction is $`\ge0`$. The circuit $`\{2,4,8,16,30\}`$ and the span claim were confirmed.
* 12 random draws (11 distinct) of binary matroids of rank 5–6 on 10–12 elements:
  * all coefficients $`\ge0`$;
  * the two that were 3-connected had cubic correction $`\ge0`$ at every $`e`$.

0 failures.

## 7. Changes made

* `6db6288` [P2c] Add statement, exact circumference citations and prior-work credit
* (this report) [P2c] Add review report

## 8. Open gaps and coordinator requests

None. The rank (61) is consistent: the result is a corollary package of P2a/P2b plus one genuinely new short cubic argument. Dependencies: an error in P2a identity (1) at $`i=3`$ or in P2b would propagate here.

## Addendum (26 December 2026): strict cold closure with local circuit gates

A fresh audit confirmed the exact two-clause statement: every actual coefficient is nonnegative for `nominalDegree M ≤ 5`, and the cubic is nonnegative for `nominalDegree M ≤ 6`. The final theorem supplies the verified P2b penultimate theorem and proves the required degree-zero, linear, quadratic, top, direct-sum, two-sum, and cubic-induction obligations locally.

The literature circumference gates do not remain as premises: `rank_five_long_circuit` provides the sufficient elementary rank-five argument, and `rank_six_long_circuit_pure` discharges the rank-six gate through the formal structural reduction. The strict source-hashed 613-module cold replay passed from an empty local olean directory with warnings as errors and `--error=hasSorry`. All 880 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound` (some computational reports use fewer), and the whole-closure scan found no `sorry`, `admit`, `native_decide`, or custom axioms. See `formalization/P2C-SCOPE.md` and `formalization/replays/check-speyer-p2c-cold.sh`.
