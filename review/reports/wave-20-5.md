---
id: Wave 20.5
rank: 262
path: self-posed/wave-20-5-four-special-directions-prime-powers/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends Wang arXiv:2609.20495 (T4 = 17 over prime fields) to AG(2,p^h) and translation planes; existence half is Wang + Adriaensen–Csajbók–Weiner arXiv:2609.40023 Prop. 4.3; prime-field case of the general-k gap also in Z. He, Zenodo 24801357 (3 Dec 2026)
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For p ≥ 5, AG(2,p^h) has a set with exactly four special directions iff p ∈ {5,7,11,13,17}, none in any translation plane of characteristic ≥ 19, and none with k special directions once p ≥ (2k+1)²; the argument (degree lemma, Weil variance bound, rank-one reduction to Wang's prime-field theorem) checks out, and the two scripts replay exactly.
---

## 1. Statement reviewed

(a) For prime $`p\ge5`$, $`h\ge1`$: a subset of $`\mathrm{AG}(2,p^h)`$ with exactly four special
directions exists iff $`p\in\{5,7,11,13,17\}`$; (b) no translation plane of characteristic
$`p\ge19`$ has one; (c) for $`k\ge4`$, no translation plane of characteristic $`p\ge(2k+1)^2`$ has a
set with exactly $`k`$ special directions; (d) for $`p\ge5`$ in the Desarguesian case, every such set
is (after removing complete parallel lines) a coordinatewise trace lift of one of Wang's prime-field
sets. Source: self-posed after Wang, arXiv:2609.20495v2, §8 item 3 ("study sets with four special
directions in AG(2,q) when q is a proper prime power"). The entry's link text says "Section 9,
item 3"; in v2 this is §8 "Concluding remarks", item 3 — corrected in the proof file. The title and the scope line are
accurate. No Lean badge.

## 2. Correctness

Read in full: §1 (reconstruction identity, complete-line removal, degree lemma), §2 (variance
bound and the general-$`k`$ arithmetic), §3 (quadratic relations, rank analysis, linear-term case
analysis, pullback to $`\mathbb F_p^2`$), the char-5 paragraph, §4 (trace lift and structural
description). Checked in detail:
- (1): summing the $`q+1`$ lines through $`v`$, equidistributed directions contribute $`m`$ ✓;
  removal of complete lines preserves exactly the special directions ✓.
- Degree lemma: the $`(k-1)`$-fold differences vanish mod $`q`$; with $`d=k-2<p`$,
  $`\sum_{r=1}^{d}\binom pr\Delta^r=0`$ gives $`p\Delta(1+N)=0`$, so $`b_i`$ is constant mod $`q/p`$ and
  $`H_i`$ has degree $`\le d`$ ✓.
- (2): Weil on lines in a direction where the top homogeneous part is nonzero ✓; the Fourier
  series of $`\mathrm{dist}(z,\mathbb Z)^2`$ and the split $`p\mid j`$ / $`p\nmid j`$ ✓;
  $`\sum\mathrm{Var}=\mathrm{Var}(1_S)\le1/4`$ by pairwise independence ✓; the excess
  $`(k-3)/(k(2k+1))-2/(2k+1)^4`$ recomputed ✓.
- §3: $`B_3=-B_4(\cdot,M\cdot)`$, $`B_1=B_4(\cdot,(M-I)\cdot)`$, $`B_2=B_4(\cdot,M(I-M)\cdot)`$, common
  radical $`U`$ invariant under $`M`$ ✓; rank 0 and rank ≥ 2 ($`p\ge11`$; $`p=7`$ via $`7^{-3/2}`$ and
  $`152/2401`$) ✓; linear restrictions to $`U`$: all six two-element cases and four one-element cases
  checked, so 0 or ≥ 3 are nonzero ✓; $`1/3-1/(6\sqrt p)-1/(2p^2)>1/4`$ for $`p\ge7`$ ✓; pullback and
  the equidistribution of the other prime directions ✓.
- Char 5: rank ≥ 4 Gauss bound, uniform $`2/25`$, $`3\cdot2/25+4/125>1/4`$ ✓.
- §4: ACW's lift; $`\lambda'=\lambda`$ argument; $`\varphi=\mathrm{Tr}(a\cdot)`$ ✓.
Independently recomputed (scratch): the minima $`152/2401`$ ($`p=7`$, rank 2), $`4/125`$, $`36/625`$,
$`44/625`$ ($`p=5`$, ranks 1–3), and that bound (2) with $`D=2`$ excludes four quadratic profiles for
$`p\ge67`$ (sum 0.2517 at $`p=67`$, 0.2478 at $`p=61`$).

Dependence: the "only if" half of (a) and (b) uses Wang's Corollary 1.3 ($`T_4=17`$) as a black
box, which is computer-assisted in Wang for $`19\le p<2048`$. The bundled prime scan plus the
$`p\ge67`$ analytic bound reproduces that boundary independently (subject to the common-vertex
normalization, which follows from the two linear relations as in the char-5 paragraph).

## 3. Edge cases and hypotheses

$`p=2,3`$ are outside the statement (Wang's classification is for $`p\ge5`$) ✓; $`k=4`$ needs
$`d=2<p`$ ✓; sets with complete lines handled ✓; existence is claimed only for
Desarguesian planes, nonexistence for all translation planes ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Wang, arXiv:2609.20495v2 (17 Oct 2026) | Cor. 1.3 / Thm 1.2 ($`T_4=17`$), sets for $`p\le17`$, §8 item 3 | PDF opened; §1 and §8 read |
| Adriaensen–Csajbók–Weiner, arXiv:2609.40023 | Def. 4.1, Prop. 4.3 (trace lift) | PDF opened; Prop. 4.3 read: exactly the lift used |
| Ghidelli–Kiss–Somlai, arXiv:2609.21779 | Thm 1.3 and second-moment method (credited) | PDF opened; Thm 1.3 read ($`k\le\sqrt p/(8(2+\log p))`$) |
| Adriaensen–Szőnyi–Weiner, arXiv:2411.19201 | degree bound context | PDF opened; Thm 1.7 read (Desarguesian degree bound; now credited explicitly) |
| He, Zenodo 24801357 (added) | — (prime-field general-$`k`$ bound) | PDF downloaded; statement and method located |

## 5. Prior work

arXiv: `abs:"special directions"` (70; relevant: 2609.21779, 2609.20495, 2411.19201),
`abs:"inequidistributed"` (1: ACW), `abs:"equidistributed" AND abs:directions AND abs:"affine
plane"` (1), `abs:"four special directions"` (2), `abs:"special directions" AND abs:"translation
plane"` (0). Zenodo: `"special directions"` (15: Wang's code and 52-point note; He 24801357,
24802510), `"four special directions"` (2, Wang), `Kiss AND Somlai AND directions` (4),
`"special directions" AND "prime power"` (0), `2609.20495` (0), `"translation plane" AND
directions AND equidistributed` (0).
Findings: no work treats four special directions over proper prime powers or translation planes
(Wang poses it; ACW classify three directions in translation planes). The existence half is a
direct combination of Wang's sets and ACW Prop. 4.3 (both before 2 Dec). For (c), the prime-field
case is GKS Thm 1.3 up to the log factor and, in the window, He's Zenodo 24801357 (created
2026-12-03 22:20 UTC) with the slightly stronger $`p\le4k^2`$ by the same method — a special case
of (c), not the headline; He's companion 24802510 is on five directions over prime fields.
Classification NEW-EXTENSION: what is new is the nonexistence for $`p\ge19`$ over every
$`p^h`$ and every translation plane, the rank-one pullback reduction (with its char-5/7
structural consequences), and (c) beyond prime fields.

## 6. Reproducibility

`python3 checks/check_four_special_prime.py` → exit 0, 0.06 s; valid profiles at p = 5, 7, 11, 13,
17 (54, 106, 99, 44, 6), none for 19 ≤ p ≤ 61, six p = 17 witnesses; three PASS lines.
`python3 checks/check_four_special_char5_rank2.py` → exit 0, 0.1 s, "160 normalized hosts and 2544
variance-compatible constant tuples"; both PASS lines. Matches the baseline. Code read: both
enumerations are exhaustive over the stated normal forms and test the exact Booleanity condition
(two values differing by p), with exact integer/Fraction arithmetic. What they establish: (i) the
prime-field four-direction profiles exist exactly for p ∈ {5,7,11,13,17} among p ≤ 61 (with (2),
an independent check of Wang's T4 = 17); (ii) no rank-two quotient in characteristic 5; (iii) the
exact variance minima used in §3. Added a Reproducibility section to the proof file.

## 7. Changes made

- 3b3d11b [Wave 20.5] Add conventions, credits and replay section

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Credits Wang (arXiv 2609.20495 v2, prime-field classification, T4 = 17, computer-assisted for 19 ≤ p < 2048) and Adriaensen–Csajbók–Weiner (Prop. 4.3, trace-lift existence); degree bound as in Adriaensen–Szőnyi–Weiner Thm 1.7; prime-field case of the general-k gap also in Z. He, Zenodo 24801357 (3 Dec 2026). Retained scope: nonexistence for p ≥ 19 in all translation planes, rank-one structural reduction, general-k gap in translation planes."
- `review/computation-roles.tsv`: Wave 20.5 MIXED (char-5 and p = 7 structural steps theorem-critical; prime scan a check of Wang).
- Overlap notice: not needed for the headline; if the coordinator records partial overlaps, He's Zenodo 24801357 covers only the h = 1 case of the side statement (c).
- Rank 262 is reasonable.
