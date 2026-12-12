---
id: Wave 59.6
rank: 127
path: partials/wave-59-6-planar-gaussian-radon-concavity/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends the n=d+2 case of Chan–Kalai–Narayanan–Ter-Saakov–White Conj. 7.2(2) (arXiv:2507.01353, DCG 2026) to d=2 all n and d=3 n≥7; n=d+3 only in an unrefereed Nov 2026 candidate
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The planar k-set sweep formula, the one-sign-change/ratio comparison lemma and the triangular benchmark, and the spatial Euler-formula count with its w₂ benchmark and certified n=7..11 edge enclosure, are correct; credit updated (published source, unrefereed status of the n=d+3 candidate) and replay documented.
---

## 1. Statement reviewed

q_k(n,d) = P(conv{X_1..X_k} ∩ conv{X_{k+1}..X_n} ≠ ∅), X_i iid standard Gaussian in ℝ^d.
Claims: (a) d = 2, every n ≥ 4, 2 ≤ k ≤ n−2: q_{k−1} + q_{k+1} < 2q_k; (b) d = 3, every n ≥ 7,
same range: strict concavity. Concavity of a positive sequence gives log-concavity. Source:
Chan–Kalai–Narayanan–Ter-Saakov–White arXiv:2507.01353 (opened; DCG 2026 version checked via
PMC, same numbering), Conjecture 7.2: for all n ≥ d+2, (1) unimodality and (2) "(p′_1(n,d), …,
p′_n(n,d)) is log-concave", p′_k = q_k. Entry = clause (2) for d = 2 (all n) and d = 3 (n ≥ 7);
category "Partial Theorem" and scope line accurate. Note p′_n = 0, so the only content is
2 ≤ k ≤ n−2, which the entry covers. Observation for the coordinator: concavity plus the
symmetry q_k = q_{n−k} also yields clause (1) in the same ranges; the entry does not claim it.

## 2. Correctness

Read in full: planar sweep (k-set cones are open sectors, transitions = directed normals of pairs
with k−1 points below; midpoint N(0, I/2) independent of the difference; density of Φ(T),
T ~ N(0,1/2), is √2 e^{−z²/2}; prefactor C(n,2)·2·C(n−2,k−1)/C(n,k) = kl); convexity lemma
(paired kernel P(x) + x^{m+2}P(1/x); Q(1) = −4, Q(0) = A₀ > 0; Descartes ≤ 4 with the m = 0, 1, 2
merges checked; reciprocal pairing ⇒ exactly one root in (0,1); ratio argument with w/u
nonincreasing, strict for strictly concave w). Spatial count: cells are disks, the boundary graph
is connected (all faces disks) with only trivalent relevant vertices, F = 2 + V/2; centroid
N(0, I/3) gives w₃ = √3 e^{−z²}; prefactors C(n,3)C(n−3,k−1)/C(n,k) = k(n−k)(n−k−1)/6 and
k(k−1)(n−k)/6 match (n−k)T_k/6 and kT_{k−1}/6; identity Δ²B_k = (n−k−1)Δ²T_k + (k−1)Δ²T_{k−1};
Mills-ratio monotonicity of w₃/u²; A ≥ 0 (numerator m² − 7m + 18 at k = 2 plus (k−2)(…)),
C/N equal to the planar C (sympy); end kernel coefficients and P(1) = −2(n−2).
Exact recomputation (sympy, not bundled): the planar closed form Z b p_k^△ = kZ + (l−k)S − kb and
the A, C, D second-difference identity for 4 ≤ n ≤ 15 (no nonpositive value); the w₂ closed
form N B b T_k/12 and its A, C, D identity for 4 ≤ M ≤ 14 (T_k(M;w₂) convex for M ≥ 6; fails at
M = 4, 5, which the proof correctly excludes); the end combination equals
4[2^n(n−11)(n−8) − 12n(n+6)]/[2^n n(n−1)(n−2)] for 7 ≤ n ≤ 15, negative for n ≤ 11, positive
from 12 — exactly matching the split between the hand argument and the numerical enclosure.

## 3. Edge cases and hypotheses

d = 2, n = 4: only k = 2 (m = 0, special value 8). d = 3, n = 7: k = 2..5, interior k = 3, 4.
The d = 3 cases n = 5 (source Thm 1.1) and n = 6 (EvidencePress candidate only) are not claimed.
The 2/C(n,k) term is strictly convex (log k! convex).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Chan et al., arXiv:2507.01353 / DCG 2026, Conj. 7.2, Thm 1.1 | target; n = d+2 | opened; §7 read; PMC published text checked for numbering |
| EvidencePress one-point extension (Nov 2026) | n = d+3 credit | opened: anonymous, AI-assisted, unrefereed candidate, log-concavity only, n ≥ d+4 explicitly outside |
| clopen OP-00268 | restatement | opened: open, from AIM problem 598 |
| White, arXiv:2507.05449 | (added) related framework | abstract and text scanned |
| Mills inequality, Descartes' rule | black boxes | standard; hypotheses checked |

## 5. Prior work

Queries: web (extended) "Radon partitions Gaussian log-concave conjecture Chan Kalai Narayanan
Ter-Saakov White n=d+3 proof"; arXiv metadata for 2507.01353, 2507.05449; clopen OP-00268 and
the EvidencePress release. No proof for d = 2 with n ≥ 6 or d = 3 with n ≥ 7 found. The sweep
(k-sets ↔ (k−1)-edges) is classical; the convexity lemma and the two benchmarks appear new.
`NEW-EXTENSION` of the n = d+2 case. GitHub (AIM repository) not reachable from this environment;
not retried.

## 6. Reproducibility

Theorem-critical for d = 3. Code read: it checks the stated rational inequality (correct binomial
ratio encodings, denominator, coefficient signs on both substitutions) and encloses the n = 7..11
edge second difference rigorously (exact rationals; π and 1/√(2π) enclosures asserted; tail mass
in the upper bound; correct monotone endpoint choices). It does not re-derive the closed forms or
A, C, D (recomputed by me, §2). `python3 checks/gaussian-radon-dimension-three.py`: exit 0,
26.8 s, "Positive benchmark expansions: 63 9 terms." and certified lower bounds 0.07698, 0.09398,
0.11577, 0.13872, 0.16076 (n = 7..11), matching the baseline. Added a Reproducibility section.

## 7. Changes made

- 2de594a [Wave 59.6] Update prior-work credit: DCG publication, EvidencePress status, OP-00268
- f456d7d [Wave 59.6] Add replay documentation
- (this commit) [Wave 59.6] Add review report

## 8. Open gaps and coordinator requests

None in the proof. `catalog.tsv` credit column: replace "EvidencePress (n=d+3 log-concavity)" by
"the unrefereed EvidencePress candidate (Nov 2026, n=d+3 log-concavity)" and cite the DCG 2026
publication. Optional: the RANKING blurb could add that, by symmetry, unimodality (Conj. 7.2(1))
follows in the same ranges (not currently claimed in the file). Rank 127 looks low-ish for a
complete planar resolution of a published conjecture clause, but reasonable for a partial result.
