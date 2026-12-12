---
id: Wave 36.4
rank: 11
path: results/enumerative-combinatorics/wave-36-4-lis-first-value-limit/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED-AFTER-REPAIR
scope_change: none
prior_work: NO-EARLIER-MATCH — same theorem in a later record, He, Zenodo 10.5281/zenodo.25038350 (created 10 Dec 2026, after this collection's public release); built on Cator–Pimentel Busemann/Hammersley theory (arXiv:0901.2450)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 1
open_gaps: 0
confidence: medium
depends_on: none (uses Cator–Pimentel 2012 Thm 2.2, (3.2), Prop 3.1(3), Prop 3.2, Cor 5.4–5.5; E L_n ~ 2√n)
summary: The joint limit (R_n,M_n)/√n → (R,Y) with P(R∈dr,Y>y)=e^{-r}e^{-(1+r)y}dr and E M_n/√n → e·E_1(1) is correct; the tagged-particle Poisson fact, argued by a formal infinite-dimensional time reversal, was re-proved directly from Cator–Pimentel.
---

## 1. Statement reviewed

π uniform in S_n. A position i is a *first point* if some LIS starts at i. M_n = min value at a
first point (exactly MO 510614's definition, checked against the question body fetched via
the StackExchange API: "smallest possible first value among all longest increasing
subsequences"), R_n = max first position. Claim: (R_n/√n, M_n/√n) → (R,Y) in law with
R ~ Exp(1), Y | R=r ~ Exp(1+r); P(Y>y) = e^{-y}/(1+y); {M_n/√n} uniformly integrable and
E M_n/√n → ∫_0^∞ e^{-y}/(1+y) dy = e·E_1(1) = 0.5963473623…; also E R_n/√n → 1.
The supporting note proves 1/24 ≤ liminf E M_n/√n ≤ limsup ≤ 2.

## 2. Proof read

- **Antichain / same point.** If two first points p<q coordinatewise, p could prefix an LIS
  starting at q. So first points form a decreasing chain; the rightmost one has the smallest
  value. OK (also confirmed: 0 violations in 44,600 Monte Carlo permutations).
- **§1 coupling.** Strip (0,√n)×(0,∞), T_n = midpoint of the n-th and (n+1)-st arrival
  heights; exactly n points in (0,√n)×(0,T_n), giving a uniform permutation; V_n ~ Γ(n,√n)
  so V_n/√n → 1 a.s. OK. The threshold test "L(0,q_n) − L((x,0),q_n) > 0 iff every LIS starts
  left of x" is correct. Cator–Pimentel Theorem 2.2(2) is stated "with probability one, for
  any sequence z_n with z_n/|z_n| → direction", so the random endpoints q_n are covered; (3.2)
  is stated for decreasing sequences but the coalescence argument (given in the text) works
  for any sequence. Limits on both axes are rate-one Poisson (Cor 5.5 + Prop 3.1(3) at
  α=5π/4). Eventual constancy of the rightmost first point (finitely many points in a bounded
  box) and rank conversion via the Poisson SLLN with T_n/√n → 1: OK.
- **§2 single-mark rule.** Re-derived: with h(x)=L((x,v),q), passing below a mark (u,v0) gives
  h'(x) = max(h(x), 1+h(u)) for x<u, i.e. +1 exactly on [s,u), s the nearest particle left of u.
  So the horizontal Busemann measures evolve downward as the right-jump Hammersley process,
  and the configuration at height y is a function of marks above y. OK.
- **§2 event equivalence** {particle at R at height 0 never moved during (0,y)} = {S does not
  move} ∩ {no marks in (0,S)×(0,y)}, S = first positive particle at height y. Checked both
  directions (particles move right only, never overtake; a mark in (0,S) creates a particle
  that is trapped in (0,S)). OK.
- **§2 boundary-output fact — ISSUE, repaired.** The text proves "the tagged particle's jump
  times are Poisson(1)" by computing the reversed generator of the half-line stick process by
  a change of variables and invoking Markov time reversal. For an infinite-dimensional
  process this identification is formal (no reference or construction given). Seppäläinen
  (math/9909011, §2) supplies the i.i.d.-exponential invariance of the stick process but not
  the reversal. **Repair (inserted in place, commit df9e2ef):** crossings of a fixed vertical
  line x=c are a fixed functional Φ of (configuration on (c,∞), marks right of c); by the
  single-mark rule they are the vertical Busemann increments, hence rate-one Poisson
  (Cator–Pimentel Prop 3.1(3), Cor 5.4–5.5). Conditional on S=r the configuration on (r,∞) is
  again Poisson(1) and independent of everything left of r, and the first crossing of x=r is
  exactly the tagged particle's first jump. This gives P(no move | S=r, ν|(0,r]) = e^{-y} and
  conditional independence from marks in (0,r)×(0,y). The original argument is kept.
- **Joint law.** e^{-r}dr · e^{-y} · e^{-ry}; marginal ∫ e^{-r(1+y)}e^{-y}dr = e^{-y}/(1+y); τ<∞
  a.s.; the mark (R,τ) and the stabilized first point (R,Y) share the x-coordinate R, so τ=Y.
  OK. Recomputed E Y = e·E_1(1) = 0.596347362323 (scipy), P(Y>1)=0.18394, P(R>1,Y>1)=e^{-3}/2,
  E[RY] = 1 − e E_1(1) = 0.403653.
- **§3 means.** Insertion identity E R_n = (n+1)(f_{n+1}−f_n): re-derived (inserting a new
  minimum in gap g raises L iff g < R_n). Interval (Monge) inequality via tail exchange of
  crossing monotone curves: re-derived. Concavity + f_n = 2√n + o(√n) ⇒ √n(f_{n+1}−f_n) → 1
  by secant bracketing: OK. Nonnegative X_n → R in law with E X_n → E R ⇒ UI: standard, the
  displayed argument is correct. M_n ≤ (largest first value) =d R_n ⇒ M_n/√n UI. OK.
- **Supporting note.** Re-derived the bound limsup P(M_n ≤ s√n) ≤ Ks + 2/K ≤ 2√(2s) and
  ∫_0^{1/8}(1−2√(2s))ds = 1/24. OK. Fixed two stale file references.

## 3. Edge cases and hypotheses

Endpoints a.s. not Poisson points, so the L(p,q) inclusion convention (which is reversed
relative to Cator–Pimentel after reflection) is immaterial. Small n: E M_3 = 7/6 recomputed by
hand. The direction of q_n tends to (1,1) a.s. Distinct x-coordinates a.s. Nothing is claimed
about rates of convergence; Monte Carlo shows a few-percent finite-size bias at n=10^4.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Cator–Pimentel, arXiv:0901.2450v3, Thm 2.2 | a.s. geodesic convergence for all sequences with given direction; coalescence | opened and read (PDF text) |
| same, (3.2), (3.4), Prop 3.2 | finite differences → Busemann; Hammersley dynamics of ν_t | opened and read |
| same, Prop 3.1(3), Cor 5.4, Cor 5.5 | horizontal and vertical increments Poisson(1) at α=5π/4; γ=2 | opened and read |
| Seppäläinen, arXiv:math/9909011, §2–3 | stick process, i.i.d. exponential invariant measures | opened and read (§2–3) |
| Cator–Groeneboom, arXiv:math/0506590, Thm 3.1 | Burke-type theorem (added as comparison) | opened and read statement |
| Arlotto–Nguyen–Steele, arXiv:1408.6750, Remark 10 | concavity of E L_n stated as unknown | opened, Remark 10 read |
| Tiskin arXiv:0707.3619; Korogi arXiv:2610.20983 | Monge property of range-LIS | abstracts only |
| Logan–Shepp / Vershik–Kerov, E L_n ~ 2√n | §3 | classical; not opened (also Cor 5.5 of C–P) |
| MO 510614 | statement | question body fetched via API; 0 answers |

## 5. Prior work

Queries (arXiv API, abstract field): "longest increasing subsequence" AND "first value" /
"starting point" / Busemann; "longest increasing subsequences" AND "first element";
Hammersley AND geodesic; "longest increasing" AND "Euler-Gompertz"; "Gompertz constant" AND
permutation — no relevant hit beyond Cator–Pimentel. Cator–Pimentel / Cator–Groeneboom papers read; MO 510614
(no answers); the public registry pages linked from the file (RiederIU handback page
reachable, HTTP 200). No statement of the limit law or of e·E_1(1) for this statistic found.
Classification NO-EARLIER-MATCH; all probabilistic machinery is prior and is now credited by
theorem number in the new "Prior work and what is new" section.

## 6. Reproducibility

Proof is computer-free; computations SANITY-ONLY. Ran from the clean worktree:
`python3 checks/lis_first_value.py` (0.9 s, PASS, "46233 permutations checked");
`g++ -O2 checks/lis_busemann_sim.cpp` and run (12 s, output recorded verbatim in REPLAY.md).
Independent reimplementation (Fenwick tree, scratch only): n=10^3 (20k samples) mean M/√n
0.583, n=10^4 0.581 (s.e. 0.0045), n=10^5 (4k) 0.586 (s.e. 0.010), n=10^6 (600) 0.589 (s.e.
0.026); P(M>√n) 0.175–0.183 vs 0.1839; P(M>√n,R>√n) 0.023 vs 0.0249; E[RM]/n 0.399 vs
0.4037; E R/√n 0.982 at 10^4 (the exact-mean correction −0.295 n^{-1/3} predicts 0.986).
Added `checks/REPLAY.md`.

## 7. Changes made

- df9e2ef [Wave 36.4] Justify the tagged-particle boundary-output fact directly (math repair)
- 15737cc [Wave 36.4] Add self-contained statement, setup and campaign header
- ab815ae [Wave 36.4] Add precise prior-work credits and what is new
- e305ba5 [Wave 36.4] Add checks/REPLAY.md and fix stale check paths
- (this commit) [Wave 36.4] Add first-read review report

## 8. Open gaps and coordinator requests

No open gap. The repair in §2 should get the second read (it relies on identifying line
crossings with vertical Busemann increments and on the translation-equivariance of Φ).
Catalog row: scope text is accurate; suggest appending to `credit_and_scope_notes`:
"Uses Cator–Pimentel (2012) Thm 2.2, (3.2), Prop 3.1(3), Cor 5.5 (Busemann functions of
Hammersley's process); verification campaign 2026-12: verified after a repair of the
tagged-particle Poisson step."

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25038350 (record created 10 December 2026, 08:00 UTC, after this
collection's public release at 07:26 UTC), Theorem 1, states $M_n/\sqrt n\Rightarrow Y$ with $P(Y>s)=e^{-s}/(1+s)$ and
$\mathbb E M_n\sim e\,E_1(1)\sqrt n$, by the same Poisson/Busemann route, and adds convergence of all
moments. The joint law with $R_n$ and $\mathbb E R_n/\sqrt n\to1$ are not in the record. The verdict
is unchanged; the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
