---
id: Wave 44.5
rank: 1349
path: results/enumerative-combinatorics/wave-44-5-unbordered-word-limit-transcendence/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — direct application of Nishioka's theorem (1990; Adamczewski–Faverjon 2023, Thm 1) once f_q is shown non-rational
replay: formalization/replays/check-wave44-5-cold.sh — strict 18-module cold replay, 49 allowed-axiom reports
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: f_q has simple poles exactly at z^{2^j}=1/q (non-cancellation from f_q(q^{-2})<1), so it is transcendental, and Nishioka's theorem at the regular point q^{-2} gives transcendence of the limiting unbordered probability for every q≥2.
---

## 1. Statement reviewed

q ≥ 2; a_m = number of unbordered (bifix-free) words of length m ≥ 1 over q letters;
f_q(z) = Σ_{m≥1} a_m z^m satisfies f_q(z) = qz + qz f_q(z) − f_q(z²) (MO 252088's equation,
with f(0)=0 forced by it). Claims: (1) f_q is meromorphic in |z|<1 with exactly the simple
poles {z : z^{2^j} = 1/q, j ≥ 0}, the unit circle is a natural boundary, f_q is transcendental
over C(z) and not D-finite; (2) f_q(α) is transcendental for every algebraic 0<|α|<1 off the
pole set; in particular 1 − f_q(q^{-2}) (the limiting probability that a long word is
unbordered) is transcendental. Source question (Q2), fetched from the StackExchange API, asks
exactly "Are these values rational? ...algebraic?"; the question has no answers.

## 2. Proof read

- Holomorphy on |z|<1/q from 0 ≤ a_m ≤ q^m: OK.
- f_q(q^{-2}) ≤ Σ q^{-m} − (q² − a_2)q^{-4} = 1/(q−1) − q^{-3} < 1 (a_2 = q² − q): recomputed. So
  the numerator qz − f_q(z²) of f_q = (qz − f_q(z²))/(1−qz) is 1 − f_q(q^{-2}) ≠ 0 at z=1/q:
  simple pole, residue (f_q(q^{-2})−1)/q. OK.
- Extension from radius r to √r: new poles only at 1/q and at square roots of old poles;
  1/q is never a square root of a pole (q^{-2^{j+1}} ≠ q^{-1}); squaring is locally
  biholomorphic away from 0, so each square root is a simple pole and the analytic term qz
  cannot cancel it. Distinct j give distinct points. OK. Poles have moduli q^{-2^{-j}} → 1 and
  arguments dense ⇒ natural boundary. OK.
- Not algebraic: a branch y of P(z,y)=0 can only blow up at zeros of the leading coefficient
  (divide by y^d) — finitely many. Not D-finite: singularities confined to finitely many zeros
  of the leading coefficient. OK.
- Mahler system: F=(1,f_q)^T, F(z)=A(z)F(z²), A = [[1,0],[qz/(1−qz), −1/(1−qz)]]; recomputed
  A^{-1} = [[1,0],[qz, qz−1]] and det A = −1/(1−qz). This is exactly Adamczewski–Faverjon's
  form (1) with Mahler base 2. Their regularity: A(α^{2^k}) defined and invertible for all
  k ≥ 0 ⇔ α^{2^k} ≠ 1/q. q^{-2} is regular and inside the disc of convergence. Theorem 1 then
  gives tr.deg(1, f_q(α)) = tr.deg_{Q̄(z)}(1, f_q) = 1. OK. The hypothesis written loosely in the
  file ("singular point relevant to orbital regularity") is now spelled out in place.
- Probability identity a_n/q^n = 1 − Σ_{m≤n/2} a_m q^{-2m} (shortest border is unbordered and of
  length ≤ n/2): re-derived; OK. Checked numerically (below).

## 3. Edge cases and hypotheses

q=2 is the tight case of f_q(q^{-2})<1 (bound 7/8; true value 0.7322). The empty word is
excluded consistently. "Value at α" for 1/q ≤ |α| < 1 means the meromorphic continuation,
which agrees with the value given by iterating the functional system at a regular point;
the headline case α=q^{-2} lies in the disc of convergence. The Mahler base (2) and the
alphabet size (q) are distinct parameters; the reference uses "q" for the base — noted in
the file.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Adamczewski–Faverjon, C. R. Math. 361 (2023) 1011–1028, Theorem 1 (Nishioka 1990) | transcendence degree of values = of functions at regular α | opened and read (statement, system (1), definition of regular) |
| Randé (1992), Thm 4.3, as cited by AF | non-rational Mahler ⇒ natural boundary (credit only) | cited via AF's introduction; not opened |
| Holub–Shallit arXiv:1509.05240 | limit value λ_2(0) = 0.26778684021788911238 | opened; §4.1, §5 table read |
| Calegari arXiv:2106.00578, §2, Prop 2.2 | analogous pole structure for 1-unbordered words | opened and read |
| Nielsen 1973; OEIS A003000 | recurrence/functional equation | OEIS entry read; Nielsen not opened |
| MO 252088 | problem | question fetched; 0 answers |

## 5. Prior work

Queries: arXiv API abs: unbordered AND transcendental; bifix AND transcend; unbordered AND
Mahler; "bifix-free"; "unbordered words" AND probability; autocorrelation AND Mahler AND
transcend; au:Shallit AND borders; unbordered AND asymptotic. OEIS A003000, A242430 (no
transcendence remark). Two web searches (unbordered/bifix-free + transcendental/Mahler).
The public registry page for MO 252088 records only a Lean check of finitely many
recurrence values ("Proof of a mis-stated version"), as the file says. Closest works:
Holub–Shallit (numerics, no transcendence), Calegari (pole structure of a sibling series).
Classification NO-EARLIER-MATCH; the transcendence step is a direct application of a known
theorem, which the file now says explicitly.

## 6. Reproducibility

Pure proof; nothing bundled; no check added (status stays ⬜). Scratch sanity check (not
bundled): brute-force unbordered counts for q=2 (n≤12), q=3 (n≤8), q=4 (n≤6) equal the
functional-equation coefficients; the finite identity holds exactly (Fractions); f_2(1/4) =
0.732213159782110887623…, 1−f_2(1/4) = 0.267786840217889112376… (matches Holub–Shallit),
f_3(1/9) = 0.44302…, f_4(1/16) = 0.31225…, all below 1/(q−1) − q^{-3}.

## 7. Changes made

- b9ae8df [Wave 44.5] Add self-contained statement and check Nishioka hypotheses
- ee12f45 [Wave 44.5] Add precise prior-work credits and reproducibility note
- (this commit) [Wave 44.5] Add first-read review report

## 8. Open gaps and coordinator requests

None. Catalog `credit_and_scope_notes` could read: "Nielsen recurrence (OEIS A003000) and
Holub–Shallit (2016) establish the recurrence/limit; transcendence is Nishioka's theorem
(1990; Adamczewski–Faverjon 2023, Thm 1) applied after the explicit non-cancelling pole
argument; retained contribution is the transcendence statement."

## Ranked-closure campaign audit (2026-12-25)

Added `wave44_5_ranked_closure`, packaging the actual limiting-probability transcendence theorem with every regular algebraic special value, meromorphic continuation, the exact simple-pole iff, the natural boundary, and non-D-finiteness. The direct affine auxiliary-polynomial proof is used, so no external specialization theorem is a premise.

The strict 18-module cold replay exited zero with 49 reports using only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE44-5-SCOPE.md`.
