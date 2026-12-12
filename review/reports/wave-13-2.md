---
id: Wave 13.2
rank: 168
path: bijections-and-methods/wave-13-2-springer-parity-deformations/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — middle two series; snake map is Chen–Li–Lin–Yan Thm 3.2, other two series Josuat-Vergès (2014); later record He, Zenodo 25066098 (created 2026-12-10 18:27 UTC) proves the same joint EGF
replay: NOT-RUN (the n ≤ 7 replay described in the text is not bundled)
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The tangent/secant block bijections, streaming map and sign-run encoding correctly give complementary label counts X, Y on reverse-complement-fixed up-down permutations with joint EGF 1/(cos y − sin x), answering the middle two of Han–Kitaev–Zhang's four q-analogue questions; uncredited ingredients (CLLY snake map, Josuat-Vergès) now credited, and a later Zenodo record with the same joint EGF cited.
---

## 1. Statement reviewed

R_n = up-down permutations of [2n] fixed by reverse-complement (#R_n = Springer number S_n). The
entry defines, via an explicit recursive bijection R_n → alternating A/B block sequences on [n],
X = #labels in A blocks, Y = n − X, with Σ x^X y^Y / n! = 1/(cos y − sin x); hence X ~ 1/(cos t −
sin qt), Y ~ 1/(cos qt − sin t). It also sketches statistics for 1/(cos t − q sin t) (number of T
runs) and (cos t − sin t)^{−q} (number of max-magnitude deletions), presented as not new.

Source: HKZ arXiv:2408.12865v2 (JCTA 213 (2025) 106034), PDF opened; Concluding remarks (§7), last
question: can the R_n interpretation "be employed to find the meaning of the statistics recorded by
q" in the four displayed q-analogues. The entry answers the middle two (and sketches the others).
The statistics are not closed-form descriptions on π but are defined through the bijection; the
file now says that whether this is the requested "meaning" is a judgment (cf. Wave 11.C). The
catalog's "intrinsic statistics" overstates this (request below). Old header scope line called them
"parity statistics" — they are label counts; rewritten.

## 2. Correctness

Targeted read of the whole file; checked in full:
- EGFs: A = sec² + sec tan − 1 = sin/(1 − sin) (derivative of sec + tan, minus 1), B = sec − 1;
  (1+A)(1+B)/(1 − AB) = 1/(cos y − sin x) (algebra redone); E/(1 − T) = 1/(cos − sin);
  1/(1 − tan) = (1+A)/(1 − AB) at x = y.
- Step 1 (EE = 1 + TT): odd down-up word with an auxiliary maximum at an odd position (peak) ↔ pair
  of even words; auxiliary minimum at an even position (valley) ↔ pair of nonempty odd words, size 1
  ↔ the 1 term; boundary comparisons automatic; orientations as stated. Step 2 (A = T(E+T)): the
  maximum of the |L|+1-letter word splits into (E,T) for |L| odd and (E,E) nonempty for |L| even,
  then Step 1. Step 3 (T + AT = A + AE… = A + AB): chain AE → T(E+T)E → T(1 + (E+T)T) → T + AT,
  each piece a size- and label-preserving bijection. Traced n = 1: T of size 1 → A of size 1, X = 1,
  matching the t coefficient q of 1/(cos t − sin qt).
- Streaming T* ↔ (AB)*(1 + A): pending state ∈ {none, A}; inverse peels from the end, each undo
  recovers one nonempty T. Correct.
- Snake map: first half reversed and multiplied by (−1)^n is a positive-first down-up signed word
  using each magnitude once (checked the central comparison for n odd/even). Sign changes occur only
  +→− at odd and −→+ at even indices, so all runs but the last are odd; magnitudes in every run are
  down-up; any T*E data reassemble to a valid snake. Bijection to T*E. Correct.
- Fourth series: W' = q(sec 2t + tan 2t)W, and (sin+cos)/(cos−sin) = sec 2t + tan 2t; the C(n,k) 2^k
  E_k count of suffixes and the forced sign of the deleted maximum checked.
Read for coherence only: the orientation bookkeeping sentences ("In orientation terms…"). No error.

## 3. Edge cases and hypotheses

n = 0 (empty snake ↔ empty sequence), size-1 words, final run odd vs even, empty E factor in step 2
(|L| odd): all handled in the text.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Han–Kitaev–Zhang arXiv:2408.12865v2, JCTA 213 (2025) | question; #R_n = S_n | PDF opened; §1.2, §7 read |
| Chen–Li–Lin–Yan arXiv:2501.00335 (credited in header only before; now in text) | snake ↔ R_n map, Thm 3.2 | PDF opened; §3 read |
| Josuat-Vergès arXiv:1011.0929, Australas. J. Combin. 60(3) (2014) (added) | first and fourth series on snakes | PDF opened; Thm 3.4/(38), Thm 3.10, (53), Thm 3.17 located |
| He, Zenodo 25066098 (added, later record) | — | PDF opened and read in full (8 pp.) |

## 5. Prior work

arXiv API: `abs:"Springer numbers"` (14, all titles read; relevant: CLLY 2501.00335, Josuat-Vergès
1011.0929, Eu–Fu 2111.00888, Chen–Fan–Jia 1009.2233 — none gives statistics for the middle two
series), `abs:Springer AND abs:reverse AND abs:complement` (only HKZ), `all:2408.12865` (only HKZ).
Zenodo API: `"Springer numbers"` (6; relevant: He 25066098), `"2408.12865"` (0), `"type B snakes"`
(1: He 25066098), `"reverse-complement" alternating Springer` (noise). Local He records: `Springer`
(2), `2408.12865` (2: 25066098 and 25066846), `snake` (7, others unrelated).

PDF comparison, He 25066098 (created 2026-12-10 18:27:05 UTC, after the release time 10 Dec 07:26
UTC): same class R_n, same snake map (credited there to CLLY Thm 3.2), same sign-run decomposition
into odd words plus an even tail, and the same theorem: complementary label counts X + Y = n with
joint EGF 1/(cos x − sin y) (X even there; colour classes = the even words). Different method: a
recursive least-label operation Φ on pairs of odd words and a chunk decomposition with final class
G = 1/(1 − sin), instead of the entry's max/min cuts and streaming through A, B. He also writes out
the first (sign changes) and fourth (magnitude records) statistics with the Josuat-Vergès and
Chen–Fan–Jia references. Per the coordinator's rule (after release), it is cited as a later record
and does not change the classification. Record 25066846 (created 2026-12-10 18:46 UTC) addresses
HKZ's other §7 directions (four record statistics, flat POPs) — unrelated to this entry.
Classification NO-EARLIER-MATCH for the middle two series.

## 6. Reproducibility

The proof needs no computation. The text's "finite replay … 27,808 objects through n = 7"
(27,808 = Σ_{n≤7} S_n) is not bundled and was not re-run; marked as such in the file. I did not
write a new implementation (not theorem-critical).

## 7. Changes made

- e27dd9b [Wave 13.2] State the theorem; credit the snake map, Josuat-Verges and a later Zenodo record

## 8. Open gaps and coordinator requests

No mathematical gap. ARCHIVE-REQUESTS: the n ≤ 7 bijection replay described in the file is not
bundled; ask the proof-development agent for it. Requests:
- `catalog.tsv` credit column: "Snake map: Chen–Li–Lin–Yan, arXiv:2501.00335, Thm 3.2. First and fourth series: Josuat-Vergès, Australas. J. Combin. 60 (2014), Thm 3.4 and (53). Retained: complementary label counts with joint EGF 1/(cos y − sin x) for the two middle series. A later record, Z. He, Zenodo 10.5281/zenodo.25066098 (created 10 Dec 2026, 18:27 UTC, after this collection's public release), proves the same joint EGF by a different least-label operation."
- `catalog.tsv` scope / `RANKING.md` blurb: "Find statistics for the two middle Springer q-analogues of HKZ §7. — Complementary label counts, defined through an explicit bijection on reverse-complement-fixed up-down permutations, with joint EGF 1/(cos y − sin x); the series themselves were known."
- Rank 168 looks fine.
