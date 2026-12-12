---
id: Wave 60.2
rank: 163
path: results/enumerative-combinatorics/wave-60-2-one-common-bit-greedy-permutation/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — permutation property asserted without proof in OEIS A226077 (Zumkeller, 26 May 2013); TheoremDB P2458 lists it as open; no proof found
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The forcing-principle proof that the greedy exactly-one-common-bit sequence A226077 is a permutation (with every finite nonempty bit set hit in exactly one bit infinitely often) is correct; the statement was an unproved OEIS assertion and the entry already credits it.
---

## 1. Statement reviewed

a_1 = 1, a_{n+1} = least unused positive integer whose binary support meets supp(a_n) in exactly one
position. Claim: (a) the sequence is infinite and injective (by construction); (b) for every finite
nonempty set S of positions, infinitely many n have |supp(a_n) ∩ S| = 1; hence (c) every positive
integer occurs. Source: OEIS A226077 (opened, JSON: definition, Zumkeller's comment of 26 May 2013,
no proof or link) and TheoremDB P2458 (opened: question "does every positive integer appear?",
status open, snapshot 24 July 2026). The entry answers the full question. The definition was
checked by regenerating terms (scratch): first 20 terms match the OEIS data. Header scope line is
accurate.

## 2. Correctness

Read in full (short proof); every step checked:
- Forcing principle: if an omitted m is a test for a_n then a_{n+1} < m; distinct terms ⇒ finitely
  many such n. Infinitude: 2^b + 2^r with b ∈ supp(x), r fresh.
- Step 1: with e finite, b infinite, r beyond the bits of terms containing e, both {e,r} and
  {e,b,r} are omitted; late terms lack e, so the triple test forces b ⇔ r, so r is infinite and
  {e,r} is a test infinitely often. All-finite case: least bit h → ∞, 2^h + 1 unused for large h
  (terms with bit 0 are finitely many), so the successor is 2^h + 1 or 2^h, and after 2^h the next
  term is forced to be 2^h + 1; bit 0 recurs — contradiction. Correct.
- Step 2: B beyond S and the finitely many exact-one-hit terms; {i,r} (r ≥ B) and {s,B} omitted ⇒
  eventual agreement of i, all r ≥ B considered, and S; triples {i,e,B} (e < B, e ∉ S) omitted ⇒
  late e ∈ x implies i ∈ x. No late transition from i ∉ x to i ∈ y: least bit h of x is ≥ B + 3,
  {i,h} eligible gives y < 2^h + 2^i, but y ∋ B and y has a bit ≥ h, so y ≥ 2^h + 2^B. With Step 1,
  every late term contains i, B, B+1, B+2. Highest-bit records are exactly 2^j + 2^k (k = least bit
  of the predecessor): 2^j + 2^k is unused and eligible, and every eligible term with top bit j is
  ≥ 2^j + 2^k. Two bits vs ≥ 4 bits: contradiction. Correct.
- Surjectivity from (b) with S = supp(m) and the forcing principle. Correct.
The remark about arbitrary starting terms / finite pre-used sets was read for coherence only (the
same arguments go through; not checked in detail).

## 3. Edge cases and hypotheses

Bit 0 and singleton terms (2^h) handled explicitly in Step 1; records require a predecessor
(late records only); S of size 1 allowed (then {s,B} with s = i coincides with the {i,r} case).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| OEIS A226077, A226093 | definition; prior assertion | opened (JSON), comments and links read |
| TheoremDB P2458 | problem statement, status | page opened |

## 5. Prior work

arXiv API: `all:A226077` (0), `all:A109812` (0), `abs:"lexicographically earliest" AND
abs:permutation AND abs:binary` (1, OEIS overview paper), `abs:"EKG sequence"` (2, unrelated).
Web search `A226077 "exactly one common 1-bit" permutation proof`: OEIS page only, no proof. Zenodo
API: `A226077` (0), `"common 1-bit"` (0), `"exactly one common"` (10, none relevant), `"one common
bit"` (0), `title:(binary AND permutation AND greedy)` (0), `"exactly one 1-bit"` (0),
`title:(common AND bit AND permutation)` (0), others noise. Local He records: `A226077|A226093|P2458`
(0), common-bit phrases (5, unrelated), greedy permutation (3, unrelated), `Zumkeller` (0).
Classification NO-EARLIER-MATCH for the proof; the statement itself is the 2013 OEIS assertion, and
the entry says so.

## 6. Reproducibility

No computation in the proof, none bundled. Scratch only: regenerated 20,001 terms (first 20 match
OEIS; least missing value then 14207, consistent with slow coverage). Reproducibility line added.

## 7. Changes made

- 1ea38d3 [Wave 60.2] Define the sequence precisely; record TheoremDB status in the prior-work section

## 8. Open gaps and coordinator requests

None. No shared-file change needed (catalog credit is already accurate). Rank 163 is reasonable.
