---
id: Wave 7.1
rank: 34
path: partials/wave-7-1-monochromatic-c4-exact-even-plane-orders/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — no earlier work on the C4 version of Kamčev's packing question; uses Füredi, FKNW Thm 1, Taylor's C4-decomposition threshold, He–Ma–Yang Claim 4.1 counting
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: supporting/ files of this entry (parity reduction, linear upper error, sparse colour, multicycle exchange, sharp second order)
summary: The parity-weighted Turán inequality e(F)+o(F)/2 ≤ (q(q+1)²+q²)/2 for even q≥4 is correct and the supporting reduction gives Kamčev's minimum q²(q²+q−1)/8 at n=q²+q+1 for all sufficiently large powers of two q (ineffective threshold); no errors found, statement/credits made precise, one unrelated citation replaced.
---

## 1. Statement reviewed

Kamčev (Barbados 2020 problem list, opened): minimise η_{C4}(G) + η_{C4}(Ḡ) over n-vertex G (η = max
number of edge-disjoint C₄). With M(n) = max over colourings of the total leave
C(n,2) − 4(η(G)+η(Ḡ)), the claim is: there is an (ineffective) q₀ such that for every power of
two q ≥ q₀ and n = q²+q+1, M(n) = (q(q+1)²+q²)/2, i.e. the minimum equals q²(q²+q−1)/8.
Component claims: (1) for every even q ≥ 4 and every C₄-free F on n = q²+q+1 vertices,
e(F) + o(F)/2 ≤ B := (q(q+1)²+q²)/2 (unconditional); (2) (supporting reduction) for large even
prime powers q, M(n) = W(n) rounded up to the class of C(n,2) mod 4, where W(n) = max e(F)+o(F̄)/2.
Also in supporting files: M(n) = ex(n,C₄) + O(n^{6/5}(log n)^{3/5}) for all n, M(n) ≤ n^{3/2}/2 + O(n).

## 2. Proof read

PROOF.md §1 (all steps recomputed; identities checked with sympy):
- e(F) ≥ (q³+2q²)/2 + 1 if (1) fails (o ≤ n−1 as o is even and n odd): OK.
- Max-degree cutoff: Σ_{v≠x} C(b(v),2) ≤ C(n−D,2); Σ b ≥ 2e − D − (n−1) (each v ≠ x has ≤ 1 neighbour in N(x)); tangent bound C(b,2) ≥ C(q−1,2) + (q−1)(b−q+1) (difference C(b−q+1,2) ≥ 0 for integers); yields g(D) ≥ 0 with g exactly as displayed (sympy: identity holds); g(q+3) = 4−2q, g(q²+q) = −q⁴+2q³+3q²−8q+4, both < 0 for q ≥ 4; convexity ⇒ D ≤ q+2. OK. Matches He–Ma–Yang arXiv:1912.00986 Claim 4.1 (opened).
- a(v) = n−1−Σ_{u∈N(v)}(d(u)−1) = q z(v) + Σ z(u); parity a(v) ≡ |N(v)∩S|; p(v) even ≥ 0; p(v) ≥ 2 when d(v) = q+1 (odd neighbourhood has an isolate in G[N(v)], which has no common neighbour with v). OK.
- w = 0 on A ∪ H, w ≥ 2 on L: needs w even — true since w ≡ q+2 ≡ 0 (mod 2); the file asserted "W is even" without reason; reason added. 2e + o = (q+2)n − W and 2B = (q+2)n − 2(q+1): OK. Final count 2n ≤ (q+1)W − (q−2)|H| ≤ 2n − 2: OK (rearrangement spelled out in the file).
- Equality: orthogonal polarity graph, q+1 absolute points of degree q, q² of degree q+1: OK.

PROOF.md §2 and the supporting reduction (read line by line):
- `PARITY-REDUCTION` §1: sparse host from `LINEAR-UPPER-ERROR` (p = O(n^{-1/2}) in an extremal colouring because M(n) ≥ E + q²/2 ≥ n^{3/2}/2 + (3/4)q² − O(q) — expansion recomputed); X = red degree > n/8, h = O(q); blue routing and parity repair; Taylor applies (δ ≥ 5|Y|/6 > 2|Y|/3); s ≤ (q+1)/2 + O(1 + h^{3/2}). OK.
- §2: A = Σa(v) ≤ (2q+1)(q+1+2s) and Σ(d−q−1)² ≤ (2q+1)(q+1+2s) via the exact expansion t(t−1) = q(q+1) + (2q+1)(t−q−1) + (t−q−1)²: OK. Good-edge bound s/3 from the marked-cycle exchange (re-derived: two good edges in one cycle ⇒ two cycles; union of H and marked edges C₄-free via the ≤ 9 forbidden-edge count 3(q−1)+(4−j) ≤ 2j+1 ≤ 9): OK. d(x) = O(1+s/q), h = O(1+s/q), bootstrap to s = O(q), h = O(1): OK.
- §3: FKNW Theorem 1 (ex(q²+q,C₄) ≤ E − q for every even q, opened) gives s ≥ q − O(1), contradiction, so X = ∅. The draft said "= E − q for sufficiently large even prime powers"; only the upper bound for all even q is used — wording corrected.
- §4: |T| ≥ 2n/5 (else leave ≤ 2n/5 + 9 < q²/2 for large q), Dirac on blue[T] (δ ≥ 11|T|/16 − 1), matching leave plus 0–3 path replacements to fix the mod-4 residue (each replacement keeps all parities, adds one leave edge), Taylor: OK. Upper and lower bound by rounding: OK.
- PROOF.md §2: C(n,2) − B = q²(q²+q−1)/2 (sympy), so B ≡ C(n,2) (mod 4) iff 4 | q (the file said "divisible by 8": correct but more than needed; noted).
- `SHARP-SECOND-ORDER` lemma (random orientation, shared random endpoint-pair graph R, Hall bound with pk/2 ≥ (64/9) log n, paired wedges form genuine edge-disjoint C₄s; xy ≤ d(x+y) ⇒ min ≤ 2d; d = n^{4/5}(log n)^{2/5}): OK. `LINEAR-UPPER-ERROR` weighted-walk estimate (low-degree vertices O(εn + √n); error terms): OK. `SPARSE-COLOR` routing loads (≤ n/16 capped vertices, 17h loss, > n/3 common neighbours): OK.

No mathematical error found. The weakest points are presentational: many O(·)/"large q" steps whose constants are not tracked, so q₀ is ineffective (now stated explicitly in the Statement).

## 3. Edge cases and hypotheses

- q ≥ 4 for (1) (at q = 2 the cutoff gives g(q+3) = 0, so the argument fails there; not claimed).
- Füredi's theorem needs q ≥ 14, so the reduction applies to powers of two q ≥ 16 at the earliest; the true q₀ is larger and uncomputed.
- n odd is used (o(F) = o(F̄)); q even is used (w even, residues).
- The exact value is claimed only on the subsequence n = q²+q+1, q = 2^j large; the catalog's "even projective-plane orders" should read "powers of two" (equivalent for Desarguesian/orthogonal-polarity planes, which is what is used).

## 4. Cited results

| citation | used for | how verified |
|---|---|---|
| Kamčev, Barbados 2020 list | question | opened |
| Füredi, JCTB 68 (1996) (q ≥ 14) | E = ex(n,C₄) | statement confirmed via FKNW intro and He–Ma–Yang abstract; paper not opened |
| Firke–Kosek–Nash–Williford, arXiv:1201.4912 Thm 1 | ex(q²+q,C₄) ≤ E − q, all even q | opened, read |
| Taylor, arXiv:1607.06315 | C₄-decomposition at δ ≥ 2n/3 − 1 (large, divisible) | abstract read |
| He–Ma–Yang, arXiv:1912.00986 Claim 4.1 | max-degree counting | opened, Claim 4.1 read (p. 7) |
| Keevash–Sudakov (JCTB 2004) | distinction only | not opened |
| "hexagonmath.org/2611.00751v1" (MULTICYCLE draft) | was cited as "four-cycle supersaturation work" | arXiv:2611.00751 is a quantum-chemistry paper — wrong citation, replaced |

## 5. Prior work

Queries: Barbados 2020 list; web "edge-disjoint monochromatic copies of C4 two-colouring complete graph minimum packing Sidorenko Kamčev"; arXiv abstracts for the cited works. Nothing on the C₄ version; triangle version (Erdős; Keevash–Sudakov n²/13; 2020 arXiv proof of n²/12 + o(n²)) is different. NO-EARLIER-MATCH.

## 6. Reproducibility

- `checks/replay_c4_shared_pairs.py`: PASS, 9.4 s, "1184 valid packings; 830 used paired wedges; 378 used a noncomplete auxiliary graph". Code review: builds the lemma's packing on random small instances and asserts edge-disjointness, 4 distinct vertices per cycle, and exact leave accounting. It does not (cannot) test the asymptotic Hall estimate. SANITY-ONLY.
- Added `checks/check_parity_weighted_algebra.py` (sympy; PASS, 0.6 s) — SANITY-ONLY check of g(D), 2B, C(n,2) − B, negativity of g on [q+3, q²+q] for even 4 ≤ q ≤ 128, residue condition; and `checks/REPLAY.md`.
- No computation is theorem-critical.

## 7. Changes made

- a23abd9 [Wave 7.1] Add precise statement and fill in the parity-weighted steps
- d67a06d [Wave 7.1] Fix citations and state external inputs with their hypotheses
- 7da6fb2 [Wave 7.1] Add replay instructions and an algebra sanity check

## 8. Open gaps and coordinator requests

No open gaps. Request (precision only) for `catalog.tsv` scope_summary of Wave 7.1, replace "an exact value along sufficiently large even projective-plane orders" by "an exact value q²(q²+q−1)/8 at n=q²+q+1 for all sufficiently large powers of two q (threshold not computed)". Confidence is medium only because the supporting asymptotic chain is long and terse; a second reader should re-check `MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md` (density inequality) and §1–§2 of `MONOCHROMATIC-C4-PARITY-REDUCTION.md`.
