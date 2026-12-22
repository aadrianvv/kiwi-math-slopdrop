# STATUS

AI-generated research draft that has not been peer reviewed.

**Question.** Does every l_p sum E^{a_1} ⊕_p … ⊕_p E^{a_k} of Euclidean spaces contain a_1+…+a_k+1 equidistant points (first p = 1, then 1 ≤ p ≤ ∞)? Origin: Karasev's test case of Petty's conjecture, see Swanepoel's survey [arXiv:1702.00066](https://arxiv.org/abs/1702.00066), section 3.

**Verdict: PARTIAL** (22 December 2026). Details, proofs and checks: `PROOF.md`.

Proved in `PROOF.md` (d = a_1+…+a_k):
1. k = 2: all a, b, all 1 ≤ p ≤ ∞. Short proof, no computer.
2. Any k, 2−2/k ≤ p < 2, at most two odd a_j.
3. Fixed k, 1 ≤ p < 2, at most two odd a_j: all d ≥ D(k), D(k) not computed.
4. For c > 0: all tuples with min a_j ≥ cd and d ≥ D'(c), no parity condition, 1 ≤ p < 2. D'(c) not computed.
5. k = 3, 1 ≤ p < 2: all d ≥ D_3, D_3 not computed (one inequality in one variable checked by interval arithmetic).
6. Computer certificates, p = 1, k = 3: all d ≤ 57, and d ≤ 72 except possibly 15 triples.

p ≥ 2 holds for all k (short proof included); p = ∞ is trivial.

**Not proved:** the goal "all k, all a_j, p = 1". Open: k = 3 between the computed range and D_3; k ≥ 4 with three or more odd a_j, some of them small relative to d; for given k the finitely many tuples below D(k); uniformity in k. Obstructions: `PROOF.md`, section 11.

**Files.** `check_float.py`, `check_coercive.py` (floating point, evidence only); `check_constants.py` (interval, used in 5); `certify_triples.py 72`, `certify_general.py 49` and `57 50` (ball arithmetic, used in 6; logs `*.log`). Needs numpy, scipy, python-flint.
