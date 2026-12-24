---
id: Wave 46.4
rank: 180
path: results/discrete-geometry-and-tilings/wave-46-4-rotated-square-lattice-spectrum/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — generic min/max already exact via the same critical-direction enumeration (OEIS A354702 program, 13 Nov 2026; A354702/A354704/A293330); full closed spectrum, interval theorem and rational-rotation restriction added
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The exact finite rule for the set E(n) of lattice counts of closed n×n squares (MO 508744), the interval property of generic counts and the restriction of exceptional counts to rational rotations are correct; the critical-direction reduction for the generic extremes was already in an OEIS program of 13 Nov 2026, now credited; E(4) = [12,18] ∪ {20,25} replays exactly.
---

## 1. Statement reviewed

E(n) = set of #(Q ∩ Z²) over closed n×n squares Q (any position, rotation). Claims: (i) an explicit O(n⁴ log n) exact rule computing E(n); (ii) generic counts (no lattice point on ∂Q) form an interval [m(n), M(n)] and min E(n) = m(n); (iii) counts outside that interval occur only at rotations with rational sine and cosine; (iv) E(4) = [12,18] ∪ {20,25}. Source MO 508744 (Haoran Chen, 4 Mar 2026; opened via API, no answers, six comments): asks for E(n), guessing [n², n(n+1)] ∪ {(n+1)²}. Comments already refute the guess (Orlov: fewer than n²; Baily: 2z²−2z+1, A235337). The entry gives an algorithm, not a formula, and says so (header and catalog). No scope change; a Statement block was added.

## 2. Correctness

Read in full: the reduction to doubled center coordinates on [−4,4]² (any center reduces to [0,1]², whose rotated coordinates have modulus ≤ √2; lattice points within (n+4)/√2 suffice); the rectangle representation of membership; the critical-angle equations (endpoint coincidences a cosθ + b sinθ ∈ {0, ±n} with |a|,|b| ≤ 2B; domain-edge crossings 2a cosθ + 2b sinθ = ±4 ± n; the second coordinate gives the rotated coefficient box); constancy of the endpoint order between critical angles and inclusion of the critical angles; the stratum count. (ii): path argument through generic configurations, single transversal crossings change the count by one; the minimum closed count is generic. (iii): both cases recomputed — rational slope with irrational sin/cos: projections lie in (1/h)Z with h irrational, so opposite sides cannot both carry lattice points; irrational slope: at most one lattice point per side, two active width equations with integer rows and right side n are dependent (else cos, sin rational), active width derivatives are nonzero (else e = u/n rational), a small rotation makes active widths < n and a nearby center puts the whole closed set X in the interior. No error found. The complexity count is coherent. Code read for the theorem-critical E(4): exact signs of a + b√D, cross-field comparison by squaring after sign checks, all critical angles from both families, one rational half-angle sample per interval, strata with closed endpoints, 2-D prefix sums; generic = both coordinates in open gaps; it asserts the interval property. Exactness of every helper was read for coherence, not proved line by line (hence confidence medium for (iv)).

Independent sanity (scratch, not bundled): 40,000 random (θ, center) samples per n ≤ 8 in floating point give generic ranges with the same min and max as the script (0..2, 2..5, 7..13, 12..18, 21..32, 32..41, 40..53, 57..72). The minima agree with A293330 / diagonal of A354702 and the maxima with the diagonal of A354704.

## 3. Edge cases and hypotheses

θ ∈ [0, π/4] by the symmetry of lattice and square; θ = 0 and π/4 included; n = 1 (E = {0,1,2,4}); boundary-only values found are n(n+1) and (n+1)² type and, for n = 2, 6 and 9.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 508744 | question, comments | opened (API) |
| OEIS A293330, A354702 | prior values (credit) | opened (JSON); A293330 rev. 41 and A354702 rev. 33, both 13 Nov 2026 |
| OEIS A354702 Python program (added) | prior exact method for generic min/max | downloaded; docstring (method, steps 1–4) read |
| OEIS A354704, A235337 (added) | max values; Baily's comment | opened (JSON) |
| MO 453500 (circles) | neighbouring problem | not opened (background only) |

## 5. Prior work

Queries. Zenodo API (newest, all authors): `508744`, `A293330`, `A354702`, `"lattice points" AND "n-by-n square"`, `"lattice points" AND square AND rotation AND spectrum` → 0; `"integer points" AND square AND rotated` → one unrelated note. Local He records (grep `508744|A293330|A354702|A354704|rotated square|lattice points … square`): one unrelated hit. arXiv: `abs:"lattice points" AND abs:square AND abs:rotated AND abs:covered`, `abs:"lattice points" AND abs:"square of side"`, `abs:"grid points" AND abs:rectangle AND abs:rotated` → nothing relevant. OEIS: A293330, A354702–A354705, A355241–A355242, A235337, A291259, A292060.

Closest: the A354702 Python program (linked 13 Nov 2026) computes the exact minimum and maximum generic count for w×h rectangles by enumerating critical directions d·e = k and evaluating one rational direction per interval — the same reduction as the entry's rule, restricted to the extremes. With the entry's interval theorem those extremes give the generic part of E(n); the entry adds the boundary-only values, the interval theorem itself and the rational-rotation restriction. The prior-work paragraph called A354702 "empirical upper bounds"; corrected. Classification NEW-EXTENSION.

## 6. Reproducibility

`python3 checks/exact-rotated-square-spectrum.py` → exit 0, 7.2 s (baseline 13.5 s), output identical to baseline through n = 8 (E(4) line `12..18; boundary-only [20, 25]`). Role MIXED: (i)–(iii) are hand proofs; (iv) depends on the script. Reproducibility section with expected output added. Note: `review/computation-roles.tsv` lists the entry as ⚙️ ("the proof text does not use the bundled computation"); that is right for (i)–(iii) but E(4) is only established by the script.

## 7. Changes made

- bc553c7 [Wave 46.4] State the theorem; credit the OEIS A354702 exact min/max program; document the replay
- b161bcd [Wave 46.4] Wording of the OEIS program credit

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Generic minimum and maximum already computed exactly by critical-direction enumeration in the OEIS A354702 program (H. Pfoertner, 13 Nov 2026; A354702, A354704, A293330). New: full closed spectrum including boundary-only counts, generic counts form an interval, exceptional counts only at rational rotations. The guess in MO 508744 was already refuted in its comments (Orlov, Baily, A235337)."
- `review/computation-roles.tsv` row for Wave 46.4: MIXED — the E(4) example depends on the bundled exact computation.
- Rank 180 is plausible; the algorithm is close to the existing OEIS method, so not higher.
