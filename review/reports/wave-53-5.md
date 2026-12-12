---
id: Wave 53.5
rank: 176
path: results/discrete-geometry-and-tilings/wave-53-5-ammann-beenker-uniform-flc/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Pisot FLC argument of Frank–Robinson 2008 (Thm 4.4) extended to arbitrary triangle seeds; same theorem in a later record, He, Zenodo 25039030 (created 10 Dec 2026 08:05 UTC, after release)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The uniform FLC of all Ammann–Beenker iterates of arbitrary face-to-face triangle seeds (MO 516231) is correctly proved by a seed-anchor plus conjugate-contraction bound; the contraction step is the known Pisot argument and the Meyer example a Bernoulli lattice gas, now credited; He's later Zenodo note (10 Dec 2026, 08:05 UTC) has the same theorem and method.
---

## 1. Statement reviewed

(a) For a family of tilings by translates of finitely many labelled polytopes, if within-tiling vertex differences meet each ball finitely, then patches of each bounded diameter fall into finitely many translation classes, also in the generated translation closure (no face-to-face assumption). (b) For the Ammann–Beenker rhomb–triangle substitution S (λ = 1+√2) and every face-to-face tiling T of the plane by unit-leg right isosceles triangles (normalized orientation), the within-tiling vertex differences of all S^n(T), n ≥ 0, are locally finite, uniformly in n and in T. (c) Meyer does not imply pure point diffraction. Source MO 516231 (Lior Tenenbaum, 21 Oct 2026), opened via the StackExchange API: no answers, no comments. The question asks (i) whether a tiling space containing all S^n(T) is FLC if the coloured union of vertex sets is Delone with Λ−Λ closed and discrete, (ii) whether Meyer restricts to pure point spectrum, (iii) references. The entry answers (i) for the generated hull (sufficiency of the union condition, and FLC without it for the example), (ii) negatively, and gives no reference list beyond background. The restriction to the generated hull is stated in the text and now in the scope line. A Statement block was added.

## 2. Correctness

Read in full: (a) anchoring argument. (b) leg-direction propagation (leg–leg and hypotenuse–hypotenuse adjacencies preserve the leg pair; leg–hypotenuse impossible by length; edge-adjacency graph connected), seed vertices in a coset of Z[i]; child offsets in M = Z[ζ] (checked against Frettlöh §3.2: triangle 0, i, 1+i, rhomb 0, 1, 1+ξ, ξ, all twelve IFS translations in Z[ξ]); the ancestor bound |a−b| ≤ 2C + R/λ^n (supports of level-n descendants lie in λ^n times the seed tile — the rule is a stone inflation); finiteness of a−b in Z[i] ∩ B(2C+R), independent of the seed; the Galois map ζ ↦ ζ³ sends √2 ↦ −√2, λ* = 1−√2; the conjugate bound C_R + 2B/(1−|λ*|) + 2B; (v, v*) embeds M as a lattice in C² (four distinct roots argument checked). (c) Bernoulli example: Meyer (subset of Z, relatively dense), diffuse part (ρ(1−ρ)/2)·Lebesgue recomputed (density 1/2 of random sites, variance ρ(1−ρ)). No error found.

## 3. Edge cases and hypotheses

Uniformity "over all seeds" holds because every normalized seed has vertices in Z[i] and the finite set of admissible a−b depends only on R and C. Seeds rotated by an arbitrary angle need the normalization (stated). Decorations on triangles do not affect coordinates. The union over levels need not be Delone or locally finite (He, Prop. 3), which the entry does not claim.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 516231 | question | opened (API) |
| Tilings Encyclopedia, AB rhomb–triangle | rule | page reachable (HTTP 200), not read in detail |
| Frettlöh, *Self-dual tilings with respect to star-duality*, §3.2, Fig. 5 | coordinates of the rule in Z[ξ] | opened; §3.2 IFS and prototile vertices read |
| Baake–Moody 1998, J. Phys. A 31, 9023–9039 | background → now credited for (c) | Crossref metadata and arXiv abstract (math-ph/9809002): stochastic occupation, i.i.d. or site-dependent, gives a constant diffuse background |
| Frank–Robinson, arXiv:math/0506098 (added) | Pisot local-finiteness argument | opened; Theorem 4.4 and Definitions 4.2–4.3 read: tilings in the substitution hull X_S are locally finite when the length expansion is Pisot |
| Lagarias 1999 (added) | point-set criterion, quoted in the question | bibliographic data from He's reference list; not opened |
| He, Zenodo 25039030 (added) | later record | record and PDF opened and read in full (4 pp.) |

## 5. Prior work

Queries. Zenodo API (newest, all authors): `516231` (0), `Ammann-Beenker AND "finite local complexity"` (He 25039030; a DICTO space-filler note, unrelated), `"Ammann–Beenker" AND seed` and `"finite local complexity" AND substitution AND seed` (He only), `Tenenbaum AND FLC` (0). Local He records (`516231|Ammann|finite local complexity|Tenenbaum`): 25039030 plus four unrelated titles. arXiv API: `abs:"finite local complexity" AND abs:"Ammann-Beenker"` (2205.10622, spectral gaps — unrelated), `abs:"finite local complexity" AND abs:Pisot AND abs:substitution` (four papers on 1-D or non-FLC tilings, none on arbitrary seeds), `abs:"finite local complexity" AND abs:"face-to-face"` (0).

PDF comparison with He, Zenodo 10.5281/zenodo.25039030, created 10 Dec 2026, 08:05 UTC (after this collection's public release at 07:26 UTC). Statement: Prop. 1 = entry (a) (He adds a row-shear example that a larger invariant space can fail FLC); Theorem 2 = entry (b) for each fixed seed with arbitrary permitted decorations; same method (expansion v = λ^n a + Σ λ^{n−j} d_j + p, bound |a−a′| ≤ 2d₀ + R/λ^n, conjugate contraction, lattice in R⁴; He works in q⁻¹Z[√2]² and bounds seed-anchor steps by an area-counting path argument, the entry uses the Z[i] lattice of the normalized seed). Only in He: Prop. 3 (cross-level differences can accumulate at zero, so the question's union condition can fail), Thue–Morse midpoint Meyer set with continuous dynamical spectrum, a reference list. Only in the entry: the explicit uniformity over all seeds at once, the Bernoulli diffraction example, the remark on general seed families. He also credits Frank–Robinson Thm 4.4 for the single-supertile Pisot argument — the entry did not; credit added.

Classification without the later record: NEW-EXTENSION of the Pisot local-finiteness argument (Frank–Robinson 2008), which covers tilings in the admitted hull; what is added is control of patches crossing distinct inflated seed tiles for arbitrary seeds. (a) and (c) are known/elementary, as the entry's own novelty boundary says.

## 6. Reproducibility

Pure proof; no computation.

## 7. Changes made

- cd3dd3d [Wave 53.5] State the theorem; credit Lagarias, Frank–Robinson, Baake–Moody; cite He's later Zenodo record

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` scope/credit column: "MO 516231: uniform FLC of all Ammann–Beenker iterates of arbitrary face-to-face triangle seeds, for the generated hull. Pisot contraction step: Frank–Robinson (2008, Thm 4.4); Meyer-not-pure-point example: Bernoulli lattice gas (Baake–Moody 1998). Same theorem in a later record, Z. He, Zenodo 10.5281/zenodo.25039030 (created 10 Dec 2026, 08:05 UTC, after this collection's public release)."
- `RANKING.md` blurb: "Uniform finite local complexity of Ammann–Beenker iterates from arbitrary triangle seeds (MO 516231), extending the Pisot argument of Frank–Robinson to non-admitted seeds."
- `review/ZENODO-OVERLAPS.md` row 176: PDF compared — same theorem and method (Prop. 1, Thm 2); He adds Prop. 3 and a Thue–Morse example; the entry adds explicit uniformity over seeds.
- Rank 176 looks about right (modest extension of a standard argument); no move requested.
