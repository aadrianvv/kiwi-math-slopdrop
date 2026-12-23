# Finite split-square certificate: checkpoint (not the all-degree theorem)

The row calculation concerns literal complex Specht modules in the OAI model. The two sectors
are the ±1 eigenspaces of tensor swap, not abstract spaces provisionally named "symmetric" and
"exterior". Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every recorded
compile uses `-j1 -DwarningAsError=true --error=hasSorry`. No `native_decide` is used.

* The exact class numerator equals twice the factorial times the actual signed Hom dimension.
  The prefix criterion uses integral weighted Cauchy–Schwarz and genuine irreducible-character
  orthogonality. Direct integer witnesses are available in all 55 degrees for size and
  self-conjugacy; do not mistake those two facts for a verification of their complete spectra.
* A Murnaghan–Nakayama successor is reconstructed from its two endpoint rows, at most one
  endpoint per starting row. The partial-table verifier checks every child of every value that it
  uses; a missing child is never interpreted as zero. Literal degree-ten arithmetic is separated
  from its identification with actual Specht characters. The receipt gives the exact units.
* Degree ten is fully proved for the literal single source `[4,3,2,1]`, not merely verified arithmetic. `degree_ten_optimal_split_square` quantifies over every actual complex Specht tableau. `degree_ten_signed_spectrum` also states every signed outcome and the four exterior zeros. `staircase_four_two_row_signed` supplies both signs on `(7,3)` and `(5,5)` for every source and target tableau. The arbitrary-degree bridge is `mnRows_eq_OAI_character`, via an explicitly nonzero equivariant map of polytabloids and scalar extension.
* Degree eleven is fully proved for the prescribed source `[4,3,3,1]`, on all 56 targets. `degree_11_optimal_split_square` certifies the literal Hom dimensions using 357 compressed target-prefix character inputs rather than all 3136 entries.
* The mixed finite/infinite proof `all_large_two_row_boundary` proves the exact symmetric/exterior pattern with the prescribed enlarged staircase for every degree at least 65, restricted to shapes of at most two rows. `staircase_two_row_boundary` additionally works at all triangular levels m≥8 with any source tableau, using exact rectangle seed multiplicities 1 for degree 8 and 12.
* The stronger `all_large_four_row_boundary` proves that every shape of height at most four lies in the symmetric square of the prescribed source for every n≥65; the exterior sector is present exactly when the height or the second row has size at least three. Its independent degree-12 seeds on source `[6,4,2]` certify the genuine ranks (9,2) and (2,5).
* `replay-finite.py --check-only TERMINAL` audits the exact local dependency source hashes. `lake env python3 optional/s0047-finite-work/replay-finite.py --out NEW_OUT --deps STRUCTURAL_OUT --deps TAUCETI_OUT TERMINAL` also recompiles and checks the exported axioms. The named dependency roots must be built from their separate pinned sources first.
* A second signed-Hom test needs only classes moving at most K letters in the source, with an
  optional still smaller prefix in the target. For unread ordinary values use the factorial
  centralizer envelope and row Parseval energy; the twisted trace has a uniform square-map norm
  bound. This is a sufficient criterion, not a claim that every target meets a single cutoff.
* The selected TauCeti character and hook-length source closure comprises 217 modules. To
  reconstruct, run `python3 reconstruct-tauceti.py TARGET [--upstream PINNED_CHECKOUT]`.
  Both original and ported hashes are checked. The exact strict subset at this checkpoint is
  listed in TAUCETI-STRICT-RECEIPTS.json: all 217 exact sources now pass, including the actual rational/complex Specht character and hook-length theorems. The OAI dependency is separately pinned in the S0047 structural port.
* The C++ files are **independent exact-integer diagnostics, not Lean proof terms**. Build with
  `c++ -O3 -std=c++20 diagnostic-exact.cpp -lgmpxx -lgmp -o diagnostic` and pass a
  comma-separated source partition. The degree-64 record checks all 1,741,630 partitions and
  all 3,483,256 required signed positives using 94,587,162 joint class inspections. Scores for
  ordering class tests do not decide any inequality. All signs and bounds use integers.
  Arithmetic counts, data provenance, and strict representation-theoretic endpoints are distinct.

* `diagnostic-marked-tails.py 8 64` tests precisely the 134 labels within eight boxes of a row
  or column for the prescribed degree-64 source. It computes both signed ranks by marking cycles,
  removing just their rim hooks and taking Specht orthogonality or the relevant Frobenius–Schur
  sign on the remaining letters. The script cross-checks its answers against exhaustive class
  sums in degrees at most 12. This is a separate numerical diagnostic, not yet a full formalization
  of the character-polynomial expansion.

* `diagnostic-two-row-atlas.py` independently checks 1,953 labelled outcomes on the 55 specified sources by 4,338 signed semigroup edges, 384 trivial constituents, and 134 nontrivial exact integer leaves (all of degree at most 14). The included compressed JSON is explicitly a numerical decomposition audit; it is not counted as a complete Lean endpoint for the 55 degrees.

No full ranked badge is justified by this partial checkpoint.
