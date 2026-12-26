# Degree 27: the last two-column target

This is an exact integer audit and a generator for the Lean checks. It is not, on its own, a Lean verification or a closure of the complete S0047 placement.

For degree 27 the prescribed source has rows `(8,6,4,3,2,2,1,1)`. The structural theorem `FiniteCore.TwentySeven.degree_27_of_edges` in `FiniteTwentySevenEdges.lean` leaves two inputs. The first is already supplied by `FiniteCore.Pieces.Rect21.rectangle` in `FinitePair21Complete.lean`: for the degree-21 source `(8,6,4,2,1)`, the rectangular target with seven rows of length 3 occurs with both signs. The second input is the degree-27 target whose rows have thirteen 2s and one 1.

| Source degree and target | Symmetric square | Exterior square |
| --- | ---: | ---: |
| 21, rectangular donor | 1,913 | 1,928 |
| 27, two-column exception | 22,705 | 22,660 |

The numbers are multiplicities, not dimensions. For a class with cycle type `r`, put `x=χ_source(r)`, `y=χ_target(r)` and `x2=χ_source(r²)`. The audit sums `|C_r|(x² ± x2)y` over all conjugacy classes, and divides by `2n!`. It computes the integer characters by Murnaghan–Nakayama on beta numbers; no floating-point arithmetic is used. It checks every one of the 3,010 degree-27 class values against the stored sparse character (including all missing entries being zero), the source row norm, and both complete signed energies. Independently, the conjugate shape of the target is `(14,13)`: the character of that two-row representation is the difference of the permutation characters on 13- and 12-element subsets. Counting fixed subsets as unions of cycles and applying the sign twist agrees with Murnaghan–Nakayama at all 3,010 classes.

From the repository root, run `python3 formalization/optional/s0047-finite-work/middle27/audit27.py`. The two printed norms for the signed rows are those in `FiniteAtlas27Data.U`. To emit the finite Lean proof to a separate directory, run `python3 formalization/optional/s0047-finite-work/middle27/generate27.py formalization/KiwiLean/S0047 DEST/KiwiLean/S0047`. The generated theorem `FiniteAtlas27.EdgeLedger.degree_27_optimal` joins the existing 50-class positivity bound and rectangle donor. Until those generated modules pass strict kernel replay, the audit and the existing partial Lean statements are separate pieces of evidence.
