# Degree 27: the last two-column target

This is an exact integer audit and a generator for the Lean checks. It is not, on its own, a Lean verification or a closure of the complete S0047 placement.

For degree 27 the prescribed source has rows `(8,6,4,3,2,2,1,1)`. The structural theorem `FiniteCore.TwentySeven.degree_27_of_edges` in `FiniteTwentySevenEdges.lean` leaves two inputs. The first is already supplied by `FiniteCore.Pieces.Rect21.rectangle` in `FinitePair21Complete.lean`: for the degree-21 source `(8,6,4,2,1)`, the rectangular target with seven rows of length 3 occurs with both signs. The second input is the degree-27 target whose rows have thirteen 2s and one 1.

| Source degree and target | Symmetric square | Exterior square |
| --- | ---: | ---: |
| 21, rectangular donor | 1,913 | 1,928 |
| 27, two-column exception | 22,705 | 22,660 |

The numbers are multiplicities, not dimensions. For a class with cycle type `r`, put `x=χ_source(r)`, `y=χ_target(r)` and `x2=χ_source(r²)`. The audit sums `|C_r|(x² ± x2)y` over all conjugacy classes, and divides by `2n!`. It computes the integer characters by Murnaghan–Nakayama on beta numbers; no floating-point arithmetic is used. It checks every one of the 3,010 degree-27 class values against the stored sparse character (including all missing entries being zero), the source row norm, and both complete signed energies. Independently, the conjugate shape of the target is `(14,13)`: the character of that two-row representation is the difference of the permutation characters on 13- and 12-element subsets. Counting fixed subsets as unions of cycles and applying the sign twist agrees with Murnaghan–Nakayama at all 3,010 classes.

From the repository root, run `python3 formalization/optional/s0047-finite-work/middle27/audit27.py`. The two printed norms for the signed rows are those in `FiniteAtlas27Data.U`. To emit the finite Lean proof to a separate directory, run `python3 formalization/optional/s0047-finite-work/middle27/generate27.py formalization/KiwiLean/S0047 DEST/KiwiLean/S0047`. The generated theorem `FiniteAtlas27.EdgeLedger.degree_27_optimal` joins the existing 50-class positivity bound and rectangle donor. Until those generated modules pass strict kernel replay, the audit and the existing partial Lean statements are separate pieces of evidence.

## A smaller dimension-only certificate

Let (N=n!), let (w_r) be the size of class (r), and write (y_r) for the target character. Group the twisted summands at their image under squaring: (w_s b_s=\sum_{r^2=s}w_r y_r). The coefficients (b_s) are integers because conjugate permutations have equinumerous square-root fibres, with the same target character on corresponding roots. If the irreducible source has character (x), row orthogonality and weighted Cauchy–Schwarz give

\[
 \left|\sum_r w_r x_{r^2} y_r\right|^2\le N\sum_s w_s b_s^2.
\]

For a self-conjugate source the character vanishes on odd classes, by the transpose/sign identity. If (d=x_1) and (L) is the smallest target value on nonidentity even classes, the ordinary correlation is at least (K=d^2(y_1-L)+NL). Thus (K>0) and (K^2>N\sum_s w_s b_s^2) certify both signs. The kernel-checked finite weighted inequality is `TargetSquareFibers.both_signs`; the subsequent application to this particular character row is, at this checkpoint, a separate exact integer audit.

Here (d=12760912164000), (y_1=2674440), (L=-25194), (K/N=3671141018441/241864704), and (\sum_s w_s b_s^2/N=148238). The twisted multiplicity difference is an integer of absolute value at most 385. This proves that each signed multiplicity is at least **7,397**, using **no source character beyond its dimension and self-conjugacy**. The full computation above gives their exact values. `target_fiber.py` reproduces the smaller certificate and works for other shapes; failing this sufficient test is not a counterexample.
