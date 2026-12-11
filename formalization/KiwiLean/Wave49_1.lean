import KiwiLean.PavingExtremal.Wave49_1Roundtrip

/-! Wave 49.1: finite rank-r coloopless paving matroids on the whole ground
type. The minimum and its equality cases are checked at large order, together
with all-order rank three, the fixed-largest-line refinement, and the rank-four
packing value. Both directions of the hyperplane presentation are checked
against Mathlib's Matroid, including the bases and the hyperplane round trip. -/

#print axioms KiwiLean.Wave49_1.mem_fromMatroid_bases
#print axioms KiwiLean.Wave49_1.isBase_toMatroid
#print axioms KiwiLean.Wave49_1.matroid_roundtrip_blocks
#print axioms KiwiLean.Wave49_1.actual_min_and_attained
#print axioms KiwiLean.Wave49_1.minimizing_structure
#print axioms KiwiLean.Wave49_1.nonbases_two_outside
#print axioms KiwiLean.Wave49_1.rank3_optimum_structure
#print axioms KiwiLean.Wave49_1.rank3_optimum_attained
#print axioms KiwiLean.Wave49_1.rank3_optimum_unique
#print axioms KiwiLean.Wave49_1.fixed_line_lower
#print axioms KiwiLean.Wave49_1.equality_two_lines
#print axioms KiwiLean.Wave49_1.actual_fixed_line
#print axioms KiwiLean.Wave49_1.rank3_packing_convention
#print axioms KiwiLean.Wave49_1.rank4_packing_upper
#print axioms KiwiLean.Wave49_1.rank4_packing_attained
