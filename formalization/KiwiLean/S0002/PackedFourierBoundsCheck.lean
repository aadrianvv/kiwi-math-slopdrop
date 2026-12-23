import KiwiLean.S0002.PackedPhysicalFourier
import KiwiLean.S0002.PackedQBounds
import KiwiLean.S0002.HomogeneousSquare

/-! The numerical polynomial difference is a *literal* symbolic
coefficient expression. One exact packed evaluation, bounded by the AST
interpreter, identifies it on all real stereographic frame parameters. -/
namespace KiwiLean.S0002.PackedFourierBoundsCheck
set_option exponentiation.threshold 10000000
open DensePolyCertificate DensePolyInteger DensePolyBounds PackedQPolynomial PackedQBounds

def B : ℕ := 2^512
def K : ℕ := 256

set_option exponentiation.threshold 10000000 in
set_option maxHeartbeats 0 in
lemma packed_width : width difference ≤ K := by
  rw [←difference_run]
  exact differenceE.width_le.trans (by decide +kernel)
set_option exponentiation.threshold 10000000 in
set_option maxHeartbeats 0 in
lemma packed_mass : mass difference < B := by
  rw [←difference_run]
  exact differenceE.mass_le.trans_lt (by decide +kernel)


#print axioms packed_width
#print axioms packed_mass
end KiwiLean.S0002.PackedFourierBoundsCheck
