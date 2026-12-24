import KiwiLean.S0002.PackedPhysicalFourier
import KiwiLean.S0002.PackedQBounds
import KiwiLean.S0002.HomogeneousSquare

/-! The numerical polynomial difference is a *literal* symbolic
coefficient expression. One exact packed evaluation, bounded by the AST
interpreter, identifies it on all real stereographic frame parameters. -/
namespace KiwiLean.S0002.PackedFourierIdentity
open DensePolyCertificate DensePolyInteger DensePolyBounds PackedQPolynomial PackedQBounds

def B : ℕ := 2^512
def K : ℕ := 256

lemma packed_width : width difference ≤ K := by
  rw [←difference_run]
  exact differenceE.width_le.trans (by decide +kernel)
lemma packed_mass : mass difference < B := by
  rw [←difference_run]
  exact differenceE.mass_le.trans_lt (by decide +kernel)

/-- The only large numeric kernel operation: directly evaluated integer
Laurent coefficients at a rigorously injective base. This is intentionally
a draft check until its strict replay actually succeeds. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_numeric_zero : DensePolyInteger.eval (B^K:ℕ) B difference=0 := by
  rw [Numerical.eval_difference]
  decide +kernel

theorem difference_zero (p q : ℝ) : evalPoly p q difference=0 := by
  have hw : ∀ row∈addPoly difference (scalePoly (-1) []), row.length≤K := by
    change ∀ row∈difference, row.length≤K
    intro row hr
    exact (row_width_bound _ _ hr).trans packed_width
  have hd : ∀ row∈addPoly difference (scalePoly (-1) []), ∀ z∈row,z.natAbs<B := by
    change ∀ row∈difference, ∀ z∈row,z.natAbs<B
    intro row hr z hz
    exact (digit_bound _ _ hr _ hz).trans_lt packed_mass
  have H := packed_eq_real (B:=B) (K:=K) (by decide) difference [] hw hd (by simpa using packed_numeric_zero) p q
  simpa [evalPoly] using H

end KiwiLean.S0002.PackedFourierIdentity
