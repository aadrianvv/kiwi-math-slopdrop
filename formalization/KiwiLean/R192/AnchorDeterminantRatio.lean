module

public import KiwiLean.R192.PositiveAnchorChange

@[expose] public section

/-! # The exact determinant ratio in the opposite-moment argument -/

namespace KiwiLean.R192.AnchorDeterminantRatio

open Matrix ResolventMonotonicity PositiveAnchorChange
open scoped MatrixOrder
noncomputable section
variable {n : ℕ}

theorem anchor_complement (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef) :
    1 - anchorMatrix S T 1 = (CFC.sqrt (S + T))⁻¹ * T * (CFC.sqrt (S + T))⁻¹ := by
  let P := CFC.sqrt (S + T)
  have hAT := hS.add_posSemidef hT.posSemidef
  have hp : P.PosDef := sqrt_posDef hAT
  have hp2 : P * P = S + T := sqrt_square hAT.posSemidef
  have hi := (Matrix.isUnit_iff_isUnit_det P).mp hp.isUnit
  have hI : P⁻¹ * (S + T) * P⁻¹ = 1 := by
    rw [← hp2, ← mul_assoc P⁻¹ P P, Matrix.nonsing_inv_mul _ hi, one_mul,
      Matrix.mul_nonsing_inv _ hi]
  have hB : anchorMatrix S T 1 = P⁻¹ * S * P⁻¹ := by simp [P, anchorMatrix]
  change 1 - anchorMatrix S T 1 = P⁻¹ * T * P⁻¹
  rw [hB, ← hI]
  noncomm_ring

theorem determinant_anchor_ratio (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef) :
    (anchorMatrix S T 1).det / (1 - anchorMatrix S T 1).det = S.det / T.det := by
  let P := CFC.sqrt (S + T)
  have hp : P.PosDef := sqrt_posDef (hS.add_posSemidef hT.posSemidef)
  have hn : (P⁻¹).det ≠ 0 := hp.inv.det_pos.ne'
  have hTn : T.det ≠ 0 := hT.det_pos.ne'
  have hB : anchorMatrix S T 1 = P⁻¹ * S * P⁻¹ := by simp [P, anchorMatrix]
  rw [anchor_complement S T hS hT, hB]
  change (P⁻¹ * S * P⁻¹).det / (P⁻¹ * T * P⁻¹).det = _
  simp only [Matrix.det_mul]
  field_simp

theorem determinant_anchor_product (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef) :
    (anchorMatrix S T 1 * (1 - anchorMatrix S T 1)⁻¹).det = S.det / T.det := by
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← div_eq_mul_inv, determinant_anchor_ratio S T hS hT]

end
end KiwiLean.R192.AnchorDeterminantRatio
