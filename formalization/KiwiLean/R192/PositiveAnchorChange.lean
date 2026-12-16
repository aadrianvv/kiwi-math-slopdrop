module

public import KiwiLean.R192.MatrixAnchorChange

@[expose] public section

/-! # Existence of the actual orthogonal anchor for positive real matrices -/

namespace KiwiLean.R192.PositiveAnchorChange

open Matrix ResolventMonotonicity MatrixReweightComposition MatrixAnchorChange
open scoped MatrixOrder
noncomputable section
variable {n : ℕ}

theorem sqrt_square {X : Mat n} (h : X.PosSemidef) : CFC.sqrt X * CFC.sqrt X = X := by
  simpa only [pow_two] using CFC.sq_sqrt X (ha := h.nonneg)

theorem sqrt_posDef {X : Mat n} (h : X.PosDef) : (CFC.sqrt X).PosDef := by
  have hpos : (CFC.sqrt X).PosSemidef := (CFC.sqrt_nonneg X).posSemidef
  apply hpos.posDef_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  rw [← sqrt_square h.posSemidef, Matrix.det_mul] at hd
  exact isUnit_of_mul_isUnit_left hd

def anchorMatrix (S T : Mat n) (r : ℝ) : Mat n :=
  (CFC.sqrt (S + r • T))⁻¹ * S * (CFC.sqrt (S + r • T))⁻¹

theorem anchor_mem_interval (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef)
    {r : ℝ} (hr : 0 < r) : 0 ≤ anchorMatrix S T r ∧ anchorMatrix S T r ≤ 1 := by
  let A := S + r • T
  let P := CFC.sqrt A
  have hT' : (r • T).PosSemidef := hT.posSemidef.smul hr.le
  have ha : A.PosDef := hS.add_posSemidef hT'
  have hp := sqrt_posDef ha
  have hpSquare : P * P = A := sqrt_square ha.posSemidef
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hL := Matrix.mul_nonsing_inv _ hi
  have hR := Matrix.nonsing_inv_mul _ hi
  have ht : (P⁻¹)ᴴ = P⁻¹ := hp.inv.isHermitian
  change 0 ≤ P⁻¹ * S * P⁻¹ ∧ P⁻¹ * S * P⁻¹ ≤ 1
  refine ⟨?_, Matrix.le_iff.mpr ?_⟩
  · exact (ht ▸ hS.posSemidef.conjTranspose_mul_mul_same (P⁻¹)).nonneg
  · have h_one : P⁻¹ * A * P⁻¹ = 1 := by rw [← hpSquare, ← mul_assoc P⁻¹ P P, hR, one_mul, hL]
    have he : 1 - P⁻¹ * S * P⁻¹ = P⁻¹ * (r • T) * P⁻¹ := by
      rw [← h_one, ← sub_mul, ← mul_sub]
      congr 2
      change S + r • T - S = r • T
      abel
    rw [he]
    simpa only [ht] using hT'.conjTranspose_mul_mul_same (P⁻¹)

theorem actual_anchor {r : ℝ} (hr : 0 < r) (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef) :
    ∃ O : Mat n, O * Oᵀ = 1 ∧
      O * reweight r (anchorMatrix S T 1) * Oᵀ = anchorMatrix S T r := by
  by_cases h : r = 1
  · subst r
    exact ⟨1, by simp, by simp [reweight]⟩
  let P := CFC.sqrt (S + T)
  let Q := CFC.sqrt (S + r • T)
  let B := anchorMatrix S T 1
  let Z := CFC.sqrt (denominator r B)
  have hp : (S + T).PosDef := hS.add_posSemidef hT.posSemidef
  have hq : (S + r • T).PosDef := hS.add_posSemidef (hT.posSemidef.smul hr.le)
  have hP : P.PosDef := sqrt_posDef hp
  have hQ : Q.PosDef := sqrt_posDef hq
  obtain ⟨hb0, hb1⟩ := anchor_mem_interval S T hS hT zero_lt_one
  have hz : (denominator r B).PosDef := denominator_positive hr hb0 hb1
  have hZ : Z.PosDef := sqrt_posDef hz
  have hb : P * B * P = S := by
    have isup := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
    have hb' : B = P⁻¹ * S * P⁻¹ := by simp [B, P, anchorMatrix]
    rw [hb']
    calc
      _ = (P * P⁻¹) * S * (P⁻¹ * P) := by simp only [mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ isup, Matrix.nonsing_inv_mul _ isup, one_mul, mul_one]
  exact ⟨Q⁻¹ * P * Z, anchor_change hr h hP hQ hZ (sqrt_square hp.posSemidef)
    (sqrt_square hq.posSemidef) hb hb0 hb1 (sqrt_square hz.posSemidef)⟩

/-- Both substitutions from equation (4) use the very same orthogonal matrix. -/
theorem actual_anchor_all {r : ℝ} (hr : 0 < r) (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef) :
    ∃ O : Mat n, O * Oᵀ = 1 ∧
      O * reweight r (anchorMatrix S T 1) * Oᵀ = anchorMatrix S T r ∧
      ∀ s : ℝ, 0 < s →
        reweight (s / r) (anchorMatrix S T r) =
          O * reweight s (anchorMatrix S T 1) * Oᵀ := by
  obtain ⟨O, hO, hfirst⟩ := actual_anchor hr S T hS hT
  have hback : Oᵀ * O = 1 := by
    have hOt : Oᵀ⁻¹ = O := Matrix.inv_eq_left_inv hO
    have hunit : IsUnit Oᵀ.det := Matrix.isUnit_det_of_left_inverse hO
    calc
      Oᵀ * O = Oᵀ * Oᵀ⁻¹ := congrArg (fun Z : Mat n => Oᵀ * Z) hOt.symm
      _ = 1 := Matrix.mul_nonsing_inv Oᵀ hunit
  refine ⟨O, hO, hfirst, ?_⟩
  intro s hs
  have hsr := div_pos hs hr
  obtain ⟨hb0, hb1⟩ := anchor_mem_interval S T hS hT zero_lt_one
  obtain ⟨hc0, hc1⟩ := anchor_mem_interval S T hS hT hr
  obtain ⟨hd0, hd1⟩ := reweight_mem_interval hr hb0 hb1
  have hchange := reweight_conjugation hsr O Oᵀ hd0 hd1 (hfirst.symm ▸ hc0) (hfirst.symm ▸ hc1) hO hback
  rw [hfirst, reweight_comp hsr hr hb0 hb1, div_mul_cancel₀ s hr.ne'] at hchange
  exact hchange

end
end KiwiLean.R192.PositiveAnchorChange
