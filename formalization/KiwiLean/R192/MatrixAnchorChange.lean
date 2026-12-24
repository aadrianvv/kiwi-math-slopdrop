module

public import KiwiLean.R192.MatrixReweightComposition
public import KiwiLean.R192.MixedDiscriminantNormalized

@[expose] public section

/-! # The simultaneous orthogonal coordinate change at a fixed anchor -/

namespace KiwiLean.R192.MatrixAnchorChange

open Matrix ResolventMonotonicity MatrixReweightComposition
open scoped MatrixOrder
noncomputable section
variable {n : ℕ}

private theorem detUnit {X : Mat n} (h : X.PosDef) : IsUnit X.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit

theorem commute_denominator_root {r : ℝ} (hr : r ≠ 1) (B Z : Mat n)
    (hZ : Z * Z = denominator r B) : Commute Z B := by
  have hz : Z * denominator r B = denominator r B * Z := by rw [← hZ, Matrix.mul_assoc]
  rw [denominator, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, mul_one, one_mul, add_right_inj] at hz
  have hs : (1 - r : ℝ) ≠ 0 := sub_ne_zero.mpr (fun e => hr e.symm)
  show Z * B = B * Z
  replace hz := congrArg (fun M : Mat n => (1 - r : ℝ)⁻¹ • M) hz
  simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using hz

theorem root_reweight_sandwich {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) {B Z : Mat n}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hZ : Z * Z = denominator r B) (hZp : Z.PosDef) :
    Z * reweight r B * Z = B := by
  have hcomm : Z * B = B * Z := commute_denominator_root hne B Z hZ
  have iz := detUnit hZp
  rw [reweight_eq_fraction hr hB0 hB1, ← hZ, Matrix.mul_inv_rev]
  calc
    _ = (Z * B * Z⁻¹) * (Z⁻¹ * Z) := by simp only [mul_assoc]
    _ = _ := by
      rw [hcomm, Matrix.nonsing_inv_mul _ iz, mul_one, Matrix.mul_nonsing_inv_cancel_right _ _ iz]

theorem denominator_sandwich {r : ℝ} {S T P Q B : Mat n}
    (hP : P * P = S + T) (hQ : Q * Q = S + r • T) (hB : P * B * P = S) :
    P * denominator r B * P = Q * Q := by
  rw [denominator, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, mul_one, hP, hB, hQ]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem hermitian_real_transpose {A : Mat n} (h : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

theorem anchor_change {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) {S T P Q B Z : Mat n}
    (hPp : P.PosDef) (hQp : Q.PosDef) (hZp : Z.PosDef)
    (hP : P * P = S + T) (hQ : Q * Q = S + r • T)
    (hB : P * B * P = S) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hZ : Z * Z = denominator r B) :
    let O := Q⁻¹ * P * Z
    O * Oᵀ = 1 ∧ O * reweight r B * Oᵀ = Q⁻¹ * S * Q⁻¹ := by
  dsimp only
  have it : (Q⁻¹)ᵀ = Q⁻¹ := hermitian_real_transpose hQp.inv.isHermitian
  have pt := hermitian_real_transpose hPp.isHermitian
  have zt := hermitian_real_transpose hZp.isHermitian
  have hO : (Q⁻¹ * P * Z)ᵀ = Z * P * Q⁻¹ := by simp only [Matrix.transpose_mul, it, pt, zt, mul_assoc]
  rw [hO]
  have hden : P * (Z * Z) * P = Q * Q := hZ ▸ denominator_sandwich hP hQ hB
  have hloc := root_reweight_sandwich hr hne hB0 hB1 hZ hZp
  constructor
  · calc
      _ = Q⁻¹ * (P * (Z * Z) * P) * Q⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [hden, ← mul_assoc Q⁻¹ Q Q, Matrix.nonsing_inv_mul _ (detUnit hQp),
          one_mul, Matrix.mul_nonsing_inv _ (detUnit hQp)]
  · calc
      _ = Q⁻¹ * (P * (Z * reweight r B * Z) * P) * Q⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [hloc, hB]

end
end KiwiLean.R192.MatrixAnchorChange
