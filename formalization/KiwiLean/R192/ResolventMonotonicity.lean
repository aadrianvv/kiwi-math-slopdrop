module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Operator monotonicity for the fractional-linear matrix reweighting -/

namespace KiwiLean.R192.ResolventMonotonicity

open Matrix
open scoped MatrixOrder
set_option maxHeartbeats 750000
noncomputable section
variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def denominator (r : ℝ) (X : Mat n) : Mat n := r • 1 + (1 - r) • X

def reweight (r : ℝ) (X : Mat n) : Mat n :=
  if r = 1 then X else (1 - r)⁻¹ • (1 - r • (denominator r X)⁻¹)

theorem denominator_positive {r : ℝ} (hr : 0 < r) {X : Mat n}
    (hx : 0 ≤ X) (hx' : X ≤ 1) : (denominator r X).PosDef := by
  rcases le_or_gt r 1 with h | h
  · have hI : (r • (1 : Mat n)).PosDef := by
      have he : r • (1 : Mat n) = Matrix.diagonal (fun _ : Fin n => r) := by
        apply Matrix.ext
        intro i j
        by_cases hij : i = j <;> simp [hij, Matrix.smul_apply]
      rw [he, Matrix.posDef_diagonal_iff]
      exact fun _ => hr
    exact hI.add_posSemidef (Matrix.PosSemidef.smul hx.posSemidef (sub_nonneg.mpr h))
  · have heq : denominator r X = 1 + (r - 1) • (1 - X) := by
      unfold denominator
      apply Matrix.ext
      intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.PosSemidef.smul (Matrix.le_iff.mp hx') (sub_nonneg.mpr h.le))

private theorem inv_reverse {A B : Mat n} (h : A ≤ B) (ha : A.PosDef) (hb : B.PosDef) :
    B⁻¹ ≤ A⁻¹ := by
  let D := B - A
  have hD : D.PosSemidef := Matrix.le_iff.mp h
  have hLA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)
  have hRA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)
  have hLB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hb.isUnit)
  have hRB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det B).mp hb.isUnit)
  have hmid : 1 + A⁻¹ * D = A⁻¹ * B := by
    simp [D, mul_sub, hRA]
  have heq : A⁻¹ - B⁻¹ = B⁻¹ * D * B⁻¹ + (B⁻¹ * D) * A⁻¹ * (D * B⁻¹) := by
    symm
    calc
      _ = (B⁻¹ * D) * (1 + A⁻¹ * D) * B⁻¹ := by noncomm_ring
      _ = (B⁻¹ * D) * A⁻¹ := by rw [hmid]; simp [mul_assoc, hLB]
      _ = _ := by rw [show D = B - A from rfl, mul_sub, sub_mul, hRB, mul_assoc, hLA]; simp
  apply Matrix.le_iff.mpr
  rw [heq]
  have hbInv : (B⁻¹)ᴴ = B⁻¹ := hb.inv.isHermitian
  have hDC : Dᴴ = D := hD.isHermitian
  have hp := hD.conjTranspose_mul_mul_same (B⁻¹)
  have hq := ha.inv.posSemidef.conjTranspose_mul_mul_same (D * B⁻¹)
  rw [hbInv] at hp
  rw [Matrix.conjTranspose_mul, hbInv, hDC] at hq
  exact hp.add hq

theorem reweight_mono {r : ℝ} (hr : 0 < r) {X Y : Mat n}
    (hx : 0 ≤ X) (hxy : X ≤ Y) (hy : Y ≤ 1) :
    reweight r X ≤ reweight r Y := by
  by_cases h : r = 1
  · simpa [reweight, h] using hxy
  simp only [reweight, ite_eq_right h]
  have px := denominator_positive hr hx (hxy.trans hy)
  have py := denominator_positive hr (hx.trans hxy) hy
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hc : 0 ≤ 1 - r := sub_nonneg.mpr hlt.le
    have hD : denominator r X ≤ denominator r Y :=
      add_le_add_right (smul_le_smul_of_nonneg_left hxy hc) (r • (1 : Mat n))
    have hi := inv_reverse hD px py
    have hn := sub_le_sub_left (smul_le_smul_of_nonneg_left hi hr.le) (1 : Mat n)
    exact smul_le_smul_of_nonneg_left hn (inv_nonneg.mpr hc)
  · have hc : 1 - r ≤ 0 := sub_nonpos.mpr hgt.le
    have hD : denominator r Y ≤ denominator r X :=
      add_le_add_right (smul_le_smul_of_nonpos_left hxy hc) (r • (1 : Mat n))
    have hi := inv_reverse hD py px
    have hn := sub_le_sub_left (smul_le_smul_of_nonneg_left hi hr.le) (1 : Mat n)
    exact smul_le_smul_of_nonpos_left hn (inv_nonpos.mpr hc)

theorem reweight_eq_fraction {r : ℝ} (hr : 0 < r) {X : Mat n} (hx : 0 ≤ X) (hx' : X ≤ 1) :
    reweight r X = X * (denominator r X)⁻¹ := by
  by_cases h : r = 1
  · subst r
    simp [reweight, denominator]
  · have hsr : (1 - r : ℝ) ≠ 0 := sub_ne_zero.mpr (fun e => h e.symm)
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (denominator_positive hr hx hx').isUnit
    have hi := Matrix.mul_nonsing_inv _ hd
    have hi' : (1 - r) • (X * (denominator r X)⁻¹) = 1 - r • (denominator r X)⁻¹ := by
      conv_lhs at hi => rw [denominator, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hi)
    rw [reweight, ite_eq_right h, ← hi', smul_smul, inv_mul_cancel₀ hsr, one_smul]

theorem reweight_zero {r : ℝ} (hr : 0 < r) : reweight r (0 : Mat n) = 0 := by
  have h01 : (0 : Mat n) ≤ 1 := Matrix.PosDef.one.posSemidef.nonneg
  rw [reweight_eq_fraction hr le_rfl h01, zero_mul]

theorem reweight_one {r : ℝ} (hr : 0 < r) : reweight r (1 : Mat n) = 1 := by
  have h01 : (0 : Mat n) ≤ 1 := Matrix.PosDef.one.posSemidef.nonneg
  have hd : denominator r (1 : Mat n) = 1 := by
    rw [denominator, ← add_smul, add_sub_cancel, one_smul]
  rw [reweight_eq_fraction hr h01 le_rfl, hd, inv_one, mul_one]

theorem reweight_mem_interval {r : ℝ} (hr : 0 < r) {X : Mat n} (hx : 0 ≤ X) (hx' : X ≤ 1) :
    0 ≤ reweight r X ∧ reweight r X ≤ 1 := by
  constructor
  · simpa only [reweight_zero hr] using reweight_mono hr le_rfl hx hx'
  · simpa only [reweight_one hr] using reweight_mono hr hx hx' le_rfl

end
end KiwiLean.R192.ResolventMonotonicity
