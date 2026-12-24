import KiwiLean.R404.TriangularVolumeFactorialMoment

/-! R404 VOLUME (2) at the literal real truncation scale KR.
The result is uniform in moment order, truncation radius and the
Bernoulli parameter subject only to the stated one-arm estimates at
radii no larger than the truncation radius. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical Real BigOperators

namespace KiwiLean.R404.Triangular

theorem latticeBox_eq_latticeBox_natFloor {r : ℝ} (hr : 0 ≤ r) :
    latticeBox r = latticeBox (⌊r⌋₊ : ℝ) := by
  ext x
  change (siteRadius x : ℝ) ≤ r ↔ (siteRadius x : ℝ) ≤ ⌊r⌋₊
  rw [Nat.cast_le,Nat.le_floor_iff hr]

theorem latticeVolumeMomentConstant_pos (B : ℝ) : 0 < latticeVolumeMomentConstant B := by
  have h := (by norm_num : (0 : ℝ) < 1).trans_le (volumeArmConstant_ge_one B)
  unfold latticeVolumeMomentConstant
  positivity

theorem volumePower_nonneg {m : ℕ} (hm : 0 < m) :
    0 ≤ volumeExponent*(m : ℝ)-armExponent := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  norm_num [volumeExponent,armExponent]
  linarith

/-- Raw all-order factorial bound at [K R], in the actual max-norm
lattice truncation and whole-plane connectivity convention. -/
theorem integral_truncatedVolume_pow_le_Volume2_raw {R K : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) {m : ℕ} (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) {B : ℝ} (hB : 0 ≤ B)
    (hArm : ∀ L : ℕ, 0 < L → (L : ℝ) ≤ (K*R)/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ B * (L : ℝ)^(-armExponent)) :
    (∫ ω, truncatedVolume (K*R) ω ^ m ∂siteLaw p) ≤
      (latticeVolumeMomentConstant B * K^volumeExponent)^m * (m.factorial : ℝ) *
        R^(volumeExponent*(m : ℝ)-armExponent) := by
  let M := ⌊K*R⌋₊
  have hR' : 0 < R := by linarith
  have hK' : 0 < K := by linarith
  have hKR : 1 ≤ K*R := (by simpa using mul_le_mul hK hR (by norm_num : (0 : ℝ) ≤ 1) hK'.le)
  have hM : 0 < M := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hKR)
  have hMf : (M : ℝ) ≤ K*R := Nat.floor_le (by positivity)
  have hEq : truncatedVolume (K*R) = truncatedVolume (M : ℝ) := by
    funext ω
    unfold truncatedVolume
    rw [latticeBox_eq_latticeBox_natFloor (by positivity)]
  have hA := integral_truncatedVolume_pow_le_factorial hM hm p hB
    (fun L hL hLM => hArm L hL ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((by exact_mod_cast (show L*2 ≤ M by omega) : (L : ℝ)*2 ≤ M).trans hMf)))
  rw [hEq]
  refine hA.trans ?_
  have hPow₁ := Real.rpow_le_rpow (Nat.cast_nonneg M) hMf (volumePower_nonneg hm)
  have hPow₂ := Real.rpow_le_rpow_of_exponent_le hK
    (show volumeExponent*(m : ℝ)-armExponent ≤ volumeExponent*(m : ℝ) by norm_num [armExponent])
  have hPos := latticeVolumeMomentConstant_pos B
  calc
    _ ≤ (latticeVolumeMomentConstant B)^m * (m.factorial : ℝ) *
          ((K*R)^(volumeExponent*(m : ℝ)-armExponent)) :=
      mul_le_mul_of_nonneg_left hPow₁ (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hK'.le hR'.le]
    _ ≤ (latticeVolumeMomentConstant B)^m * (m.factorial : ℝ) *
          (K^(volumeExponent*(m : ℝ)) * R^(volumeExponent*(m : ℝ)-armExponent)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow₂ (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.rpow_mul hK'.le,Real.rpow_natCast,mul_pow]
      ring

/-- Exact normalized VOLUME (2), under the explicit ordinary
finite-scale one-arm input for the literal lattice. This covers
critical and near-critical parameters whenever their corresponding
arm estimate is available on [1, KR]. -/
theorem normalized_truncatedVolume_pow_le_Volume2 {R K : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) {m : ℕ} (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) {B : ℝ} (hB : 0 ≤ B)
    (hArm : ∀ L : ℕ, 0 < L → (L : ℝ) ≤ (K*R)/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ B * (L : ℝ)^(-armExponent)) :
    R^armExponent * (∫ ω, (truncatedVolume (K*R) ω / R^volumeExponent)^m ∂siteLaw p) ≤
      (latticeVolumeMomentConstant B * K^volumeExponent)^m * (m.factorial : ℝ) := by
  let C := (latticeVolumeMomentConstant B * K^volumeExponent)^m * (m.factorial : ℝ)
  have hR' : 0 < R := by linarith
  have hInt : (∫ ω, (truncatedVolume (K*R) ω / R^volumeExponent)^m ∂siteLaw p) =
      (∫ ω, truncatedVolume (K*R) ω ^ m ∂siteLaw p)/(R^volumeExponent)^m := by
    simp_rw [div_pow,div_eq_mul_inv,integral_mul_const]
  have hPow : (R^volumeExponent)^m = R^(volumeExponent*(m : ℝ)) := by
    rw [Real.rpow_mul hR'.le,Real.rpow_natCast]
  rw [hInt]
  calc
    _ ≤ R^armExponent * ((C*R^(volumeExponent*(m : ℝ)-armExponent))/(R^volumeExponent)^m) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (integral_truncatedVolume_pow_le_Volume2_raw hR hK hm p hB hArm) (by positivity))
        (by positivity)
    _ = C := by
      rw [hPow,Real.rpow_sub hR']
      field_simp

#print axioms integral_truncatedVolume_pow_le_Volume2_raw
#print axioms normalized_truncatedVolume_pow_le_Volume2

end KiwiLean.R404.Triangular
