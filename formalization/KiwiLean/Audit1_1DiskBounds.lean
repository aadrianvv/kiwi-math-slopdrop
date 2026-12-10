module

public import KiwiLean.Audit1_1Disk
public import KiwiLean.Audit1_1Hankel
public import KiwiLean.Audit1_1Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Per-frequency Hankel approximation of the concrete disk-transform formula. -/

@[expose] public section
namespace KiwiLean.Audit1_1
open Real

theorem disk_hankel (hJ : HankelRealRemainder realBesselJ) {j n : ℕ} {ρ : ℝ}
    (hj : 1 ≤ j) (hj' : j ≤ 4) (hz : 150 ≤ diskArgument n ρ) :
    ∃ E : ℝ, |E| < 1/10 ∧
      diskTransform j n ρ = radialBesselEnvelope j ((n:ℝ)+1/4) ρ *
        (cos (hankelPhase (j+1) (diskArgument n ρ)) + E) := by
  obtain ⟨E,hE,he⟩ := hankel_error_of_real_remainders hJ (ν := j+1) (by omega) (by omega) hz
  refine ⟨E,hE,?_⟩
  rw [diskTransform,he]
  unfold radialBesselEnvelope diskArgument
  ring

theorem signed_disk_error (hJ : HankelRealRemainder realBesselJ) {j n : ℕ} {ρ : ℝ}
    (hj : 1 ≤ j) (hj' : j ≤ 4) (hρ : 0 < ρ) (hz : 150 ≤ diskArgument n ρ) :
    ∃ E : ℝ, |E| < 1/10 ∧
      diskTransform j n ρ / 2^(j+1) =
        (fourierC j*momentScale n (2*j+1)*ρ^(-((j:ℝ)+3/2))) *
        (cos (hankelPhase (j+1) (diskArgument n ρ)) + E) := by
  obtain ⟨E,hE,he⟩ := disk_hankel hJ hj hj' hz
  refine ⟨E,hE,?_⟩
  rw [he, ← radialBesselEnvelope_neg_one j n hρ]
  ring

private theorem abs_cos_add_le {u E : ℝ} (hE : |E| < 1/10) :
    |cos u + E| ≤ 1.1 :=
  (abs_add_le ..).trans (by linarith [Real.abs_cos_le_one u])

theorem signed_disk_bound (hJ : HankelRealRemainder realBesselJ) {j n : ℕ} {ρ : ℝ}
    (hj : 1 ≤ j) (hj' : j ≤ 4) (hρ : 0 < ρ) (hz : 150 ≤ diskArgument n ρ) :
    |diskTransform j n ρ / 2^(j+1)| ≤
      (1.1*fourierC j*momentScale n (2*j+1))*ρ^(-((j:ℝ)+3/2)) := by
  obtain ⟨E,hE,he⟩ := signed_disk_error hJ hj hj' hρ hz
  have hA := mul_nonneg (mul_nonneg (fourierC_pos j).le (momentScale_nonneg n (2*j+1)))
    (Real.rpow_nonneg hρ.le (-((j:ℝ)+3/2)))
  rw [he,abs_mul,abs_of_nonneg hA]
  calc
    _ ≤ _ * 1.1 := mul_le_mul_of_nonneg_left (abs_cos_add_le hE) hA
    _ = _ := by ring

theorem imag_disk_bound (hJ : HankelRealRemainder realBesselJ) {n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hz : 150 ≤ diskArgument n ρ) :
    |diskTransform 1 n ρ / 8| ≤
      (1.1*z₂^3/(8*π^2)*momentScale n 3)*ρ^(-(5/2:ℝ)) := by
  obtain ⟨E,hE,he⟩ := disk_hankel hJ (j:=1) (by decide) (by decide) hz
  have h := radialBesselEnvelope_imag n hρ
  rw [he,mul_div_right_comm, h,abs_mul]
  have hz₂ : 0 ≤ z₂ := sqrt_nonneg _
  have hs := momentScale_nonneg n 3
  have hA : 0 ≤ z₂^3/(8*π^2)*momentScale n 3*ρ^(-(5/2:ℝ)) := by positivity
  rw [abs_of_nonneg hA]
  calc
    _ ≤ _ * 1.1 := mul_le_mul_of_nonneg_left (abs_cos_add_le hE) hA
    _ = _ := by ring

#print axioms signed_disk_error
#print axioms imag_disk_bound
end KiwiLean.Audit1_1
