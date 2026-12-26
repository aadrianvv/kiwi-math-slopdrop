import KiwiLean.R007.CausalRealization
import KiwiLean.R007.SteeringPulse
import KiwiLean.P4a.OneNoise
import KiwiLean.P4a.DipCover

/-! A Cameron--Martin perturbation in the actual single driving channel which
leaves both full endpoint states unchanged, not just their first coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real KiwiLean.P4a
open scoped RealInnerProductSpace
theorem causal_dip {T : ℝ} (hT : 0 < T) (s : ℝ) :
    ∃ b : KiwiLean.P4a.Driving, Dip T (dipReadout T) ∧
      (∀ i, ⟪(hidden i).load s,b⟫ = 0) ∧
      (∀ i, ⟪(hidden i).load (s+T),b⟫ = 0) ∧
      ∀ x ∈ Icc 0 T, ⟪(hidden 0).load (s+x),b⟫ = dipReadout T x := by
  let w := dipDrive T
  have hw : Continuous w := dipDrive_cont T
  let b := oneNoise s T hw
  have H (i : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 T) :
      ⟪(hidden i).load (s+x),b⟫ = ∫ y in 0..x, pulse i (x-y) * w y := by
    simpa [b,hidden,coordPulse] using oneNoise_integral (hidden i) s hw hx
  have out {x : ℝ} (hx : x ∈ Icc 0 T) :
      ⟪(hidden 0).load (s+x),b⟫ = dipReadout T x := by
    rw [H _ hx]
    simpa [pulse,w] using position_drive T x
  refine ⟨b, ⟨by unfold dipReadout hump; fun_prop, by simp [dipReadout,hump],
    by simp [dipReadout,hump], dipReadout_nonpos T, fun _ h => dipReadout_neg h⟩,
    ?_, ?_, fun _ h => out h⟩
  · intro i
    simpa using H i (left_mem_Icc.mpr hT.le)
  · intro i
    have q : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
    rcases q i with rfl | rfl
    · simpa [dipReadout,hump] using out (right_mem_Icc.mpr hT.le)
    rw [H _ (right_mem_Icc.mpr hT.le)]
    change (∫ y in 0..T, (2 * velocity (T-y) - position (T-y)) * w y) = 0
    have V : Continuous (fun y => velocity (T-y) * w y) := by
      unfold velocity; fun_prop
    have P : Continuous (fun y => position (T-y) * w y) := by
      unfold position velocity; fun_prop
    simp_rw [sub_mul,mul_assoc]
    rw [intervalIntegral.integral_sub ((V.const_mul _).intervalIntegrable _ _)
      (P.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      show (∫ y in 0..T,velocity (T-y)*w y) = _ from velocity_drive T T,
      show (∫ y in 0..T,position (T-y)*w y) = _ from position_drive T T]
    simp [dipReadout,hump,humpD]
#print axioms causal_dip
end KiwiLean.R007.Gaussian
