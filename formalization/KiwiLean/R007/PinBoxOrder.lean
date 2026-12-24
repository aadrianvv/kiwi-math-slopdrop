import KiwiLean.R007.PinBoxFactors
/-! An actual almost-sure inclusion in each direction for a finite pin box.
All comparisons are made before taking probabilities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
private theorem box_upper {x y z α β b : ℝ} (A : y ≤ b) (B : z ≤ b) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (H : x ≤ -b*(α+β)) : x+α*y+β*z ≤ 0 := by
  nlinarith only [H,mul_le_mul_of_nonneg_left A ha,mul_le_mul_of_nonneg_left B hb]
private theorem box_lower {x y z α β a : ℝ} (A : a ≤ y) (B : a ≤ z) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (H : x+α*y+β*z ≤ 0) : x ≤ -a*(α+β) := by
  nlinarith only [H,mul_le_mul_of_nonneg_left A ha,mul_le_mul_of_nonneg_left B hb]

theorem pin_box_event_order {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    (∀ᵐ w ∂P, w∈finiteGrid J T (-b) ∩ whiteBox J T a b → w∈freeGrid J T ∩ whiteBox J T a b) ∧
    (∀ᵐ w ∂P, w∈freeGrid J T ∩ whiteBox J T a b → w∈finiteGrid J T (-a) ∩ whiteBox J T a b) := by
  have S := split_countable J (T:=T) (grid T) (grid_mem hT)
  constructor
  · filter_upwards [S] with w eq
    rintro ⟨hw,box⟩
    refine ⟨?_,box⟩
    intro i
    change J (load (grid T i)) w ≤ 0
    rw [eq i]
    exact box_upper (box false).2 (box true).2 (exp_pos _).le (exp_pos _).le (hw i)
  · filter_upwards [S] with w eq
    rintro ⟨hw,box⟩
    refine ⟨?_,box⟩
    intro i
    have H := hw i
    change J (load (grid T i)) w ≤ 0 at H
    rw [eq i] at H
    exact box_lower (box false).1 (box true).1 (exp_pos _).le (exp_pos _).le H
#print axioms pin_box_event_order
end KiwiLean.R007.Gaussian
