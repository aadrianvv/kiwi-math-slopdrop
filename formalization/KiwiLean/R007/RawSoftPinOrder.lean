import KiwiLean.R007.PinBoxes
/-! Squeezing a genuine arbitrary nonconstant barrier under exterior pins;
holds simultaneously for any countable test grid, without mesh regularity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem soft_pin_event_order {T e : ℝ} (t k : ι → ℝ) (ht : ∀ i,t i∈Icc 0 T) :
    let A := fun d : ℝ => {w | ∀ i,J (interior T (t i)) w ≤ k i+d*boxWall T (t i)}
    let E := {w | ∀ i,J (load (t i)) w ≤ k i}
    let B := whiteBox J T 0 e
    ∀ᵐ w ∂P, (w ∈ A (-e) ∩ B → w ∈ E ∩ B) ∧ (w∈ E ∩ B → w ∈ A 0 ∩ B) := by
  intro A E B
  filter_upwards [split_countable J t ht] with x s
  constructor
  · rintro ⟨m,box⟩
    refine ⟨?_,box⟩
    intro i
    change J (load (t i)) x ≤ k i
    rw [s i]
    have m' := m i
    change J (interior T (t i)) x ≤ k i+-e*(exp (-(t i)/2)+exp (-(T-t i)/2)) at m'
    have h₁ := mul_le_mul_of_nonneg_left (box false).2 (exp_pos (-(t i)/2)).le
    have h₂ := mul_le_mul_of_nonneg_left (box true).2 (exp_pos (-(T-t i)/2)).le
    change exp (-(t i)/2)*J beginNoise x ≤ _ at h₁
    change exp (-(T-t i)/2)*J (endNoise T) x ≤ _ at h₂
    nlinarith only [h₁,h₂,m']
  · rintro ⟨m,box⟩
    refine ⟨?_,box⟩
    intro i
    have m' : J (load (t i)) x ≤ k i := m i
    rw [s i] at m'
    have h₁ := mul_nonneg (exp_pos (-(t i)/2)).le (box false).1
    have h₂ := mul_nonneg (exp_pos (-(T-t i)/2)).le (box true).1
    change 0 ≤ exp (-(t i)/2)*J beginNoise x at h₁
    change 0 ≤ exp (-(T-t i)/2)*J (endNoise T) x at h₂
    change J (interior T (t i)) x ≤ k i+0*boxWall T (t i)
    simp only [zero_mul,add_zero]
    linarith only [m',h₁,h₂]
#print axioms soft_pin_event_order
end KiwiLean.R007.Gaussian
