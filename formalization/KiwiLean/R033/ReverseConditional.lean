import KiwiLean.R033.ReverseFiniteTest

/-! A posterior height moment and a relative survival comparison control
the cost of failing any truncated reversed suffix test. This applies on
the actual probability space, including arbitrary dependence of the two
halves. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real

theorem reverse_conditional_test {Y : Type} [MeasurableSpace Y]
    (W : Measure Y) [IsProbabilityMeasure W] {A B : Set Y}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (sub : B ⊆ A)
    {C r : ℝ} (rp : 0 ≤ r) (prob : (1-r)*W.real A ≤ W.real B)
    (H : Y → ℝ) (hp : ∀ z, 0 ≤ H z) (ih : Integrable H W)
    (moment : (∫ z in A, H z ∂W)/W.real A ≤ C)
    {s hi J D δ : ℝ} (dp : 0 < D) (jp : 0 ≤ J) (n : ℕ)
    (margin : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ) (f : ℝ → ℝ) (y x : Y → ℝ → ℝ)
    (low : ∀ z t, s ≤ t → |y z t| ≤ H z*exp (-(t-s)/2))
    (high : ∀ z t, t ≤ s → |x z t| ≤ H z*exp (-2*(s-t)))
    (shave : ∀ z ∈ B, ∀ t ∈ Icc (s-J-n) s, y z t + x z t ≤ radialShave s (1/4) δ f t) :
    W.real (A ∩ (reverseTests s hi J D f y n)ᶜ)/W.real A ≤ C/D+r := by
  let U := A ∩ {z | D ≤ H z}
  have mark : W.real U / W.real A ≤ C/D := by
    have I := mul_meas_ge_le_integral_of_nonneg (μ := W.restrict A) (f := H)
      (ae_of_all _ hp) ih.integrableOn D
    rw [measureReal_restrict_apply' ma,inter_comm] at I
    apply (le_div_iff₀ dp).mpr
    calc _ = (D * W.real U) / W.real A := by ring
         _ ≤ _ := (div_le_div_of_nonneg_right I measureReal_nonneg).trans moment
  have loss : W.real (A \ B) / W.real A ≤ r := by
    by_cases zero : W.real A = 0
    · simpa only [zero,div_zero] using rp
    apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm zero))).mpr
    rw [measureReal_sdiff sub mb]
    linarith only [prob]
  have cover : A ∩ (reverseTests s hi J D f y n)ᶜ ⊆ U ∪ (A \ B) := by
    intro z hz
    by_cases h : D ≤ H z
    · exact Or.inl ⟨hz.1,h⟩
    right
    refine ⟨hz.1,fun bz => hz.2 ?_⟩
    apply reverseTests_of_shave y z dp.le jp n margin f (x z) _ _ (shave z bz)
    · exact fun t ht => (low z t ht).trans (mul_le_mul_of_nonneg_right (le_of_not_ge h) (exp_pos _).le)
    · exact fun t ht => (high z t ht).trans (mul_le_mul_of_nonneg_right (le_of_not_ge h) (exp_pos _).le)
  apply (div_le_div_of_nonneg_right
    ((measureReal_mono cover).trans (measureReal_union_le U (A \ B))) measureReal_nonneg).trans
  rw [add_div]
  exact add_le_add mark loss

#print axioms reverse_conditional_test
end KiwiLean.R033
