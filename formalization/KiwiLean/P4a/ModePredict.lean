import KiwiLean.P4a.CausalPredict

/-! The current whitened state predicts every future state coordinate
and the future scalar observation in each of the two regimes. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real
noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) {s t H a w : ℝ}

def Predicts (u : ι → Causal) (output : Causal) : Prop :=
  ∀ s t : ℝ, 0 ≤ t → ∀ i : Option ι,
    cut s ((i.elim output u).load (s+t)) ∈ readable J (state J u s)

theorem fast_predict (u : ι → Causal) (k : ℕ → ι) (l : ℕ → ℝ)
    (hu : AllFast u k l) (s : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    cut s ((u (k i)).load (s+t)) ∈ readable J (state J u s) := by
  refine predict J u k l hu _ s ht (k i) (exp (-(l i)*t)) (fun _ ↦ 0) ?_
  intro n r _
  rw [hu i n]
  by_cases hn : n = i
  · subst n
    simp [impulse_shift]
  simp [hn]

theorem ordinary_predicts (h₀ : 0 < H) (h₁ : H ≤ 1/2) :
    Predicts J (ordinaryState h₀ h₁) (directPulse h₀ h₁) := by
  have hf : AllFast (ordinaryState h₀ h₁) id (ordinaryRate H) := fun _ _ ↦ rfl
  rintro s t ht (_|i)
  · refine predict J _ _ _ hf _ s ht 0 0
      (fun n ↦ √(ordinary_weight H n) * exp (-(ordinaryRate H n)*t)) ?_
    intro n r _
    change ordinaryChannel H n (r+t) = _
    simp only [ordinaryChannel,impulse_shift,zero_mul,zero_add,mul_assoc]
  exact fast_predict J _ _ _ hf s ht i

theorem slow_predicts (h₀ : 1/2 < H) (h₁ : H < 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) :
    Predicts J (mixedState h₀ h₁ ha ha' hw) (slowPulse h₀ h₁ ha ha' hw) := by
  have hf : AllFast (mixedState h₀ h₁ ha ha' hw) Sum.inl (rate H) := fun _ _ ↦ rfl
  let d := √(residualVar H a w)
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr (residual_positive h₀ h₁ ha ha' hw)).ne'
  rintro s t ht (_|i)
  · refine predict J _ _ _ hf _ s ht (.inr ()) (exp (-a*t)*d)
      (fun n ↦ rowCoeff a (rate H n) (amplitude H a w n) t +
        amplitude H a w n / (a+rate H n) * exp (-(rate H n)*t)) ?_
    intro n r _
    change channel H a w n (r+t) = exp (-a*t)*d *
      (d⁻¹ * residualPulse a (rate H n) (amplitude H a w n) r) + _
    rw [mul_assoc (exp _) d,← mul_assoc d,mul_inv_cancel₀ hd,one_mul,channel]
    have he := residualPulse_shift ha (ha'.trans_lt (rate_gt_one h₁ n))
      (amplitude H a w n) t r
    unfold residualPulse at he ⊢
    rw [impulse_shift] at he
    linear_combination he
  cases i with
  | inl i => exact fast_predict J _ _ _ hf s ht i
  | inr i =>
    refine predict J _ _ _ hf _ s ht (.inr ()) (exp (-a*t))
      (fun n ↦ d⁻¹ * rowCoeff a (rate H n) (amplitude H a w n) t) ?_
    intro n r _
    change d⁻¹ * residualPulse a (rate H n) (amplitude H a w n) (r+t) =
      exp (-a*t) * (d⁻¹ * residualPulse a (rate H n) (amplitude H a w n) r) + _
    rw [residualPulse_shift ha (ha'.trans_lt (rate_gt_one h₁ n))]
    ring

#print axioms ordinary_predicts
#print axioms slow_predicts
end
end KiwiLean.P4a
