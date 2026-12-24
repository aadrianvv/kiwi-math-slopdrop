import KiwiLean.P4a.LampertiReadout

/-! One standard state coordinate which produces exactly the decaying
Lamperti barrier. In the filtered regime use the residual, not the
unwhitened slow coordinate, to avoid moving the forcing modes. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped RealInnerProductSpace
noncomputable section

variable {H a w t : ℝ}

theorem residual_output (h₀ : 1/2 < H) (h₁ : H < 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) (t : ℝ) :
    CrossKernel (channel H a w)
      (mixedState h₀ h₁ ha ha' hw (.inr ())).pulse t
      (√(residualVar H a w) * exp (-a*t)) := by
  let d := √(residualVar H a w)
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr (residual_positive h₀ h₁ ha ha' hw)).ne'
  refine ⟨_,?_,(scaled_pulse_sum h₀ h₁ ha ha' hw t).mul_left d⟩
  intro n
  let l := rate H n
  let b := amplitude H a w n
  have hl : a < l := ha'.trans_lt (rate_gt_one h₁ n)
  have h := (shift_slow_slow ha hl b t d⁻¹).lin (shift_fast_slow ha hl b t d⁻¹)
    d (b/(a+l))
  have he (u : ℝ) : d * (d⁻¹ * residualPulse a l b (u+t)) +
      b/(a+l) * impulse l (u+t) = channel H a w n (u+t) := by
    rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul,residualPulse,sub_add_cancel]
    rfl
  simp only [he,mul_zero,add_zero] at h
  exact h

theorem ordinary_output (h₀ : 0 < H) (hh : H ≤ 1/2) (t : ℝ) :
    CrossKernel (ordinaryChannel H) (ordinaryState h₀ hh 0).pulse t
      (√(ordinary_weight H 0) * exp (-H*t)) := by
  apply CrossKernel.single 0
  · exact (shift_fast_fast h₀ t).scale _
  intro n hn
  change Pairing _ (if n = 0 then impulse (ordinaryRate H n) else fun _ ↦ 0) _
  rw [ite_eq_right hn]
  exact Pairing.right_zero _

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    (J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P))

def InitialMode (h₀ : 0 < H) (h₁ : H < 1) (Z : ℝ → Ω → S) : Prop :=
  ∃ (b : Paired) (a : ℝ) (r : S → ℝ), ‖b‖ = 1 ∧ Measurable r ∧
    ⇑(J b) =ᵐ[P] r ∘ Z 0 ∧ ∀ t ≥ 0, a * ⟪lampertiLoad h₀ h₁ t,b⟫ = -exp (-(H*t))

theorem ordinary_initial (h₀ : 0 < H) (h₁ : H < 1) (hh : H ≤ 1/2) :
    InitialMode J h₀ h₁ (state (J.comp driveL) (ordinaryState h₀ hh)) := by
  let d := √(ordinary_weight H 0)
  have hd : d ≠ 0 := by
    apply (sqrt_pos.mpr _).ne'
    rw [ordinary_weight]
    split
    · simp
    · rename_i h
      exact (rough_weights h₀ (lt_of_le_of_ne hh h) 0).1
  refine ⟨driveL ((ordinaryState h₀ hh 0).load 0),-d⁻¹,fun z ↦ z 0,?_,
    measurable_pi_apply _,EventuallyEq.rfl,fun t ht ↦ ?_⟩
  · rw [driveL.norm_map]
    exact (ordinary_on h₀ hh 0).1 0
  have he := Causal.inner_load (f := directPulse h₀ hh) (g := ordinaryState h₀ hh 0)
    ht 0 (ordinary_output h₀ hh t)
  rw [zero_add] at he
  rw [lampertiLoad,dite_eq_left hh]
  change -d⁻¹ * ⟪driveL ((directPulse h₀ hh).load t),driveL _⟫ = _
  rw [driveL.inner_map_map,he,neg_mul,inv_mul_cancel_left₀ hd,neg_mul]

theorem paired_initial (h₀ : 0 < H) (h₁ : H < 1) (hh : 1/2 < H) :
    InitialMode J h₀ h₁ (pairedState J hh h₁) := by
  have hw : (0:ℝ) < 1/2 := by norm_num
  let d := √(residualVar H H (1/2))
  have hd : d ≠ 0 := (sqrt_pos.mpr (residual_positive hh h₁ h₀ h₁.le hw)).ne'
  let v := leftModes hh h₁ (.inr ())
  refine ⟨driveL (v.load 0),-d⁻¹,fun z ↦ z.1 (.inr ()),?_,
    (measurable_pi_apply _).comp measurable_fst,EventuallyEq.rfl,fun t ht ↦ ?_⟩
  · rw [driveL.norm_map]
    exact (mixed_on hh h₁ h₀ h₁.le hw 0).1 (.inr ())
  have he := Causal.inner_load (f := slowPulse hh h₁ h₀ h₁.le hw) (g := v)
    ht 0 (residual_output hh h₁ h₀ h₁.le hw t)
  rw [zero_add] at he
  rw [lampertiLoad,dite_eq_right hh.not_ge]
  change -d⁻¹ * ⟪_,WithLp.toLp 2 (v.load 0,(0:Driving))⟫ = _
  rw [WithLp.prod_inner_apply]
  simp only [inner_zero_right,add_zero,he,neg_mul]
  change -(d⁻¹ * (d * _)) = _
  rw [inv_mul_cancel_left₀ hd]

#print axioms ordinary_initial
#print axioms paired_initial
end
end KiwiLean.P4a
