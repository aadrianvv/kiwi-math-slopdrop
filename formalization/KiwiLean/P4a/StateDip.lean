import KiwiLean.P4a.DipNoise
import KiwiLean.P4a.PairedDensity

/-! A rank-one endpoint-preserving displacement in each regime. The
orthogonality is to every whitened endpoint coordinate, not just output. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section

variable {H t : ℝ} {w : ℝ → ℝ}

theorem mixed_zero (hh : 1/2 < H) (h₁ : H < 1)
    (hw : Continuous w) (s : ℝ) {x : ℝ} (hx : x ∈ Icc 0 t)
    (hf : pulseTest w x (impulse (rate H 0)) = 0)
    (hs : pulseTest w x (response H (rate H 0)) = 0) (i : ℕ ⊕ Unit) :
    ⟪(leftModes hh h₁ i).load (s+x),oneNoise s t hw⟫ = 0 := by
  cases i with
  | inl i =>
    exact oneNoise_fast_zero hw (rate H) (fun n ↦ zero_lt_one.trans (rate_gt_one h₁ n))
      s hx hf i
  | inr i =>
    rw [oneNoise_integral _ s hw hx]
    change pulseTest w x (fun y ↦ (√(residualVar H H (1/2)))⁻¹ *
      residualPulse H (rate H 0) (amplitude H H (1/2) 0) y) = 0
    rw [pulseTest_const,pulseTest_residual hw,hf,hs]
    ring

theorem ordinary_dip (h₀ : 0 < H) (hh : H ≤ 1/2) (s : ℝ) (ht : 0 < t) :
    ∃ (b : Driving) (g : ℝ → ℝ), Dip t g ∧
      (∀ i, ⟪(ordinaryState h₀ hh i).load s,b⟫ = 0) ∧
      (∀ i, ⟪(ordinaryState h₀ hh i).load (s+t),b⟫ = 0) ∧
      ∀ x ∈ Icc 0 t, ⟪(directPulse h₀ hh).load (s+x),b⟫ = g x := by
  obtain ⟨w,hw,he⟩ := direct_drive h₀ t
  have hp : 0 < ordinary_weight H 0 := by
    rcases hh.eq_or_lt with h|h
    · simp [ordinary_weight,h]
    simpa only [ordinary_weight,ite_eq_right h.ne] using (rough_weights h₀ h 0).1
  refine ⟨oneNoise s t hw,_,pit_dip t (sqrt_pos.mpr hp),?_,?_,?_⟩
  · intro i
    have H₀ : pulseTest w 0 (impulse (ordinaryRate H 0)) = 0 := by simp [pulseTest]
    simpa only [ordinaryState,add_zero] using oneNoise_fast_zero hw (ordinaryRate H)
      (fun n ↦ h₀.trans_le (ordinaryRate_ge hh n)) s (left_mem_Icc.mpr ht.le) H₀ i
  · have Ht : pulseTest w t (impulse (ordinaryRate H 0)) = 0 := by
      change pulseTest w t (impulse H) = 0
      rw [he]; simp [pit]
    exact oneNoise_fast_zero hw (ordinaryRate H) (fun n ↦ h₀.trans_le (ordinaryRate_ge hh n)) s (right_mem_Icc.mpr ht.le) Ht
  · intro x hx
    rw [oneNoise_integral _ s hw hx]
    change pulseTest w x (fun y ↦ √(ordinary_weight H 0) * impulse H y) = _
    rw [pulseTest_const,he]

theorem filtered_dip (h₀ : 0 < H) (h₁ : H < 1) (hh : 1/2 < H) (s : ℝ) (ht : 0 < t) :
    ∃ (b : Driving) (g : ℝ → ℝ), Dip t g ∧
      (∀ i, ⟪(leftModes hh h₁ i).load s,b⟫ = 0) ∧
      (∀ i, ⟪(leftModes hh h₁ i).load (s+t),b⟫ = 0) ∧
      ∀ x ∈ Icc 0 t,
        ⟪(slowPulse hh h₁ h₀ h₁.le (show (0:ℝ) < 1/2 by norm_num)).load (s+x),b⟫ = g x := by
  obtain ⟨w,hw,hs,hf⟩ := filtered_drive h₀ (h₁.trans (rate_gt_one h₁ 0)) t
  have hp := amplitude_pos hh h₁ h₀ h₁.le (show (0:ℝ) < 1/2 by norm_num) 0
  refine ⟨oneNoise s t hw,_,pit_dip t hp,?_,?_,?_⟩
  · intro i
    simpa only [add_zero] using mixed_zero hh h₁ hw s (left_mem_Icc.mpr ht.le)
      (by simp [pulseTest]) (by simp [pulseTest]) i
  · exact mixed_zero hh h₁ hw s (right_mem_Icc.mpr ht.le)
      (by rw [hf]; simp [slope,pit]) (by rw [hs]; simp [pit])
  · intro x hx
    rw [oneNoise_integral _ s hw hx]
    change pulseTest w x (fun y ↦ amplitude H H (1/2) 0 * response H (rate H 0) y) = _
    rw [pulseTest_const,hs]

#print axioms ordinary_dip
#print axioms filtered_dip
end
end KiwiLean.P4a
