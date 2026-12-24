import KiwiLean.R007.DominanceExponent

/-! # A positive prefactor and positive association identify the infimum formula -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Classical Topology

theorem persistence_inf {F : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (H : Tendsto (fun t => exp (a*t)*F t) atTop (𝓝 c))
    (hmon : Antitone F) (hprod : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → F s*F t ≤ F (s+t)) :
    (∀ T, 0 < F T) ∧ IsGLB ((fun t => -log (F t)/t) '' Set.Ioi 0) a := by
  have hp (T : ℝ) : 0 < F T := by
    obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop T).and (H.eventually (lt_mem_nhds hc))).exists
    exact (pos_of_mul_pos_right hu (exp_pos _).le).trans_le (hmon ht)
  have hl := log_rate_of_positive_prefactor hc H
  refine ⟨hp,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change 0 < x at hx
    have hu (n : ℕ) : F x^(n+1) ≤ F (((n:ℝ)+1)*x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,Nat.cast_succ,add_mul _ 1,one_mul]
        exact (mul_le_mul_of_nonneg_right ih (hp _).le).trans (hprod _ _ (by positivity) hx.le)
    have ht := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const hx
    apply le_of_tendsto (hl.comp ht)
    filter_upwards with n
    have hh := log_le_log (pow_pos (hp _) _) (hu n)
    rw [log_pow] at hh
    push_cast at hh
    simp only [Function.comp_apply]
    rw [div_le_div_iff₀ (by positivity) hx]
    linarith only [mul_le_mul_of_nonneg_right hh hx.le]
  intro y hy
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact hy ⟨x,hx,rfl⟩

#print axioms persistence_inf
end KiwiLean.R007.Gaussian
