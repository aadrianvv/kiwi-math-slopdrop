import KiwiLean.S0005.AxisSlice

/-! # A Gaussian direction avoids the poles

For each line, keep a coordinate whose coefficient in the unit
vector is nonzero fixed. A parallel point then has just one
possible value for the free coordinate. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
set_option autoImplicit false

theorem interior {d : ℕ} (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1) :
    ∀ᵐ v ∂normal d, |proj e v| < 1 := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨i,hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      have ez : e = 0 := by ext j; exact h j
      simp [ez] at he
    obtain ⟨j,hj⟩ : ∃ j, j ≠ i := by
      let a : Fin (n+1) := ⟨0,by omega⟩
      let b : Fin (n+1) := ⟨1,by omega⟩
      by_cases h : a = i
      · exact ⟨b,h.symm ▸ (show b ≠ a by simp [a,b])⟩
      exact ⟨a,h⟩
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj.symm
    have m : MeasurableSet {v : Space (n+1) | |proj e v| < 1} := by
      apply measurableSet_lt _ measurable_const
      unfold proj
      fun_prop
    rw [← (split j).map_eq,ae_map_iff (split j).measurable.aemeasurable m]
    apply (Measure.ae_prod_iff_ae_ae (p := fun p => |proj e (line j p)| < 1)
      (m.preimage (split j).measurable)).mpr
    apply (Measure.ae_ae_comm (μ := product n) (ν := γ)
      (p := fun p t => |proj e (line j (t,p))| < 1) (m.preimage
        ((split j).measurable.comp measurable_swap))).mp
    filter_upwards with p
    have avoid : ∀ᵐ t ∂γ, t ≠ p k / e i * e j :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
        (show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ p k / e i * e j by simp [ae_iff])
    filter_upwards [avoid] with t off
    refine lt_of_le_of_ne ((proj_bound _ _).trans_eq he) ?_
    intro h
    rw [proj,real_inner_comm,show ‖line j (t,p)‖ = ‖e‖ * ‖line j (t,p)‖ by rw [he,one_mul]] at h
    obtain ⟨_,r,_,eq⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff _ _).mp h
    have b : p k = r * e i := by
      rw [← other j k t p,hk,eq]
      rfl
    apply off
    rw [b,mul_div_cancel_right₀ _ hi,← center j t p,eq]
    rfl

#print axioms interior
end KiwiLean.S0005.Axis.Polar
