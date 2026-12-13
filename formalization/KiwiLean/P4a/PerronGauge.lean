import KiwiLean.P4a.PerronWeight

/-! Compactness upgrades weighted decay to a strict decrease in an
equivalent gauge: small images are controlled by their L² norm, large
images by the positive minimum of the weight on a compact shell. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {A : Op μ} {c d : ℝ} {x g : V μ}

def gauge (g : V μ) (d : ℝ) (x : V μ) := max (d*‖x‖) (mass g x)

theorem gauge_cont (g : V μ) (d : ℝ) : Continuous (gauge g d) :=
  (continuous_const.mul continuous_norm).max (mass_cont g)

theorem gauge_scale (hc : 0 ≤ c) (g x : V μ) (d : ℝ) :
    gauge g d (c • x) = c * gauge g d x := by
  rw [gauge,gauge,norm_smul,Real.norm_of_nonneg hc,mass_scale hc,
    mul_left_comm d c,mul_max_of_nonneg _ _ hc]

theorem gauge_pos (hd : 0 < d) (hne : x ≠ 0) (g : V μ) : 0 < gauge g d x :=
  lt_of_lt_of_le (mul_pos hd (norm_pos_iff.mpr hne)) (le_max_left _ _)

theorem gauge_zero (g : V μ) (d : ℝ) : gauge g d 0 = 0 := by
  simp [gauge,mass]

theorem gauge_strict (hc : IsCompactOperator A) (hA : Improving A)
    (hg : ∀ᵐ w ∂μ, 0 < g w) (hi : ∀ x, ⟪g,A x⟫ = ⟪g,x⟫) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, ⟪g,x⟫ = 0 → x ≠ 0 → gauge g d (A x) < gauge g d x := by
  let K := closure (A '' Metric.closedBall 0 1)
  have hk : IsCompact K := hc.isCompact_closure_image_closedBall 1
  have hn : K.Nonempty := ⟨0, subset_closure ⟨0,by simp,map_zero A⟩⟩
  let u := fun y : V μ ↦ max (1-‖y‖) (mass g y)
  have hu : Continuous u := (continuous_const.sub continuous_norm).max (mass_cont g)
  obtain ⟨y,_,hy⟩ := hk.exists_isMinOn hn hu.continuousOn
  have hp : 0 < u y := by
    by_cases h : y = 0
    · simp [u,h,mass]
    exact lt_of_lt_of_le (mass_pos hg h) (le_max_right _ _)
  let d := u y / (‖A‖ + 1)
  have hd : 0 < d := by unfold d; positivity
  have ht : d * ‖A‖ < u y :=
    (mul_lt_mul_of_pos_left (lt_add_one ‖A‖) hd).trans_eq (div_mul_cancel₀ _ (by positivity))
  refine ⟨d,hd,?_⟩
  intro x hz hx
  refine max_lt ?_ ((mass_strict hA hg hi hz hx).trans_le (le_max_right _ _))
  rcases lt_or_ge ‖A x‖ ‖x‖ with h|h
  · exact (mul_lt_mul_of_pos_left h hd).trans_le (le_max_left _ _)
  have hx' := norm_pos_iff.mpr hx
  have hm : A (‖x‖⁻¹ • x) ∈ K := by
    refine subset_closure ⟨_,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hx'.ne']
  have hv := hy hm
  change u y ≤ max (1-‖A (‖x‖⁻¹ • x)‖) (mass g (A (‖x‖⁻¹ • x))) at hv
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mass_scale (by positivity),
    ← div_eq_inv_mul,← div_eq_inv_mul] at hv
  have h₁ : 1-‖A x‖/‖x‖ ≤ 0 := sub_nonpos.mpr ((one_le_div hx').mpr h)
  have h₂ := (le_div_iff₀ hx').mp ((le_max_iff.mp hv).resolve_left (not_le.mpr (h₁.trans_lt hp)))
  calc
    d * ‖A x‖ ≤ d * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) hd.le
    _ = d * ‖A‖ * ‖x‖ := (mul_assoc _ _ _).symm
    _ < u y * ‖x‖ := mul_lt_mul_of_pos_right ht hx'
    _ ≤ mass g (A x) := h₂
    _ ≤ mass g x := mass_le hA.positive ((Lp.coeFn_nonneg _).mp (hg.mono fun _ h' ↦ h'.le)) hi x
    _ ≤ gauge g d x := le_max_right _ _

#print axioms gauge_strict
end
end KiwiLean.P4a.Perron
