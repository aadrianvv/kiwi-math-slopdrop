module

public import KiwiLean.R192.AtomicGradientGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Surjectivity of the actual atomic gradient by an attained global minimum -/

namespace KiwiLean.R192.AtomicGradientSurjective

open AtomicGaugeDerivatives AtomicPolarSupport AtomicGradientGeometry Set Metric Filter
open scoped BigOperators InnerProductSpace Topology
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem continuous_potential {p : ℝ} (hp : 0 ≤ p) (a : ι → E) :
    Continuous (potential p a) := by
  unfold potential
  exact continuous_finsetSum _ (fun i _ =>
    (((innerSL ℝ (a i)).continuous.abs).rpow_const (fun _ => Or.inr hp)))

theorem exists_potential_lower_bound {p : ℝ} (hp : 0 < p) (a : ι → E)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ p ≤ potential p a x := by
  have nonempty : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn nonempty
    (continuous_potential hp.le a).continuousOn
  have hu0 : u ≠ 0 := by
    intro e
    simp [e] at hu
  refine ⟨potential p a u, potential_pos_of_span a span hu0, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simpa [Real.zero_rpow hp.ne'] using potential_nonneg p a (0 : E)
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let w := ‖x‖⁻¹ • x
    have hw : w ∈ sphere (0 : E) 1 := by
      rw [mem_sphere, dist_zero_right, show w = ‖x‖⁻¹ • x from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hrestore : ‖x‖ • w = x := by
      simp [w, smul_smul, mul_inv_cancel₀ hn.ne']
    calc
      _ ≤ potential p a w * ‖x‖ ^ p :=
        mul_le_mul_of_nonneg_right (min hw) (Real.rpow_nonneg hn.le _)
      _ = _ := by rw [mul_comm, ← potential_smul p a hn w, hrestore]

set_option maxHeartbeats 750000 in
theorem gradient_surjective {p : ℝ} (hp : 1 < p) (a : ι → E)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    Function.Surjective (gradient p a) := by
  intro y
  have hp0 := zero_lt_one.trans hp
  obtain ⟨c, hc, hl⟩ := exists_potential_lower_bound hp0 a span
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (‖y‖ / c))
  let ρ := max R 1
  let f : E → ℝ := fun x => potential p a x - ⟪y, x⟫_ℝ
  have f0 : f 0 = 0 := by simp [f, potential, Real.zero_rpow hp0.ne']
  have beyond (x : E) (hx : x ∉ closedBall (0 : E) ρ) : 0 ≤ f x := by
    have hr : ρ < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hx
    have hρ : 0 < ρ := zero_lt_one.trans_le (le_max_right R 1)
    have hn := hρ.trans hr
    have hpower := hR ‖x‖ ((le_max_left R 1).trans hr.le)
    have hle : ‖y‖ ≤ c * ‖x‖ ^ (p - 1) := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp hpower
    change 0 ≤ potential p a x - ⟪y, x⟫_ℝ
    apply sub_nonneg.mpr
    calc
      _ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (c * ‖x‖ ^ (p - 1)) * ‖x‖ := by gcongr
      _ = c * ‖x‖ ^ p := by
        rw [mul_assoc, ← Real.rpow_add_one hn.ne', sub_add_cancel]
      _ ≤ _ := hl x
  have c0 : (0 : E) ∈ closedBall (0 : E) ρ := by simp [ρ]
  have fContinuous : Continuous f :=
    (continuous_potential hp0.le a).sub (innerSL ℝ y).continuous
  obtain ⟨x, _, xmin⟩ := (isCompact_closedBall (0 : E) ρ).exists_isMinOn ⟨0, c0⟩
    fContinuous.continuousOn
  have global (z : E) : f x ≤ f z := by
    by_cases hz : z ∈ closedBall (0 : E) ρ
    · exact xmin hz
    · exact (xmin c0).trans (f0.symm ▸ beyond z hz)
  have localMin : IsLocalMin f x := Filter.Eventually.of_forall global
  have hderiv : HasFDerivAt f (innerSL ℝ (gradient p a x) - innerSL ℝ y) x :=
    (potential_hasFDerivAt hp a x).sub (innerSL ℝ y).hasFDerivAt
  have he : innerSL ℝ (gradient p a x) = innerSL ℝ y :=
    sub_eq_zero.mp (localMin.hasFDerivAt_eq_zero hderiv)
  have hz : ⟪gradient p a x - y, gradient p a x - y⟫_ℝ = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (congrArg (fun L : E →L[ℝ] ℝ => L (gradient p a x - y)) he)
  exact ⟨x, sub_eq_zero.mp (inner_self_eq_zero.mp hz)⟩

theorem gradient_bijective {p : ℝ} (hp : 1 < p) (a : ι → E)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    Function.Bijective (gradient p a) :=
  ⟨gradient_injective hp a span, gradient_surjective hp a span⟩

end
end KiwiLean.R192.AtomicGradientSurjective
