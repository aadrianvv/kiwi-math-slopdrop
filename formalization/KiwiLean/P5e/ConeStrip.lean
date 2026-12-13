import KiwiLean.P5e.ConeBootstrap

/-! Compact positivity inside the cone exterior. There is no need for a
quantitative boundary Harnack estimate. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Metric Real Set Filter
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {K : Set E} {f : E → ℝ}

theorem strip_cover [OpensMeasurableSpace E] [ProperSpace E] {ν : Measure E} [Measure.InnerRegularCompactLTTop ν]
    [IsFiniteMeasureOnCompacts ν] (hk : IsClosed K)
    (hf : Continuous f) (hp : ∀ z ∈ Kᶜ, 0 < f z)
    {δ ε : ℝ} (_hd : 0 < δ) (he : 0 < ε) :
    ∃ B : Set E, MeasurableSet B ∧ ν B ≠ ∞ ∧ ν.real B ≤ ε ∧
      ∃ m > (0:ℝ), Kᶜ ⊆ {z : E | 1/δ ≤ ‖z‖^2} ∪ (B ∪ {z | m ≤ f z}) := by
  let A := Kᶜ ∩ closedBall 0 (√(1/δ))
  have hm : MeasurableSet A := hk.measurableSet.compl.inter measurableSet_closedBall
  have ha : ν A ≠ ∞ := measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  obtain ⟨H,hH,hk',hh⟩ := hm.exists_isCompact_sdiff_lt ha (ENNReal.ofReal_pos.mpr he).ne'
  have hb : ∃ m > (0:ℝ), ∀ z ∈ H, m ≤ f z := by
    rcases H.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨x,hx,hmin⟩ := hk'.exists_isMinOn h hf.continuousOn
    exact ⟨f x,hp x (hH hx).1,fun _ hz ↦ hmin hz⟩
  obtain ⟨m,hmp,hmin⟩ := hb
  refine ⟨A \ H,hm.diff hk'.measurableSet,measure_ne_top_of_subset sdiff_subset ha,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh.le).trans_eq (ENNReal.toReal_ofReal he.le),
    m,hmp,fun z hz ↦ ?_⟩
  by_cases hx : 1/δ ≤ ‖z‖^2
  · exact Or.inl hx
  by_cases huv : z ∈ H
  · exact Or.inr (Or.inr (hmin z huv))
  refine Or.inr (Or.inl ⟨⟨hz,?_⟩,huv⟩)
  rw [mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le (le_of_not_ge hx)

variable {ρ : Measure E} [IsFiniteMeasure ρ]

theorem strip_mass {δ m : ℝ} (hd : 0 < δ) (hm : 0 < m)
    (hf : ∀ z, 0 ≤ f z) (hi : Integrable f ρ)
    (hi' : Integrable (fun z : E ↦ ‖z‖^2) ρ) (B : Set E)
    (hc : Kᶜ ⊆ {z : E | 1/δ ≤ ‖z‖^2} ∪ (B ∪ {z | m ≤ f z})) :
    ρ.real Kᶜ ≤ δ*(∫ z, ‖z‖^2 ∂ρ) + (ρ.real B + (∫ z, f z ∂ρ)/m) := by
  have h₁ := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun z ↦ sq_nonneg ‖z‖)) hi' (1/δ)
  have h₂ := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf) hi m
  refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))))
  · rw [one_div]
    rwa [one_div,inv_mul_le_iff₀ hd] at h₁
  · rw [le_div_iff₀ hm,mul_comm]
    exact h₂

theorem price_mass {A δ : ℝ} (hd : 0 < δ)
    (hf : ∀ z, f z ≤ A*(1+‖z‖)) (hi : Integrable f ρ)
    (hi' : Integrable (fun z : E ↦ ‖z‖^2) ρ) :
    (∫ z, f z ∂ρ) ≤ (A + A^2/(4*δ))*ρ.real univ + δ*(∫ z, ‖z‖^2 ∂ρ) := by
  let C := A + A^2/(4*δ)
  have hh (z : E) : f z ≤ C + δ*‖z‖^2 := by
    refine (hf z).trans ?_
    unfold C
    apply le_of_mul_le_mul_left _ (show 0 < 4*δ by positivity)
    rw [mul_add _ (A + _),mul_add _ A,mul_div_cancel₀ _ (by positivity)]
    linarith only [sq_nonneg (A-2*δ*‖z‖)]
  have he := integral_mono hi ((integrable_const C).add (hi'.const_mul δ)) hh
  rw [integral_add' (integrable_const C) (hi'.const_mul δ),integral_const,
    smul_eq_mul,integral_const_mul,mul_comm _ C] at he
  exact he

#print axioms strip_cover
#print axioms strip_mass
#print axioms price_mass
end
end KiwiLean.P5e.Cone
