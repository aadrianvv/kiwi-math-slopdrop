import KiwiLean.P5e.ConeConvolution

/-! The two free-kernel dominations imply all the non-PDE hypotheses for
compact survivor extraction. Euclidean norm (not a coordinate sup norm)
is essential for the coefficient one in the recursion. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {G : Measure E} [IsProbabilityMeasure G]

theorem shifted_moment (hi : Integrable (fun y ↦ y) G)
    (hz : (∫ y, y ∂G) = 0) (hg : Integrable (fun y ↦ ‖y‖^2) G)
    (x : E) {σ : Measure E} (hs : σ ≤ G.map (fun y ↦ x+y)) :
    Integrable (fun z ↦ ‖z‖^2) σ ∧
    (∫ z, ‖z‖^2 ∂σ) ≤ ‖x‖^2 + ∫ y, ‖y‖^2 ∂G := by
  have hh := (hi.const_inner (𝕜 := ℝ) x).const_mul (2:ℝ)
  have hi₀ : (∫ y, inner ℝ x y ∂G) = 0 := by
    have he := (innerSL ℝ x).integral_comp_comm hi
    rw [hz,map_zero] at he
    exact he
  have hc := integrable_const (μ := G) (‖x‖^2)
  have hf : Measurable (fun y : E ↦ x+y) := measurable_const.add measurable_id
  have hm : Measurable (fun y : E ↦ ‖y‖^2) := measurable_id.norm.pow_const _
  have hx : Integrable (fun y : E ↦ ‖y‖^2) (G.map (fun y ↦ x+y)) := by
    refine (integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mpr ?_
    change Integrable (fun y ↦ ‖x+y‖^2) G
    simp_rw [norm_add_sq_real]
    exact (hc.add hh).add hg
  refine ⟨hx.mono_measure hs,(integral_mono_measure hs
    (Eventually.of_forall fun y ↦ sq_nonneg ‖y‖) hx).trans_eq ?_⟩
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
  simp_rw [norm_add_sq_real]
  have hc' : Integrable (fun y ↦ ‖x‖^2 + 2 * inner ℝ x y) G := hc.add hh
  rw [integral_add hc' hg,integral_add hc hh,integral_const_mul,
    hi₀,integral_const,probReal_univ,one_smul,mul_zero,add_zero]

theorem kernelBounds_of_free {K : Set E} {ν : Measure E} {μ : ℝ → Measure E}
    [∀ t, IsFiniteMeasure (μ t)] (v : E)
    (hi : Integrable (fun y ↦ y) G) (hz : (∫ y, y ∂G) = 0)
    (hg : Integrable (fun y ↦ ‖y‖^2) G)
    {A : ℝ} (ha : 0 < A) (hd : ∀ B : Set E, MeasurableSet B → ν B ≠ ∞ →
      ∀ x : E, G.real {y | blend (x,y) ∈ B} ≤ A*ν.real B)
    (hout : ∀ t, 1 ≤ t → (μ t).real Kᶜ = (μ t).real univ)
    (hfree : ∀ t, 0 < t → μ t ≤ G.map (fun y ↦ (√t)⁻¹ • (-v) + y))
    (hstep : ∀ t, 0 < t → μ (2*t) ≤ ((μ t).prod G).map blend) :
    ∃ D : ℝ, KernelBounds K ν μ D := by
  let m := ∫ y, ‖y‖^2 ∂G
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ sq_nonneg _
  let D := A + ‖v‖^2 + 2*m
  have haD : A ≤ D := by unfold D; linarith only [hm,sq_nonneg ‖v‖]
  have hmD : m ≤ D := by unfold D; linarith only [ha,hm,sq_nonneg ‖v‖]
  have h (t : ℝ) (ht : 1 ≤ t) := shifted_moment hi hz hg _ (hfree t (zero_lt_one.trans_le ht))
  refine ⟨D,ha.trans_le haD,?_,hout,fun t ht ↦ (h t ht).1,?_,?_,?_⟩
  · intro t ht
    have hu := (hfree t ht) univ
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ (μ := G)] at hu
    exact (ENNReal.toReal_mono (by simp) hu).trans_eq ENNReal.toReal_one
  · intro t ht ht'
    have h₀ := zero_lt_one.trans_le ht
    refine (mul_le_mul_of_nonneg_left (h t ht).2 h₀.le).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_neg,mul_pow,inv_pow,
      Real.sq_sqrt h₀.le,mul_add,← mul_assoc,mul_inv_cancel₀ h₀.ne',one_mul]
    change ‖v‖^2 + t*m ≤ D
    unfold D
    linarith only [ha,mul_le_mul_of_nonneg_right ht' hm]
  · intro t ht
    have h₀ := zero_lt_one.trans_le ht
    have hh := blend_moment hi hz hg (h t ht).1 (hstep t h₀)
    have hu := mul_le_mul_of_nonneg_left hmD (measureReal_nonneg (μ := μ t) (s := univ))
    unfold second
    unfold m at hu
    linarith only [mul_le_mul_of_nonneg_left hh h₀.le,mul_le_mul_of_nonneg_left hu h₀.le]
  · intro t ht B hb hf
    have hs := hstep (t/2) (by linarith)
    rw [show 2*(t/2) = t by ring] at hs
    refine (blend_mass hb hs (mul_nonneg ha.le measureReal_nonneg)
      (hd B hb hf)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right haD measureReal_nonneg) measureReal_nonneg

#print axioms kernelBounds_of_free
end
end KiwiLean.P5e.Cone
