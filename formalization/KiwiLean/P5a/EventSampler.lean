import KiwiLean.P5a.EventUniform
import KiwiLean.P5a.EventExit
import Mathlib.MeasureTheory.Integral.Prod

/-! The observable clipped sampler on a fixed skeleton interval. A
fresh uniform yields exactly the one-step test-function identity
needed for the skeleton marginal, for arbitrary past-dependent
proposal distances. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def update (R d l u t : ℝ) : ℝ :=
  if d = 0 ∨ d = R then d else d + jump (min d l) (min (R-d) u) t

variable {Ξ α : Type*} [MeasurableSpace Ξ] [MeasurableSpace α] {ν : Measure Ξ}
  {R d l u : ℝ}

theorem update_measurable {y a b t : Ξ → ℝ} (hy : Measurable y) (ha : Measurable a)
    (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun ω ↦ update R (y ω) (a ω) (b ω) (t ω)) :=
  Measurable.ite ((measurableSet_eq_fun hy measurable_const).union
    (measurableSet_eq_fun hy measurable_const)) hy
      (hy.add (jump_measurable (hy.min ha) ((measurable_const.sub hy).min hb) ht))

theorem update_bounds (hd : 0 ≤ d) (hd' : d ≤ R) (hl : 0 < l) (hu : 0 < u) (t : ℝ) :
    0 ≤ update R d l u t ∧ update R d l u t ≤ R := by
  unfold update jump
  split
  · exact ⟨hd,hd'⟩
  split
  · have hh := le_min hd hl.le
    constructor <;> linarith only [hh,min_le_left d l,hd']
  · have hh := le_min (sub_nonneg.mpr hd') hu.le
    constructor <;> linarith only [hh,min_le_left (R-d) u,hd]

theorem update_average (hd : 0 ≤ d) (hd' : d ≤ R) (hl : 0 < l) (hu : 0 < u)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, f (update R d l u t) ∂unitLaw) = nextTest R d l u f := by
  by_cases h : d = 0 ∨ d = R
  · simp only [update,nextTest,ite_eq_left h,integral_const,probReal_univ,one_smul]
  let A : Gap := ⟨l,u,hl,hu⟩
  let B : Gap := ⟨d,R-d,lt_of_le_of_ne hd (fun he ↦ h (.inl he.symm)),
    sub_pos.mpr (lt_of_le_of_ne hd' (fun he ↦ h (.inr he)))⟩
  have hh := B.step_average A (show Measurable (fun y ↦ f (d+y)) from
    hf.comp (measurable_const.add measurable_id))
  simp only [update,nextTest,ite_eq_right h]
  change (∫ t, f (d + B.step A t) ∂unitLaw) = _
  rw [hh]
  unfold Gap.average gamble
  simp only [sub_eq_add_neg]
  rfl

variable [IsProbabilityMeasure ν]

theorem fresh_integral {Z : Ξ → α} {T : Ξ → ℝ} (hz : Measurable Z) (ht : Measurable T)
    (hd : ν.map T = unitLaw) (hi : IndepFun Z T ν)
    {f : α × ℝ → ℝ} (hf : Measurable f) (hint : Integrable (fun ω ↦ f (Z ω,T ω)) ν) :
    Integrable (fun ω ↦ ∫ t, f (Z ω,t) ∂unitLaw) ν ∧
    (∫ ω, f (Z ω,T ω) ∂ν) = ∫ ω, ∫ t, f (Z ω,t) ∂unitLaw ∂ν := by
  have he := hi.map_prod_eq_prod_map_map hz.aemeasurable ht.aemeasurable
  rw [hd] at he
  have hh : Integrable f (ν.map (fun ω ↦ (Z ω,T ω))) :=
    (integrable_map_measure hf.aestronglyMeasurable (hz.prodMk ht).aemeasurable).mpr hint
  rw [he] at hh
  refine ⟨hh.integral_prod_left.comp_aemeasurable hz.aemeasurable,?_⟩
  rw [← integral_map (hz.prodMk ht).aemeasurable hf.aestronglyMeasurable,
    he,integral_prod f hh,integral_map hz.aemeasurable hh.integral_prod_left.aestronglyMeasurable]

theorem sampled_step {Y L U T : Ξ → ℝ} (hy : Measurable Y) (hl : Measurable L)
    (hu : Measurable U) (ht : Measurable T) (hd : ν.map T = unitLaw)
    (hi : IndepFun (fun ω ↦ (Y ω,L ω,U ω)) T ν)
    (hb : ∀ᵐ ω ∂ν, 0 ≤ Y ω ∧ Y ω ≤ R ∧ 0 < L ω ∧ 0 < U ω)
    {f : ℝ → ℝ} (hf : Measurable f) (hc : ∃ C : ℝ, ∀ z, 0 ≤ z → z ≤ R → 0 ≤ f z ∧ f z ≤ C) :
    Integrable (fun ω ↦ nextTest R (Y ω) (L ω) (U ω) f) ν ∧
    (∫ ω, f (update R (Y ω) (L ω) (U ω) (T ω)) ∂ν) =
      ∫ ω, nextTest R (Y ω) (L ω) (U ω) f ∂ν := by
  obtain ⟨C,hC⟩ := hc
  let g (z : (ℝ × ℝ × ℝ) × ℝ) := f (update R z.1.1 z.1.2.1 z.1.2.2 z.2)
  have hg : Measurable g := hf.comp (update_measurable
    (measurable_fst.comp measurable_fst) (measurable_fst.comp (measurable_snd.comp measurable_fst))
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd)
  have hint : Integrable (fun ω ↦ f (update R (Y ω) (L ω) (U ω) (T ω))) ν := by
    refine (integrable_const C).mono' (hf.comp (update_measurable hy hl hu ht)).aestronglyMeasurable ?_
    filter_upwards [hb] with ω hw
    have hh := update_bounds hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 (T ω)
    exact (Real.norm_of_nonneg (hC _ hh.1 hh.2).1).le.trans (hC _ hh.1 hh.2).2
  obtain ⟨hint',he⟩ := fresh_integral (hy.prodMk (hl.prodMk hu)) ht hd hi hg hint
  have hh : (fun ω ↦ ∫ t, g ((Y ω,L ω,U ω),t) ∂unitLaw) =ᵐ[ν]
      fun ω ↦ nextTest R (Y ω) (L ω) (U ω) f :=
    hb.mono fun _ hw ↦ update_average hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hf
  exact ⟨hint'.congr hh,he.trans (integral_congr_ae hh)⟩

#print axioms sampled_step
end
end KiwiLean.P5a.Crossing
