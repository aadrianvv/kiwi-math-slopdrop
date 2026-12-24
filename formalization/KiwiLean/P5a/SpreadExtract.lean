module

public import KiwiLean.P5a.SpreadCore
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # A deterministic good set extracted from a dominated component

The density used here is that of the positive submeasure with respect
to the *whole* convolution law. On a positive bounded set where this
likelihood ratio is bounded below, the whole law has a local density
bound. No extension of the probability space is needed. -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

private theorem level_set {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hi : 0 < ∫ x, f x ∂ν) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧ ∃ E : Set ℝ, MeasurableSet E ∧
      0 < ν.real E ∧ ∀ x ∈ E, |x| ≤ B ∧ 1/D ≤ f x := by
  let E (j : ℕ) := {x : ℝ | |x| ≤ j ∧ 1/((j:ℝ)+1) ≤ f x}
  have he (j) : MeasurableSet (E j) :=
    (measurableSet_le (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable) measurable_const).inter
      (measurableSet_le measurable_const hm)
  suffices ∃ j, 0 < ν.real (E j) by
    obtain ⟨j,hj⟩ := this
    exact ⟨j,(j:ℝ)+1,by positivity,by positivity,E j,he j,hj,fun _ hx => hx⟩
  by_contra! h
  have ha : ∀ᵐ x ∂ν, ∀ j, x ∉ E j := by
    refine ae_all_iff.mpr fun j => ?_
    have hv := (measureReal_eq_zero_iff (measure_ne_top ν (E j))).mp
      (le_antisymm (h j) measureReal_nonneg)
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hv
  have hz : f =ᵐ[ν] fun _ => 0 := by
    filter_upwards [ha] with x hx
    refine le_antisymm ?_ (hn x)
    by_contra! hp
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
    obtain ⟨l,hl⟩ := exists_nat_ge |x|
    have hk' : (k : ℝ) ≤ max k l := by exact_mod_cast le_max_left k l
    exact hx (max k l) ⟨hl.trans (by exact_mod_cast le_max_right k l),
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left hk' 1)).trans hk.le⟩
  exact hi.ne' ((integral_congr_ae hz).trans (integral_zero _ _))

theorem restrict_component {ν σ : Measure ℝ} [IsProbabilityMeasure ν] (hle : σ ≤ ν)
    (hp : 0 < σ Set.univ) (hv : σ ≤ volume) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧ ∃ E : Set ℝ, MeasurableSet E ∧ 0 < ν.real E ∧
      (∀ x ∈ E, |x| ≤ B) ∧ ∀ u v : ℝ, u ≤ v → ν.real (E ∩ Set.Ico u v) ≤ D*(v-u) := by
  let _ : IsFiniteMeasure σ := isFiniteMeasure_of_le ν hle
  have hac : σ ≪ ν := Measure.absolutelyContinuous_of_le hle
  let f (x : ℝ) := (σ.rnDeriv ν x).toReal
  have hm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hi : 0 < ∫ x, f x ∂ν := by
    rw [show (∫ x, f x ∂ν) = σ.real Set.univ from Measure.integral_toReal_rnDeriv hac]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨B,D,hB,hD,E,hE,hp',he⟩ := level_set hm (fun _ => ENNReal.toReal_nonneg) hi
  refine ⟨B,D,hB,hD,E,hE,hp',fun _ hx => (he _ hx).1,?_⟩
  intro u v huv
  let S := E ∩ Set.Ico u v
  have hh : MeasurableSet S := hE.inter measurableSet_Ico
  have h₁ : ∫ _ in S, 1/D ∂ν ≤ ∫ x in S, f x ∂ν :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top σ S)) hh (fun x hx => (he x hx.1).2)
  rw [setIntegral_const,smul_eq_mul,show (∫ x in S, f x ∂ν) = σ.real S from
    Measure.setIntegral_toReal_rnDeriv hac S,mul_one_div] at h₁
  have h₂ : σ.real S ≤ volume.real (Set.Ico u v) :=
    ENNReal.toReal_mono (by simp [Real.volume_Ico])
      ((measure_mono (show S ⊆ Set.Ico u v from Set.inter_subset_right)).trans (hv _))
  rw [Real.volume_real_Ico_of_le huv] at h₂
  rw [mul_comm D]
  exact (div_le_iff₀ hD).mp (h₁.trans h₂)

theorem scaled_component (h : IID X μ) {c : ℝ} (hc : 0 < c) {L : ℕ} {σ : Measure ℝ}
    (hle : σ ≤ μ.map (fun ω => walk (sample X ω) L)) (hp : 0 < σ Set.univ)
    (hv : σ ≤ volume) :
    ∃ G B D, Component (fun i ω => c * X i ω) μ L G B D := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let W (ω) := walk (sample X ω) L
  have hm : Measurable W := (measurable_walk L).comp h.sample_meas
  have : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨B,D,hB,hD,E,hE,he,hb,hf⟩ := restrict_component (ν := μ.map W) hle hp hv
  let Y := fun i ω => c * X i ω
  let G := {x : ℕ → ℝ | walk x L / c ∈ E}
  have hw (ω) : walk (sample Y ω) L = c * W ω := by
    simp only [W,Y,sample,walk,mul_sum]
  have hg (ω) : sample Y ω ∈ G ↔ W ω ∈ E := by
    change walk (sample Y ω) L / c ∈ E ↔ _
    rw [hw,mul_div_cancel_left₀ _ hc.ne']
  refine ⟨G,c*B,D/c,⟨hE.preimage ((measurable_walk L).div_const c),?_⟩,
    by positivity,by positivity,?_,?_,?_⟩
  · intro x y he'
    have hxy : walk x L = walk y L := sum_congr rfl fun _ hi => he' _ (mem_range.mp hi)
    simp only [G,Set.mem_ofPred_eq,hxy]
  · have heq : sample Y ⁻¹' G = W ⁻¹' E := Set.ext hg
    change 0 < μ.real (sample Y ⁻¹' G)
    rw [heq,measureReal_def,← Measure.map_apply hm hE]
    exact he
  · intro x hx
    have hh := hb (walk x L/c) hx
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm B] at hh
    exact hh
  intro y M hM
  let u := y/c
  let v := (y+1/(M:ℝ))/c
  have huv : u ≤ v :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hc.le
  refine le_trans (measureReal_mono (s₂ := W ⁻¹' (E ∩ Set.Ico u v)) ?_ (measure_ne_top μ _)) ?_
  · rintro ω ⟨h₁,h₂,h₃⟩
    change y ≤ walk (sample Y ω) L at h₂
    change walk (sample Y ω) L < y+1/(M:ℝ) at h₃
    rw [hw,mul_comm] at h₂ h₃
    exact ⟨(hg ω).mp h₁,(div_le_iff₀ hc).mpr h₂,(lt_div_iff₀ hc).mpr h₃⟩
  rw [measureReal_def,← Measure.map_apply hm (hE.inter measurableSet_Ico)]
  refine (hf _ _ huv).trans_eq ?_
  dsimp only [u,v]
  rw [add_div,add_sub_cancel_left,div_right_comm,← mul_div_assoc,mul_one_div]

end KiwiLean.P5a.Spread
