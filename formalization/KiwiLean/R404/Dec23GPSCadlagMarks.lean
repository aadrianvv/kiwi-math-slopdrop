import KiwiLean.R404.Dec23GPSUniformClock
import Mathlib.Topology.Order.Cadlag

/-! The microscopic process has genuine càdlàg paths (for *all*
uniform marks, not only almost everywhere), and has no fixed-time
discontinuity almost surely on the whole countable lattice. The
cadlag assertion transfers to actual continuous quad encodings. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
namespace KiwiLean.R404.Triangular.GPSMarks

theorem continuous_rawBias (r : ℝ) : Continuous (rawBias r) := by
  unfold rawBias
  apply Continuous.if _ (by fun_prop) (by fun_prop)
  intro x hx
  change x ∈ frontier (Iio (0:ℝ)) at hx
  rw [frontier_Iio] at hx
  subst x
  norm_num

theorem continuous_biasAt (r : ℝ) (hr : 0 ≤ r) : Continuous (biasAt r hr) :=
  (continuous_rawBias r).subtype_mk _

theorem ae_no_ties (p : Bias) : ∀ᵐ m ∂markLaw, ∀ z, m z ≠ p := by
  apply ae_all_iff.2
  intro z
  exact (measurePreserving_eval_infinitePi (fun _ : Site => (volume : Measure Bias)) z).quasiMeasurePreserving.ae
    ((volume : Measure Bias).ae_ne p)

theorem process_isCadlag (r : ℝ) (hr : 0 ≤ r) (m : Marks) : IsCadlag (process r hr m) := by
  let f := biasAt r hr
  have hc : Continuous f := continuous_biasAt r hr
  have hm : Monotone f := fun _ _ h => monotone_rawBias hr h
  constructor
  · intro τ
    apply tendsto_pi_nhds.2
    intro z
    by_cases h : m z ≤ f τ
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioi τ)
      change threshold (f τ) (m z) = threshold (f t) (m z)
      simp [threshold,h,h.trans (hm ht.le)]
    · have hlt : f τ < m z := lt_of_not_ge h
      have E := (hc.tendsto τ).eventually (eventually_lt_nhds hlt)
      apply tendsto_const_nhds.congr'
      filter_upwards [E.filter_mono nhdsWithin_le_nhds] with s hs
      change threshold (f τ) (m z) = threshold (f s) (m z)
      simp [threshold,h,not_le.mpr hs]
  · intro τ
    let l : Config := fun z => decide (∃ s < τ, m z ≤ f s)
    refine ⟨l,tendsto_pi_nhds.2 fun z => ?_⟩
    by_cases h : ∃ s < τ, m z ≤ f s
    · obtain ⟨s,hst,hs⟩ := h
      have e : l z = true := by simp [l,show ∃ s < τ, m z ≤ f s from ⟨s,hst,hs⟩]
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds] with u hu
      change l z = threshold (f u) (m z)
      simp [e,threshold,hs.trans (hm hu.le)]
    · have e : l z = false := by simp [l,h]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ∈ Iio τ)
      change l z = threshold (f u) (m z)
      simp [e,threshold,show ¬m z ≤ f u from fun hu' => h ⟨u,hu,hu'⟩]

theorem process_ae_continuousAt (r : ℝ) (hr : 0 ≤ r) (τ : ℝ) :
    ∀ᵐ m ∂markLaw, ContinuousAt (process r hr m) τ := by
  let f := biasAt r hr
  have hc : Continuous f := continuous_biasAt r hr
  filter_upwards [ae_no_ties (f τ)] with m h
  apply tendsto_pi_nhds.2
  intro z
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne (h z) with hlt | hgt
  · filter_upwards [(hc.tendsto τ).eventually (eventually_gt_nhds hlt)] with s hs
    change threshold (f τ) (m z) = threshold (f s) (m z)
    simp [threshold,hlt.le,hs.le]
  · filter_upwards [(hc.tendsto τ).eventually (eventually_lt_nhds hgt)] with s hs
    change threshold (f τ) (m z) = threshold (f s) (m z)
    simp [threshold,not_le.mpr hgt,not_le.mpr hs]

theorem encoded_isCadlag {S : Type*} [TopologicalSpace S] {e : Config → S} (he : Continuous e)
    (r : ℝ) (hr : 0 ≤ r) (m : Marks) : IsCadlag (fun t => e (process r hr m t)) :=
  (process_isCadlag r hr m).continuous_comp he

theorem encoded_ae_continuousAt {S : Type*} [TopologicalSpace S] {e : Config → S} (he : Continuous e)
    (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    ∀ᵐ m ∂markLaw, ContinuousAt (fun v => e (process r hr m v)) t :=
  (process_ae_continuousAt r hr t).mono (fun _ h => he.continuousAt.comp h)

#print axioms process_isCadlag
#print axioms process_ae_continuousAt
#print axioms encoded_isCadlag
#print axioms encoded_ae_continuousAt
end KiwiLean.R404.Triangular.GPSMarks
