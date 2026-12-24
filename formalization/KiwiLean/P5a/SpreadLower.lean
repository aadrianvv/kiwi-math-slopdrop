import KiwiLean.P5a.ConvolutionBlock
import KiwiLean.P5a.MarkLaw
import KiwiLean.P5a.MarkedDensity
import KiwiLean.P5a.MarkedWald
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The lower half of the spread-out reduction. At any positive scale,
the assertion for centered iid bounded-density walks implies the same
assertion if a convolution power has a nonzero absolutely continuous part. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

def HasACPart (ν : Measure ℝ) : Prop :=
  ∃ σ : Measure ℝ, σ ≤ ν ∧ σ ≠ 0 ∧ σ ≪ volume

theorem HasACPart.clip {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : HasACPart ν) :
    ∃ σ : Measure ℝ, σ ≤ ν ∧ 0 < σ Set.univ ∧ σ ≤ volume := by
  obtain ⟨σ₀,hle,hne,hac⟩ := h
  let _ : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le ν hle
  let f := σ₀.rnDeriv volume
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  let g (x : ℝ) := min (f x) 1
  have hg : Measurable g := hf.min measurable_const
  have he : volume.withDensity f = σ₀ := Measure.withDensity_rnDeriv_eq _ _ hac
  refine ⟨volume.withDensity g,?_,?_,?_⟩
  · exact (withDensity_mono (ae_of_all volume (fun x ↦ show g x ≤ f x from min_le_left _ _))).trans
      (he.le.trans hle)
  · apply pos_of_ne_zero
    intro hz
    have hg₀ := (withDensity_eq_zero_iff hg.aemeasurable).mp (Measure.measure_univ_eq_zero.mp hz)
    have hf₀ : f =ᵐ[volume] 0 := by
      filter_upwards [hg₀] with x hx
      change min (f x) 1 = 0 at hx
      change f x = 0
      by_contra hn
      exact (lt_min (pos_of_ne_zero hn) zero_lt_one).ne' hx
    exact hne (he.symm.trans ((withDensity_eq_zero_iff hf.aemeasurable).mpr hf₀))
  · exact (withDensity_mono (ae_of_all volume (fun x ↦
      show g x ≤ (1 : ℝ → ℝ≥0∞) x from min_le_right _ _))).trans_eq withDensity_one

/-- Only the bounded-density case on the canonical sequence space of
marked real increments is needed. -/
def BoundedLower (F : ℕ → ℝ) : Prop :=
  ∀ (μ : Measure (ℕ → Mark)) [IsProbabilityMeasure μ] (Y : ℕ → (ℕ → Mark) → ℝ),
    CenteredWalk Y μ → (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ U : Set ℝ, MeasurableSet U →
      μ (Y 0 ⁻¹' U) ≤ C * volume U) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis Y μ n

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {F : ℕ → ℝ}

theorem lower_of_component (hx : CenteredWalk X μ) (hc : HasACPart (μ.map (X 0)))
    (hl : BoundedLower F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis X μ n := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff
    (hx.meas 0).aemeasurable).mpr inferInstance
  obtain ⟨σ,hs,hp,hv⟩ := hc.clip
  have hz : σ {0} = 0 := nonpos_iff_eq_zero.mp
    ((hv _).trans (measure_singleton (0:ℝ)).le)
  obtain ⟨P,hP,h,hm,hq,hnz,hgood⟩ := marked_representation hs hp hz
  let Z := increments (Prod.snd : Mark → ℝ)
  have hi : IID Z P := h.increments_iid measurable_snd
  have hd : IdentDistrib (Z 0) (X 0) P μ :=
    ⟨(hi.meas 0).aemeasurable,(hx.meas 0).aemeasurable,hm⟩
  have hZ : CenteredWalk Z P := ⟨hi,hd.symm.memLp_snd hx.square,
    hd.integral_eq.trans hx.centered,hx.variance.trans_eq hd.sq.integral_eq.symm⟩
  have hY := h.marked_centered measurable_good hq measurable_snd hZ hnz
  have hsub (U : Set ℝ) (hu : MeasurableSet U) :
      P {ω | ω 0 ∈ good ∧ (ω 0).2 ∈ U} ≤ 1 * volume U := by
    rw [hgood U hu,one_mul]
    exact hv U
  obtain ⟨a,ha,hlower⟩ := hl P _ hY
    ⟨ENNReal.ofReal ((1-missProb P good)⁻¹),ENNReal.ofReal_ne_top,fun U hu ↦ by
      have H := h.pay_density measurable_good hq measurable_snd hsub hu
      rw [one_mul,mul_comm] at H
      exact H⟩
  obtain ⟨c,hc',h'⟩ := h.lower_of_marks measurable_snd measurable_good hq ha hlower
  have hpath : IdentDistrib (sample Z) (sample X) P μ :=
    IdentDistrib.pi (X := Z) (Y := X)
      (fun i ↦ (hi.law i 0).trans (hd.trans (hx.law 0 i))) hi.indep hx.indep
  refine ⟨c,hc',?_⟩
  filter_upwards [h'] with n hn
  exact hn.trans_eq (hpath.comp ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_lis n))).integral_eq

/-- The k-fold convolution here is the law of the sum of the first k iid increments. -/
theorem spread_out_lower (hx : CenteredWalk X μ)
    (hs : ∃ k : ℕ, 0 < k ∧ HasACPart (μ.map (fun ω ↦ walk (sample X ω) k)))
    (hl : BoundedLower F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis X μ n := by
  obtain ⟨k,hk,hac⟩ := hs
  have he : blockSample k X 0 = fun ω ↦ walk (sample X ω) k := by
    funext ω
    have he₀ : shift 0 (sample X ω) = sample X ω := by funext i; simp [shift]
    simp [blockSample,blockStep,he₀]
  rw [← he] at hac
  obtain ⟨c,hc,h⟩ := lower_of_component (hx.blockSample_centered hk) hac hl
  refine ⟨c/k,by positivity,?_⟩
  filter_upwards [h] with n hn
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (meanLis X μ n)]
  exact hn.trans (hx.toIID.blockSample_mean hk n).1

#print axioms HasACPart.clip
#print axioms lower_of_component
#print axioms spread_out_lower
end
end KiwiLean.P5a.Renewal
