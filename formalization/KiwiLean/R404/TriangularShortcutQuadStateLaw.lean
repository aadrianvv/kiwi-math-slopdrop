import KiwiLean.R404.TriangularShortcutQuadDecoder
import KiwiLean.R404.TriangularShortcutMacroCofinal

/-! R404: derive the compatible literal color/state coupling from
ordinary pure quad-state Skorokhod couplings. The state sample is
a.e. in the range of its microscopic decoder, and reconstruction
ensures exact realization on every sample point. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

universe u

structure ShortcutQuadStateEncoding {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] (D : ShortcutQuadTopology State) where
  encode : ℝ → Config → State
  measurable : ∀ R > (0 : ℝ), Measurable (encode R)
  realizes : ∀ R > (0 : ℝ), ∀ ω, D.realizes (encode R ω) R ω

structure ShortcutStateSequenceBundle {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State]
    (laws : ℕ → Measure State) (ν : Measure State) where
  Sample : Type u
  sampleMS : MeasurableSpace Sample
  measure : @Measure Sample sampleMS
  probability : @IsProbabilityMeasure Sample sampleMS measure
  samples : ℕ → Sample → State
  sampleLaw : ∀ n, @MeasurePreserving Sample State sampleMS _ (samples n) measure (laws n)
  limit : Sample → State
  commonLaw : @MeasurePreserving Sample State sampleMS _ limit measure ν
  converges : ∀ᵐ x ∂measure, Tendsto (fun n => samples n x) atTop (𝓝 (limit x))

def ShortcutQuadStateEncoding.to_quadSequenceBundle {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State] [MeasurableEq State]
    {D : ShortcutQuadTopology State} (E : ShortcutQuadStateEncoding D)
    {ν : Measure State} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) {p : ℝ → Set.Icc (0 : ℝ) 1}
    (S : ShortcutStateSequenceBundle (fun n => (siteLaw (p (R n))).map (E.encode (R n))) ν) :
    ShortcutQuadSequenceBundle D ν R p := by
  let : MeasurableSpace S.Sample := S.sampleMS
  let μ := S.measure
  let dec (n : ℕ) := D.decode (R n) (hR n)
  let enc (n : ℕ) := E.encode (R n)
  have he (n : ℕ) : Measurable (enc n) := E.measurable (R n) (hR n)
  have hd (n : ℕ) : Measurable (dec n) := D.measurable_decode (R n) (hR n)
  have hdE (n : ℕ) (ω : Config) : dec n (enc n ω) = ω :=
    D.decode_eq_of_realizes (hR n) (E.realizes (R n) (hR n) ω)
  let config (n : ℕ) (x : S.Sample) := dec n (S.samples n x)
  let sample (n : ℕ) (x : S.Sample) := enc n (config n x)
  have hLaw (n : ℕ) : MeasurePreserving (config n) μ (siteLaw (p (R n))) := by
    refine ⟨(hd n).comp (S.sampleLaw n).measurable,?_⟩
    change μ.map (dec n ∘ S.samples n) = _
    rw [← Measure.map_map (hd n) (S.sampleLaw n).measurable,show μ.map (S.samples n) =
      (siteLaw (p (R n))).map (enc n) from (S.sampleLaw n).map_eq,
      Measure.map_map (hd n) (he n),show dec n ∘ enc n = id from funext (hdE n),Measure.map_id]
  have hAe (n : ℕ) : ∀ᵐ x ∂μ, sample n x = S.samples n x := by
    have hMeas : MeasurableSet {k | enc n (dec n k) = k} :=
      measurableSet_eq_fun ((he n).comp (hd n)) measurable_id
    have hSupport : ∀ᵐ k ∂((siteLaw (p (R n))).map (enc n)), enc n (dec n k) = k :=
      (ae_map_iff (he n).aemeasurable hMeas).2 (Eventually.of_forall (fun ω => congrArg (enc n) (hdE n ω)))
    have hh : ∀ᵐ k ∂μ.map (S.samples n), enc n (dec n k) = k := by
      rwa [show μ.map (S.samples n) = _ from (S.sampleLaw n).map_eq]
    exact (ae_map_iff (S.sampleLaw n).measurable.aemeasurable hMeas).1 hh
  have hh : ∀ᵐ x ∂μ, ∀ n, sample n x = S.samples n x := ae_all_iff.2 hAe
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => sample n x) atTop (𝓝 (S.limit x)) := by
    filter_upwards [S.converges,hh] with x hx hxe
    exact hx.congr (fun n => (hxe n).symm)
  exact ⟨S.Sample,S.sampleMS,μ,S.probability,
    ⟨config,hLaw,sample,S.limit,S.commonLaw.measurable,hLim,
      fun n x => E.realizes (R n) (hR n) (config n x)⟩,S.commonLaw⟩

def ShortcutQuadCofinalStateCouplings {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State]
    {D : ShortcutQuadTopology State} (E : ShortcutQuadStateEncoding D)
    (ν : Measure State) (p : ℝ → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
    Nonempty (ShortcutStateSequenceBundle (fun n => (siteLaw (p (R n))).map (E.encode (R n))) ν)

theorem ShortcutQuadCofinalStateCouplings.to_cofinal {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State] [MeasurableEq State]
    {D : ShortcutQuadTopology State} {E : ShortcutQuadStateEncoding D}
    {ν : Measure State} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (h : ShortcutQuadCofinalStateCouplings E ν p) : ShortcutQuadCofinalCouplings D ν p := by
  intro R hR₀ hR
  obtain ⟨S⟩ := h R hR₀ hR
  exact ⟨E.to_quadSequenceBundle hR₀ S⟩

#print axioms ShortcutQuadStateEncoding.to_quadSequenceBundle
#print axioms ShortcutQuadCofinalStateCouplings.to_cofinal

end KiwiLean.R404.Triangular
