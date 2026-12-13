module

public import KiwiLean.P5a.SpreadStream

/-! # Integrating the first block at a fixed trailing stream

The good-block estimate is only needed on a Borel cylinder. Given the
entire trailing stream, that first block still has its original law. -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

private theorem same_indicator {α β : Type*} {U : Set α} {V : Set β} {x : α} {y : β}
    (h : x ∈ U ↔ y ∈ V) :
    U.indicator (fun _ => (1:ℝ)) x = V.indicator (fun _ => (1:ℝ)) y := by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (h.mp hx)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt h.mpr hx)]

private def cut (L : ℕ) (x : ℕ → ℝ) (i : ℕ) := if i < L then x i else 0

private theorem cut_meas (h : IID X μ) (L : ℕ) :
    Measurable[walkPast h.meas L] (cut L ∘ sample X) := by
  refine path_meas (fun i => ?_)
  by_cases hi : i < L
  · simpa only [Function.comp_apply,cut,sample,ite_eq_left hi] using measurable_walkPast h.meas hi
  · simp [cut,hi]

theorem freeze (h : IID X μ) {L : ℕ} {B : Set (ℕ → ℝ)} (hB : MeasurableSet B)
    {U : Set ((ℕ → ℝ) × (ℕ → ℝ))} (hU : MeasurableSet U)
    (hpre : ∀ y x x' : ℕ → ℝ, (∀ i < L, x i = x' i) → ((y,x) ∈ U ↔ (y,x') ∈ U))
    (hdom : ∀ y x, (y,x) ∈ U → y ∈ B)
    {D : ℝ} (hb : ∀ y ∈ B, μ.real {ω | (y,sample X ω) ∈ U} ≤ D) :
    μ.real {ω | (shift L (sample X ω), sample X ω) ∈ U} ≤ D * μ.real (sample X ⁻¹' B) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let Y := shift L ∘ sample X
  let W := cut L ∘ sample X
  have hY : Measurable Y := (measurable_shift L).comp h.sample_meas
  have hY' : Measurable[MeasurableSpace.comap Y inferInstance] Y := comap_measurable _
  have hp : MeasurableSpace.comap Y inferInstance ≤ m := hY.comap_le
  have hW : Measurable W := (cut_meas h L).mono ((walkPast h.meas).le L) le_rfl
  have hind : Indep (MeasurableSpace.comap Y inferInstance) (MeasurableSpace.comap W inferInstance) μ :=
    indep_of_indep_of_le_right (stream_indep h L).symm (cut_meas h L).comap_le
  let f (z : Ω × (ℕ → ℝ)) := U.indicator (fun _ => (1:ℝ)) (Y z.1,z.2)
  have hf : Measurable[(MeasurableSpace.comap Y inferInstance).prod inferInstance] f :=
    (measurable_const.indicator hU).comp ((hY'.comp measurable_fst).prodMk measurable_snd)
  let E := {ω | (shift L (sample X ω),sample X ω) ∈ U}
  have hmE : MeasurableSet E := hU.preimage (hY.prodMk h.sample_meas)
  have he (ω x : Ω) : f (ω,W x) = U.indicator (fun _ => (1:ℝ)) (Y ω,sample X x) := by
    have hh := hpre (Y ω) (W x) (sample X x) (by intro i hi; simp [W,cut,hi])
    exact same_indicator hh
  have hdiag : (fun ω => f (ω,W ω)) = E.indicator (1 : Ω → ℝ) := by
    funext ω
    rw [he]
    exact same_indicator (U := U) (V := E) (x := (Y ω,sample X ω)) (y := ω) Iff.rfl
  have hi : Integrable (fun ω => f (ω,W ω)) μ := by
    rw [hdiag]
    exact (integrable_const _).indicator hmE
  have hc := condExp_stream hp hW hind hf hi
  have hmB : MeasurableSet (Y ⁻¹' B) := hB.preimage hY
  have heB : μ.real (Y ⁻¹' B) = μ.real (sample X ⁻¹' B) :=
    congrArg ENNReal.toReal ((h.shift_law L).measure_mem_eq hB)
  change μ.real E ≤ _
  rw [← integral_indicator_one hmE,← hdiag,← integral_condExp hp]
  refine (integral_mono_ae integrable_condExp ((integrable_const D).indicator hmB) ?_).trans_eq ?_
  · filter_upwards [hc] with ω hω
    rw [hω]
    let T := {x | (Y ω,sample X x) ∈ U}
    have hmT : MeasurableSet T := hU.preimage (measurable_const.prodMk h.sample_meas)
    have hsec : (fun x => f (ω,W x)) = T.indicator (1 : Ω → ℝ) := by
      funext x
      rw [he]
      exact same_indicator (U := U) (V := T) (x := (Y ω,sample X x)) (y := x) Iff.rfl
    rw [hsec,integral_indicator_one hmT]
    by_cases hw : Y ω ∈ B
    · rw [Set.indicator_of_mem (show ω ∈ Y ⁻¹' B from hw)]
      exact hb _ hw
    · have h₀ : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hw (hdom _ _ hx)
      rw [Set.indicator_of_notMem (show ω ∉ Y ⁻¹' B from hw),h₀,measureReal_empty]
  · rw [integral_indicator hmB,setIntegral_const,smul_eq_mul,heB,mul_comm]

end KiwiLean.P5a.Spread
