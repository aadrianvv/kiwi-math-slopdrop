import KiwiLean.P4b.DyadicGuard
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! A simultaneous continuous version, agreeing at each prescribed time. -/
namespace KiwiLean.P4b.Dyadic
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {b : ℝ}

def controlled (X : ℝ → Ω → ℝ) (b : ℝ) : Set Ω :=
  {ω | ∀ K : ℕ, ∃ d : ℕ, Guard K b d (fun x ↦ X x ω)}

lemma controlled_meas (hm : ∀ t, Measurable (X t)) :
    MeasurableSet (controlled X b) := by
  simp only [controlled, Guard, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun d ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (continuous_abs.measurable.comp ((hm _).sub (hm _))) measurable_const

theorem version [IsFiniteMeasure P] (hm : ∀ t, Measurable (X t))
    (hb : 0 ≤ b) (hb' : b < 1) (hg : ∀ᵐ ω ∂P, ω ∈ controlled X b)
    (ht : ∀ t, TendstoInMeasure P (fun n ↦ X (grid n t)) atTop (X t)) :
    ∃ B : ℝ → Ω → ℝ, (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧
        ∀ t, X t =ᵐ[P] B t := by
  classical
  let B := fun t ω ↦ if ω ∈ controlled X b then extension (fun x ↦ X x ω) t else 0
  have he (ω : Ω) (hω : ω ∈ controlled X b) (x : ℝ) :
      Tendsto (fun n ↦ X (grid n x) ω) atTop (𝓝 (B x ω)) := by
    obtain ⟨K,hK⟩ := exists_nat_gt |x|
    obtain ⟨d,hd⟩ := hω K
    rw [show B x ω = extension (fun x ↦ X x ω) x by simp [B,hω]]
    exact hd.limit hb hb' (Nat.cast_nonneg _) hK.le
  refine ⟨B,?_,?_,?_⟩
  · intro t
    refine measurable_of_tendsto_metrizable
      (f := fun n ω ↦ if ω ∈ controlled X b then X (grid n t) ω else 0)
      (fun n ↦ (hm _).ite (controlled_meas hm) measurable_const) (tendsto_pi_nhds.mpr ?_)
    intro ω
    by_cases h : ω ∈ controlled X b
    · simpa only [ite_eq_left h] using he ω h t
    · simpa only [B, ite_eq_right h] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  · intro ω
    by_cases h : ω ∈ controlled X b
    · simp only [B,ite_eq_left h]
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨K,hK⟩ := exists_nat_gt |x|
      obtain ⟨d,hd⟩ := h K
      exact hd.continuousAt hb hb' (Nat.cast_nonneg _) hK
    · simp only [B,ite_eq_right h]
      exact continuous_const
  · intro t
    exact tendstoInMeasure_ae_unique (ht t) (tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hm _).aestronglyMeasurable) (hg.mono fun ω hω ↦ he ω hω t))

#print axioms version
end
end KiwiLean.P4b.Dyadic
