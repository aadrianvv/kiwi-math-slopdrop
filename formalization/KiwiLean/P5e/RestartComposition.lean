import Mathlib.MeasureTheory.Measure.Prod

namespace KiwiLean.P5e.Restart
open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

/-- A fresh continuation may depend on the stopped position: a uniform lower
bound on each section still multiplies the prefix probability. -/
theorem continuation_bound {P : Measure Ω} {Q : Measure F} [SFinite Q]
    {A : Set Ω} {g : Ω → E} {f : Ω → F} {S : Set (E × F)} {c : ℝ≥0∞}
    (hA : MeasurableSet A) (hg : Measurable g) (hf : Measurable f)
    (hS : MeasurableSet S)
    (hjoint : (P.restrict A).map (fun x => (g x, f x)) =
      ((P.restrict A).map g).prod Q)
    (hsec : ∀ x ∈ A, c ≤ Q (Prod.mk (g x) ⁻¹' S)) :
    c * P A ≤ P (A ∩ (fun x => (g x, f x)) ⁻¹' S) := by
  have hp := hg.prodMk hf
  have he := congrArg (fun M : Measure (E × F) => M S) hjoint
  change ((P.restrict A).map (fun x => (g x, f x))) S =
    (((P.restrict A).map g).prod Q) S at he
  rw [Measure.map_apply hp hS, Measure.restrict_apply (hS.preimage hp), inter_comm,
    Measure.prod_apply hS, lintegral_map (measurable_measure_prodMk_left hS) hg] at he
  rw [he, ← Measure.restrict_apply_univ, ← lintegral_const]
  exact lintegral_mono_ae ((ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall hsec))

/-- The probability factors for entrance and insertion can be multiplied
before applying a uniform exit estimate at the random endpoint. The caller
must supply a stopped state carrying the joint law, rather than assuming
that the exit event itself is independent of the endpoint. -/
theorem three_stage_bound {P : Measure Ω} {Q : Measure F} [SFinite Q]
    {A T : Set Ω} {g : Ω → E} {f : Ω → F} {S : Set (E × F)}
    {a b c : ℝ≥0∞}
    (hA : MeasurableSet A) (hT : MeasurableSet T) (hg : Measurable g)
    (hf : Measurable f) (hS : MeasurableSet S)
    (ha : a ≤ P A) (hb : b * P A ≤ P (A ∩ T))
    (hjoint : (P.restrict (A ∩ T)).map (fun x => (g x, f x)) =
      ((P.restrict (A ∩ T)).map g).prod Q)
    (hsec : ∀ x ∈ A ∩ T, c ≤ Q (Prod.mk (g x) ⁻¹' S)) :
    a * b * c ≤ P ((A ∩ T) ∩ (fun x => (g x, f x)) ⁻¹' S) := by
  calc
    a * b * c = c * (b * a) := by ac_rfl
    _ ≤ c * P (A ∩ T) := mul_le_mul' le_rfl ((mul_le_mul' le_rfl ha).trans hb)
    _ ≤ _ := continuation_bound (hA.inter hT) hg hf hS hjoint hsec

#print axioms continuation_bound
#print axioms three_stage_bound

end
end KiwiLean.P5e.Restart
