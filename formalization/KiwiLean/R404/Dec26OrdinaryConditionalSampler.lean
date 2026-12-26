import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation
import Mathlib.MeasureTheory.Measure.Prod

/-! Any coupling of *just the observable* of a standard Borel source lifts to
a coupling of its original source. One extra uniform variable works for a
countable family; no independence between the meshes need be imposed. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Function Set Filter MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal ProbabilityTheory
variable {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
    [Nonempty S] [StandardBorelSpace S] [MeasurableEq E]

theorem sample_over_observation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Measure S) [IsProbabilityMeasure π] (f : S → E) (mf : Measurable f)
    (U : Ω → E) (mp : MeasurePreserving U μ (π.map f)) :
    ∃ F : Ω × I → S, MeasurePreserving F (μ.prod volume) π ∧
      ∀ᵐ z ∂μ.prod (volume : Measure I), f (F z) = U z.1 := by
  let κ := condDistrib (id : S → S) f π
  obtain ⟨pick,mr,law⟩ := κ.exists_measurable_map_eq_unitInterval
  let G (z : E × I) : E × S := (z.1,pick z.1 z.2)
  have mG : Measurable G := measurable_fst.prodMk mr
  have joint : MeasurePreserving G ((π.map f).prod volume) (π.map fun w => (f w,w)) := by
    refine ⟨mG,?_⟩
    refine Eq.trans ?_ (compProd_map_condDistrib (μ := π) mf.aemeasurable (show AEMeasurable (fun w : S => w) π from measurable_id.aemeasurable))
    ext s hs
    rw [Measure.map_apply mG hs,Measure.prod_apply (mG hs),Measure.compProd_apply hs]
    apply lintegral_congr
    intro e
    change volume ((pick e) ⁻¹' (Prod.mk e ⁻¹' s)) = κ e (Prod.mk e ⁻¹' s)
    rw [← law e,Measure.map_apply mr.of_uncurry_left (measurable_prodMk_left hs)]
  let F (z : Ω × I) : S := pick (U z.1) z.2
  have both : MeasurePreserving (fun z : Ω × I => (U z.1,F z))
      (μ.prod volume) (π.map fun w => (f w,w)) :=
    joint.comp (mp.prod (MeasurePreserving.id (volume : Measure I)))
  use F
  constructor
  · have snd : MeasurePreserving (Prod.snd : E × S → S) (π.map fun w => (f w,w)) π := by
      refine ⟨measurable_snd,?_⟩
      calc
        _ = π.map ((Prod.snd : E × S → S) ∘ fun w : S => (f w,w)) :=
          Measure.map_map measurable_snd (show Measurable (fun w : S => (f w,w)) from mf.prodMk measurable_id)
        _ = π := Measure.map_id
    exact snd.comp both
  · apply both.quasiMeasurePreserving.ae (p := fun v : E × S => f v.2 = v.1)
    apply (ae_map_iff (mf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (mf.comp measurable_snd) measurable_fst)).mpr
    exact Eventually.of_forall fun _ => rfl

#print axioms sample_over_observation
end KiwiLean.R404.OrdinaryGraph
end
