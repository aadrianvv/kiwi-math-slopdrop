import KiwiLean.R404.Dec23GPSUniformMarks
import KiwiLean.R404.Dec23ArmPriceReads
import KiwiLean.R404.TriangularCylinderHarris

/-! Spatially varying site probabilities on the common mark space.
The finite read sets below need not be rectangular or connected. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular.GPSMarks
open Pivotal

def variableLaw (f : Site → Bias) : Measure Config :=
  Measure.infinitePi fun x => bernoulliMeasure true false (f x)

instance (f : Site → Bias) : IsProbabilityMeasure (variableLaw f) := by
  unfold variableLaw
  infer_instance

def varied (f : Site → Bias) (m : Marks) : Config := fun x => threshold (f x) (m x)

theorem measurePreserving_varied (f : Site → Bias) :
    MeasurePreserving (varied f) markLaw (variableLaw f) := by
  refine ⟨Measurable.of_eval (fun x => (measurable_threshold (f x)).comp
    (measurable_pi_apply x)), ?_⟩
  unfold varied markLaw variableLaw
  rw [Measure.infinitePi_map_pi _ (fun x => measurable_threshold (f x))]
  simp only [fun x => (measurePreserving_threshold (f x)).map_eq]

theorem variable_inter (f : Site → Bias) {U V : Set Site} {E F : Set Config}
    (hU : U.Finite) (hV : V.Finite) (off : Disjoint U V) (hE : ReadsSites U E)
    (hF : ReadsSites V F) :
    (variableLaw f).real (E ∩ F) = (variableLaw f).real E * (variableLaw f).real F := by
  let : Finite U := hU.to_subtype
  let : Finite V := hV.to_subtype
  have indep : iIndepFun (fun (x : Site) (ω : Config) => ω x) (variableLaw f) :=
    iIndepFun_infinitePi (P := fun x : Site => bernoulliMeasure true false (f x))
      (X := fun _ => id) (fun _ => measurable_id)
  have I := iIndepFun.indepFun_set U V off indep (fun q => measurable_pi_apply q)
  rw [hE.preimage,hF.preimage]
  simp only [measureReal_def,← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact I.meas_inter ⟨_,(Set.to_countable _).measurableSet,rfl⟩
    ⟨_,(Set.to_countable _).measurableSet,rfl⟩

theorem variable_true (f : Site → Bias) (x : Site) :
    (variableLaw f).real {ω | ω x = true} = (f x : ℝ) := by
  change (variableLaw f).real ((fun ω : Config => ω x) ⁻¹' {true}) = (f x : ℝ)
  rw [← map_measureReal_apply (measurable_pi_apply x) (measurableSet_singleton true),
    variableLaw, Measure.infinitePi_map_eval,
    bernoulliMeasure_real_apply (f x) (measurableSet_singleton true)]
  simp

theorem cylinder_measurable {U : Set Site} {E : Set Config}
    (fin : U.Finite) (loc : ReadsSites U E) : MeasurableSet E := by
  let : Finite U := fin.to_subtype
  rw [loc.preimage]
  exact ((Set.to_countable _).measurableSet).preimage
    (Measurable.of_eval fun x => measurable_pi_apply x.val)

theorem variable_eq {f g : Site → Bias} {U : Set Site} {E : Set Config}
    (fin : U.Finite) (loc : ReadsSites U E) (agree : EqOn f g U) :
    (variableLaw f).real E = (variableLaw g).real E := by
  have m := cylinder_measurable fin loc
  rw [← (measurePreserving_varied f).measureReal_preimage m.nullMeasurableSet,
    ← (measurePreserving_varied g).measureReal_preimage m.nullMeasurableSet]
  congr 1
  ext ω
  exact loc _ _ fun x hx => by simp [varied, agree hx]

#print axioms variable_eq
#print axioms variable_inter
end KiwiLean.R404.Triangular.GPSMarks
