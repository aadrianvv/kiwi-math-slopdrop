import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! If two observations of one sample are independent, their full columns
from an iid sample have the product of the two iid marginal laws. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory
variable {ι Ω A B : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

theorem iid_split_law (μ : Measure Ω) [IsProbabilityMeasure μ] {a : Ω → A} {b : Ω → B}
    (ha : Measurable a) (hb : Measurable b) (hi : IndepFun a b μ) :
    (Measure.pi (fun _ : ι => μ)).map
      (fun x => (fun i => a (x i), fun i => b (x i))) =
      (Measure.pi (fun _ : ι => μ.map a)).prod (Measure.pi (fun _ : ι => μ.map b)) := by
  let f (x : Ω) : A × B := (a x,b x)
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B ι
  have hf : Measurable f := ha.prodMk hb
  have he : μ.map f = (μ.map a).prod (μ.map b) := hi.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable
  have ep := measurePreserving_arrowProdEquivProdArrow A B ι (fun _ => μ.map a) (fun _ => μ.map b)
  have hpi : Measurable (fun x : ι→Ω => fun i => f (x i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  change (Measure.pi (fun _ : ι => μ)).map (e ∘ fun x i => f (x i)) = _
  rw [← Measure.map_map e.measurable hpi,
    Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  simp_rw [he]
  exact ep.map_eq

end KiwiLean.S0006
#print axioms KiwiLean.S0006.iid_split_law
