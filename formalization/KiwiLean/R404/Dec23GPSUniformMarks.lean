import KiwiLean.R404.TriangularModel
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! The *actual* simultaneous near-critical coupling on independent uniform
site marks. This gives exact Bernoulli marginals at every bias, including
the two endpoints, and pointwise monotonicity on the same samples. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular.GPSMarks

abbrev Bias := Icc (0 : ℝ) 1

def threshold (p u : Bias) : Bool := decide (u ≤ p)

theorem measurable_threshold (p : Bias) : Measurable (threshold p) := by
  apply measurable_to_bool
  have e : threshold p ⁻¹' {true} = Iic p := by ext u; simp [threshold]
  rw [e]
  exact measurableSet_Iic

theorem measurePreserving_threshold (p : Bias) :
    MeasurePreserving (threshold p) volume (bernoulliMeasure true false p) := by
  refine ⟨measurable_threshold p, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply (measurable_threshold p) (measurableSet_singleton _)]
  cases b with
  | false =>
    have h : threshold p ⁻¹' {false} = Ioi p := by ext u; simp [threshold]
    rw [h, unitInterval.volume_Ioi, bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton _) (by simp) (by simp)]
    rw [← unitInterval.coe_symm_eq, ← unitInterval.coe_toNNReal (unitInterval.symm p),
      ENNReal.ofReal_coe_nnreal]
  | true =>
    have h : threshold p ⁻¹' {true} = Iic p := by ext u; simp [threshold]
    rw [h, unitInterval.volume_Iic, bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton _) (by simp) (by simp)]
    rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]

abbrev Marks := Site → Bias

def markLaw : Measure Marks := Measure.infinitePi fun _ : Site => (volume : Measure Bias)

instance : IsProbabilityMeasure markLaw := by unfold markLaw; infer_instance

def configuration (p : Bias) (marks : Marks) : Config := fun x => threshold p (marks x)

theorem measurePreserving_configuration (p : Bias) :
    MeasurePreserving (configuration p) markLaw (siteLaw p) := by
  have hm := measurable_threshold p
  refine ⟨Measurable.of_eval (fun x => hm.comp (measurable_pi_apply x)), ?_⟩
  unfold configuration markLaw siteLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => hm)]
  simp only [(measurePreserving_threshold p).map_eq]

theorem monotone_configuration (marks : Marks) {p q : Bias} (hpq : p ≤ q) :
    ∀ x, configuration p marks x = true → configuration q marks x = true := by
  intro x ho
  simpa only [configuration,threshold,decide_eq_true_eq] using
    (show marks x ≤ q from (of_decide_eq_true ho).trans hpq)

#print axioms measurePreserving_threshold
#print axioms measurePreserving_configuration
#print axioms monotone_configuration

end KiwiLean.R404.Triangular.GPSMarks
