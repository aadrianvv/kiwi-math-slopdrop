import KiwiLean.R398.ArmDomain

/-! Critical product-law reversal, separated from the unrelated cluster-diameter transfer. -/
namespace KiwiLean.R398
open MeasureTheory ProbabilityTheory Set Real
open KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal
noncomputable section

def flipColors (ω : Config) : Config := fun x => !ω x

theorem measurable_flipColors : Measurable flipColors :=
  Measurable.of_eval fun x => (Measurable.of_discrete (f := Bool.not)).comp (measurable_pi_apply x)

theorem criticalLaw_map_flip : (siteLaw critical).map flipColors = siteLaw critical := by
  change (Measure.infinitePi (fun _ : Site => bernoulliMeasure true false critical)).map
    (fun ω x => !ω x) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete)]
  change (Measure.infinitePi (fun _ : Site => (bernoulliMeasure true false critical).map Bool.not)) =
    Measure.infinitePi (fun _ : Site => bernoulliMeasure true false critical)
  simp only [map_bernoulliMeasure,Bool.not_true,Bool.not_false]
  have h : unitInterval.symm critical = critical := by
    apply Subtype.ext
    norm_num [critical,unitInterval.symm]
  simp only [bernoulliMeasure_def,h,add_comm]

#print axioms criticalLaw_map_flip
end
end KiwiLean.R398
