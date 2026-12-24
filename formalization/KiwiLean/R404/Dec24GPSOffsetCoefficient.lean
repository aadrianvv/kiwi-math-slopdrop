import KiwiLean.R404.Dec24GPSRecenteredDiskDomain
import KiwiLean.R404.Dec24GPSRelativeOccupation

/-! No fitted block coefficients. At every site, including off-centre
sites, the exact reference probability in the wired-block approximation
is a single translated one-arm probability divided by one block-crossing
probability. The latter is shared by the entire block. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal

theorem reference_fraction {V : Set Site} (fin : V.Finite) {z : Site} (zin : z∈V)
    {r : ℝ} (close : euclideanRadius z≤r) :
    (reachLaw V r).real (occupiedSites V {z}) =
    armProb ((fun s : Site=>z+s) ⁻¹' V) / (siteLaw critical).real (reach V r) := by
  have E : occupiedSites V {z} = {ω | z∈wired V ω} := by ext w; simp [occupiedSites]
  have sub : {ω : Config | z∈wired V ω} ⊆ reach V r := fun _ h=>⟨z,h,close⟩
  rw [E,←anchored_wired_price zin,reachLaw,measureReal_def,cond_apply (reach_measurable fin _) _ _,
    inter_eq_self_of_subset_right sub,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
  rfl

#print axioms reference_fraction
end KiwiLean.R404.GPSOccupation
end
