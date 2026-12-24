import KiwiLean.R404.Dec23GPSUniformMarks
import KiwiLean.R404.FiniteBernoulliMonotoneCoupling

noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane

def fill (T : Finset Site) (b : T → Bool) (x : Site) : Bool := if h : x ∈ T then b ⟨x,h⟩ else false

theorem restrict_law (T : Finset Site) (p : GPSMarks.Bias) :
    MeasurePreserving T.restrict (siteLaw p) (finiteColorLaw p) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply i.val),Measure.infinitePi_map_restrict' _⟩

#print axioms restrict_law
end KiwiLean.R404.Triangular.GPSPlane
