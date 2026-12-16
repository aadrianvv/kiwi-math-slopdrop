import KiwiLean.R404.CriticalMicroscopicArm

/-!
# R404 critical input: unconditioned agreement of the two literal tests
-/

open Filter MeasureTheory ProbabilityTheory Set
open KiwiLean.R404.Triangular
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace R404CriticalStatement
noncomputable section

def half : Icc (0:ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩

def law : Measure Config :=
  Measure.infinitePi (fun _ : Site => bernoulliMeasure true false half)

def reaches (r : ℝ) : Set Config :=
  {ω | ∃ x ∈ originCluster ω, r ≤ ‖equilateral x‖}

theorem firstExit :
    ∃ c η C : ℝ, 0 < c ∧ 0 < η ∧ 0 < C ∧
      (∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48) * law.real (reaches r) - c| ≤ C * r^(-η) ∧
        |r^((5:ℝ)/48) * (colorsOnLaw (euclideanRussoDisk r) half).real
          (euclideanRussoEvent r) - c| ≤ C * r^(-η)) ∧
      Tendsto (fun r : ℝ => r^((5:ℝ)/48) * law.real (reaches r)) atTop (𝓝 c) := by
  obtain ⟨c,η,C,hc,hη,hC,_,test,lim⟩ := criticalDiskTests
  refine ⟨c,η,C,hc,hη,hC,?_,lim⟩
  filter_upwards [test,eventually_gt_atTop (0 : ℝ)] with r h hr
  have e := h.1
  rw [criticalRusso_read hr] at e
  exact ⟨e,h.1⟩

theorem conditional_check (r : ℝ) :
    (law[|{ω : Config | ω 0 = true}]).real (reaches r) = 2 * law.real (reaches r) :=
  criticalArm_given_open r

end
end R404CriticalStatement

#print CriticalDiskPurity
#print CenteredArmPivotalGrowth
#check criticalLocatedArm
#check microscopicArm_from_pivotal
#check multipoint_eq6_of_pivotal
#print axioms criticalDiskPurity
#print axioms criticalRusso_read
#print axioms criticalArm_given_open
#print axioms criticalDiskTests
#print axioms criticalLocatedArm
#print axioms microscopicArm_from_pivotal
#print axioms multipoint_eq6_of_pivotal
#print axioms R404CriticalStatement.firstExit
#print axioms R404CriticalStatement.conditional_check
