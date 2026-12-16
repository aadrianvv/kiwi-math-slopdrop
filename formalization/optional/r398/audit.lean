import KiwiLean.R398.SharpOneArm

/-!
# R398 statement check

This restates the ranked conclusions using the independent fair
site law, the actual boundary walk, and the diameter of the set of
cluster centers. It typechecks by direct application of the final
theorem, with no transport lemmas or further hypotheses.
-/

open KiwiLean.R398
open KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace R398Statement
noncomputable section

def law : Measure Config :=
  Measure.infinitePi (fun _ : Site => bernoulliMeasure true false
    (⟨1/2, by constructor <;> norm_num⟩ : Icc (0:ℝ) 1))

def admissible (U : Set Site) : Prop :=
  U.Finite ∧ 0 ∈ U ∧ (∀ x ∈ U, Walk U 0 x) ∧
  ∀ x ∉ U, ∀ R : ℝ, ∃ y, Walk Uᶜ x y ∧ R < ‖equilateral y‖

def R (U : Set Site) : ℝ := crad (interior (⋃ x ∈ U, tile x))

def reaches (U : Set Site) : Set Config :=
  {ω | ∃ x ∈ U, Walk ({s | ω s = true} ∩ U) 0 x ∧ ∃ y ∉ U, adjacent x y}

def diameter (ω : Config) : ℝ≥0∞ :=
  Metric.ediam (equilateral '' insert (0 : Site) (originCluster ω))

theorem ranked :
    ∃ η a d : ℝ, 0 < η ∧ 0 < a ∧ 0 < d ∧
      (∃ K R₀ : ℝ, 0 < K ∧ ∀ U, admissible U → R₀ ≤ R U →
        |(R U)^((5:ℝ)/48) * law.real (reaches U) - a| ≤ K * (R U)^(-η)) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48) * law.real {ω | ∃ x ∈ originCluster ω, r ≤ ‖equilateral x‖} - a| ≤
          K * r^(-(min η 1))) ∧
      (0 < graphCoefficient a ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48) * law.real {ω | ∃ x ∈ originCluster ω, r < (graphRange x:ℝ)}
          - graphCoefficient a| ≤ K * r^(-(min η 1))) ∧
      Tendsto (fun n : ℕ => gridCoefficient ((2*n)^2) (polygonCoefficient a n)) atTop (𝓝 d) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48) * law.real {ω | ENNReal.ofReal r < diameter ω}/d - 1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48) * law.real (eitherColorDiameterEvent r)/(2*d) - 1| ≤
          C*(log (log r)/log r)^2 :=
  sharpOneArm

end
end R398Statement

#print DomainCharts
#print MarkedCardy
#print SC.FourthPair
#print gridCoefficient
#print polygonCoefficient
#print graphCoefficient
#print eitherColorDiameterEvent
#check graphRange_shortest
#check sharpOneArm
#print axioms domainCharts
#print axioms ringGap
#print axioms KS.Hex.through_order
#print axioms KS.Hex.boundaryPairs_actual
#print axioms KS.Hex.fourthPair_actual
#print axioms markedCardy
#print axioms graphRange_shortest
#print axioms graphPrefactor_of_uniform
#print axioms paperGrid_limit
#print axioms sharpOneArm
#print axioms R398Statement.ranked
