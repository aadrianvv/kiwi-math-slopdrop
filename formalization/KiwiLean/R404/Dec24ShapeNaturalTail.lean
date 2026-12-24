import KiwiLean.R404.Dec24ShapeRadiusCompactGrid
import KiwiLean.R404.Dec24ShapeProbabilityNormalize
/-! Read the actual radius at the mass-normalized scale, in the original
cardinality bias variable. The positive mass window may degenerate to [1,1]. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
theorem natural_radius_tail {Λ:ℝ} (t:CompactRadiusTail Λ 1 1):
    ∃C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,∀p:Set.Icc (0:ℝ) 1,
      |((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ)|≤Λ→∀K:ℝ,1≤K→
      conditionedRadius p n (K*shapeNaturalScale n)≤C*Real.exp (-(shapeRate/2*K)):=by
  obtain ⟨C,c0,hh⟩:=t
  have grow:Tendsto shapeNaturalScale atTop atTop:=
    (tendsto_rpow_atTop (div_pos one_pos volumeExponent_pos)).comp tendsto_natCast_atTop_atTop
  refine ⟨C,c0,?_⟩
  filter_upwards [grow.eventually hh] with n hn p bias K kp
  have exactD:(shapeNaturalScale n)^volumeExponent=(n:ℝ):=by
    rw [shapeNaturalScale,←Real.rpow_mul (Nat.cast_nonneg n),one_div,inv_mul_cancel₀ volumeExponent_pos.ne',Real.rpow_one]
  have exactW:(shapeNaturalScale n)^(3/4:ℝ)=(n:ℝ)^(36/91:ℝ):=by
    rw [shapeNaturalScale,←Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num [volumeExponent]
  have raw:|(p:ℝ)-1/2| *(shapeNaturalScale n)^(3/4:ℝ)≤Λ:=by
    simpa only [exactW,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (36/91:ℝ))] using bias
  exact hn p raw n (by rw [one_mul,exactD]) (by rw [one_mul,exactD]) K kp
#print axioms natural_radius_tail
end KiwiLean.R404.Triangular.Shape
