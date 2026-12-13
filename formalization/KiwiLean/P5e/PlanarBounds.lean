import KiwiLean.P5e.PlanarLower
import KiwiLean.P5e.DirectWalk
import KiwiLean.P5e.StandardUpper

/-! Strict Brownian cell-exponent bounds and their lower-power counterpart for
actual isotropic and simple walks. This does not identify their exact exponents
or assert attainment of the Brownian dimensions. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory KiwiLean.P5d Restart Filter
open scoped NNReal ENNReal
noncomputable section

theorem standard_planar_gamma_bounds :
    (1:ℝ)/3 < gamma (wiener Pieces.unitCov) ∧ gamma (wiener Pieces.unitCov) < 1/2 :=
  ⟨standard_planar_gamma_gt_third, standard_planar_gamma_lt_half⟩

theorem standard_planar_walk_lower :
    ∃ r > (1:ℝ)/3, ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {X : Ω → ℕ → VectorD 2} {c : ℝ},
      WalkIID X (P : Measure Ω) → 0 < c →
      stepCovariance X (P : Measure Ω) = c • Pieces.unitCov →
      WalkLowerPowers P X r := by
  obtain ⟨_,ε,hε,hf,hs,hgain⟩ := standard_planar_inputs
  refine ⟨(1+ε)/3,by linarith,?_⟩
  intro Ω _ P X c h hp he
  exact Bonus.stop_walk_powers hε entrance_stop hf hs hgain h hp he

theorem standard_planar_simple_lower :
    ∃ r > (1:ℝ)/3, ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {Y : Ω → ℕ → Simple.Direction 2},
      Measurable Y → iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω) →
      (∀ n, HasLaw (fun ω ↦ Y ω n) (Simple.directions 2) (P : Measure Ω)) →
      ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ n : ℕ in atTop,
        (n:ℝ)^r < strictLis n (Simple.steps Y ω) ∧
          (n:ℝ)^r < weakLis n (Simple.steps Y ω) := by
  obtain ⟨_,ε,hε,hf,hs,hgain⟩ := standard_planar_inputs
  refine ⟨1/3+ε/6,by linarith,?_⟩
  intro Ω _ P Y hm hi hY
  exact Bonus.stop_simple_power hε entrance_stop hf hs hgain hm hi hY

#print axioms standard_planar_gamma_bounds
#print axioms standard_planar_walk_lower
#print axioms standard_planar_simple_lower
end
end KiwiLean.P5e
