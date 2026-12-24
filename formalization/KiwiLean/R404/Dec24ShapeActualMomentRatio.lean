import KiwiLean.R404.Dec24ShapeCommonLimitAssembly
import KiwiLean.R404.Dec24ShapeExactSmallRemainder

/-! K1613, §3: the continuous mixed evaluation products on the weak
Borel law are exactly the actual marked exact-mass atoms divided by
the literal cluster volume atom. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem exactShapeWeakLaw_mixed_ratio {m : ℕ} (a : Fin m→ShapeCompactTest)
    (p : Set.Icc (0:ℝ) 1) (n : ℕ) (R : ℝ) (pos : 0<fullVolumeMass p n) :
    (∫ μ, shapeMixedTest a μ ∂(exactShapeWeakLaw p n R pos : Measure (FiniteMeasure (ℝ×ℝ))))=
      markedAtom (fun i => (a i).val) p R n / fullVolumeMass p n := by
  change (∫ μ, shapeMixedTest a μ ∂Measure.map (exactShapeEmpirical R) (exactShapeSource p n pos : Measure Config))=_
  rw [integral_map (measurable_exactShapeWeakEmpirical R).aemeasurable
    (continuous_shapeMixedTest a).measurable.aestronglyMeasurable]
  change (∫ ω, shapeMixedTest a (exactShapeEmpirical R ω) ∂(siteLaw p)[| {ω | clusterVolume ω=(n:ℕ∞)}])=_
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_mul_inv]
  change (fullVolumeMass p n)⁻¹*markedAtom (fun i => (a i).val) p R n = _
  ring

#print axioms exactShapeWeakLaw_mixed_ratio
end KiwiLean.R404.Triangular
end
