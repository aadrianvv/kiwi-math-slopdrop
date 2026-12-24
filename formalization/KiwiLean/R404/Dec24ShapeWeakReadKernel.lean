import KiwiLean.R404.Dec24ShapeLawCompactness
import Mathlib.Probability.Kernel.MeasurableIntegral
/-! Observe a random finite measure through the genuine weak Borel sigma
algebra. On the unit-mass locus its point-sampling kernel is the measure
itself (the harmless extension off that locus is the origin Dirac mass). -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
abbrev ShapeSpace:=FiniteMeasure (ℝ×ℝ)
theorem weak_borel_read:Measurable (fun μ:ShapeSpace=>(μ:Measure (ℝ×ℝ))):=by
  have closed (S:Set (ℝ×ℝ))(hS:IsClosed S):Measurable (fun μ:ShapeSpace=>(μ:Measure (ℝ×ℝ)) S):=by
    let δ (n:ℕ):ℝ:=1/((n:ℝ)+1)
    have dp(n:ℕ):0<δ n:=by dsimp [δ];positivity
    apply ENNReal.measurable_of_tendsto
      (f:=fun n (μ:ShapeSpace)=>∫⁻x,(thickenedIndicator (dp n) S x:ℝ≥0∞) ∂(μ:Measure (ℝ×ℝ)))
    · intro n
      exact (FiniteMeasure.continuous_lintegral_boundedContinuousFunction (thickenedIndicator (dp n) S)).measurable
    · apply tendsto_pi_nhds.mpr
      intro μ
      exact tendsto_lintegral_thickenedIndicator_of_isClosed (μ:Measure (ℝ×ℝ)) hS dp tendsto_one_div_add_atTop_nhds_zero_nat
  apply Measurable.measure_of_isPiSystem (μ:=fun μ:ShapeSpace=>(μ:Measure (ℝ×ℝ))) (S:={S:Set (ℝ×ℝ)|IsClosed S}) _ isPiSystem_isClosed closed (closed univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α:=ℝ×ℝ),borel_eq_generateFrom_isClosed]
def unitRead : Kernel ShapeSpace (ℝ×ℝ) where
  toFun μ := if μ.mass=1 then (μ:Measure (ℝ×ℝ)) else Measure.dirac 0
  measurable' := weak_borel_read.ite (measurableSet_eq_fun FiniteMeasure.continuous_mass.measurable measurable_const) measurable_const
theorem unitRead_eq {μ:ShapeSpace}(mass:μ.mass=1):unitRead μ=(μ:Measure (ℝ×ℝ)):=by
  change (if μ.mass=1 then _ else _)=_
  rw [ite_eq_left mass]
instance unitRead_markov:IsMarkovKernel unitRead:=by
  constructor
  intro μ
  by_cases h:μ.mass=1
  · rw [unitRead_eq h];exact ⟨by rw [←FiniteMeasure.ennreal_mass,h,ENNReal.coe_one]⟩
  · change IsProbabilityMeasure (if μ.mass=1 then _ else _)
    rw [ite_eq_right h];infer_instance
def barycenter (μ:ShapeSpace):ℝ×ℝ :=
  (∫ x:ℝ×ℝ,x.1 ∂unitRead μ,∫ x:ℝ×ℝ,x.2 ∂unitRead μ)
theorem measurable_barycenter:Measurable barycenter:=
  (measurable_fst.stronglyMeasurable.integral_kernel (κ:=unitRead)).measurable.prodMk
    (measurable_snd.stronglyMeasurable.integral_kernel (κ:=unitRead)).measurable
#print axioms weak_borel_read
#print axioms measurable_barycenter
end KiwiLean.R404.Triangular.Shape
