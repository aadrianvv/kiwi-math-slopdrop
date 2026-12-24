import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

/-! K1613 Section 5: positivity of the pair-distance definition of
gyration for a nonatomic probability measure. The coordinate chart
may be the injective Euclidean realization of lattice coordinates. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set MeasureTheory Function
open scoped ENNReal

theorem nonatomic_diagonal_null {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (μ : Measure E) [NullSingletonClass μ] [IsFiniteMeasure μ] :
    (μ.prod μ) (Set.diagonal E) = 0 := by
  apply Measure.measure_prod_null_of_ae_null measurableSet_diagonal
  filter_upwards with x
  have H : Prod.mk x ⁻¹' Set.diagonal E = {x} := by
    ext y
    simp [Set.diagonal,eq_comm]
  rw [H]; exact measure_singleton x

def pairGyrationSq {E F : Type*} [MeasurableSpace E] [MetricSpace F]
    (μ : Measure E) (f : E → F) : ℝ :=
  (∫ p : E × E, dist (f p.1) (f p.2)^2 ∂(μ.prod μ))/2

theorem pairGyrationSq_pos {E F : Type*} [MeasurableSpace E] [MeasurableEq E]
    [MetricSpace F] (μ : Measure E) [NullSingletonClass μ] [IsProbabilityMeasure μ]
    (f : E → F) (hf : Injective f)
    (hi : Integrable (fun p : E × E => dist (f p.1) (f p.2)^2) (μ.prod μ)) :
    0 < pairGyrationSq μ f := by
  have H : Function.support (fun p : E × E => dist (f p.1) (f p.2)^2) =
      (Set.diagonal E)ᶜ := by
    ext p
    simp [Function.support,Set.diagonal,pow_eq_zero_iff,dist_eq_zero,hf.eq_iff]
  have mass : (μ.prod μ) (Set.diagonal E)ᶜ = 1 := by
    rw [measure_compl measurableSet_diagonal (measure_ne_top _ _),
      nonatomic_diagonal_null μ,measure_univ]
    simp
  have integral_pos : 0 < ∫ p : E × E, dist (f p.1) (f p.2)^2 ∂(μ.prod μ) := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi).mpr
    rw [H,mass]
    exact zero_lt_one
  exact half_pos integral_pos

#print axioms nonatomic_diagonal_null
#print axioms pairGyrationSq_pos
end KiwiLean.R404.Shape
end
