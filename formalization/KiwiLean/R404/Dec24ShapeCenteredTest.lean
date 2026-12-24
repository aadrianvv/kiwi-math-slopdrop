import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecificLimits.Normed

/-! K1613, §5. Centered Lipschitz test integrals are continuous on
finite measures whenever the chosen center is continuous. This is the
bounded-coordinate cutoff needed for the centered profile. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

def shiftedTest {E : Type*} [NormedAddCommGroup E] (φ : BoundedContinuousFunction E ℝ) (z : E) :
    BoundedContinuousFunction E ℝ := φ.compContinuous ⟨fun x => x-z,continuous_id.sub continuous_const⟩

theorem shifted_integral_diff_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : FiniteMeasure E) {φ : BoundedContinuousFunction E ℝ} {K : ℝ≥0}
    (lip : LipschitzWith K φ) (z w : E) :
    ‖(∫ x, φ (x-z) ∂(μ:Measure E))-(∫ x, φ (x-w) ∂(μ:Measure E))‖ ≤
      (K:ℝ)*dist z w*(μ.mass:ℝ) := by
  have iz : Integrable (fun x => φ (x-z)) (μ:Measure E) := BoundedContinuousFunction.integrable (μ:Measure E) (shiftedTest φ z)
  have iw : Integrable (fun x => φ (x-w)) (μ:Measure E) := BoundedContinuousFunction.integrable (μ:Measure E) (shiftedTest φ w)
  rw [←integral_sub iz iw]
  have h := norm_integral_le_of_norm_le_const (μ := (μ:Measure E))
    (f := fun x => φ (x-z)-φ (x-w)) (C := (K:ℝ)*dist z w)
    (Eventually.of_forall fun x => by
      rw [←dist_eq_norm]
      have H := lip.dist_le_mul (x-z) (x-w)
      have eq : dist (x-z) (x-w)=dist z w := by
        simp only [dist_eq_norm]
        rw [show (x-z)-(x-w)=w-z by abel,norm_sub_rev]
      rwa [eq] at H)
  change ‖∫ x, φ (x-z)-φ (x-w) ∂(μ:Measure E)‖≤_
  rw [measureReal_def,←FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] at h
  exact h

theorem continuous_centered_integral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {φ : BoundedContinuousFunction E ℝ} {K : ℝ≥0} (lip : LipschitzWith K φ)
    (b : FiniteMeasure E→E) (hb : Continuous b) :
    Continuous (fun μ : FiniteMeasure E => ∫ x, φ (x-b μ) ∂(μ:Measure E)) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  let f (ν : FiniteMeasure E) := ∫ x, φ (x-b ν) ∂(ν:Measure E)
  let g (ν : FiniteMeasure E) := ∫ x, φ (x-b μ) ∂(ν:Measure E)
  have cg : Continuous g := FiniteMeasure.continuous_integral_boundedContinuousFunction (shiftedTest φ (b μ))
  have bound : Tendsto (fun ν : FiniteMeasure E => (K:ℝ)*dist (b ν) (b μ)*(ν.mass:ℝ)) (𝓝 μ) (𝓝 0) := by
    have H : Continuous (fun ν : FiniteMeasure E => (K:ℝ)*dist (b ν) (b μ)*(ν.mass:ℝ)) :=
      ((hb.dist continuous_const).const_mul (K:ℝ)).mul (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)
    simpa only [dist_self,mul_zero,zero_mul] using H.tendsto μ
  have d : Tendsto (fun ν => f ν-g ν) (𝓝 μ) (𝓝 0) :=
    squeeze_zero_norm (fun ν => shifted_integral_diff_bound ν lip (b ν) (b μ)) bound
  have H := d.add (cg.tendsto μ)
  have eq : (fun ν => f ν-g ν+g ν)=f := by funext ν; ring
  rw [eq,zero_add] at H
  exact H

#print axioms continuous_centered_integral
end KiwiLean.R404.Shape
end
