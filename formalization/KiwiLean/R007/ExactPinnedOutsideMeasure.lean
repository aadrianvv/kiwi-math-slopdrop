import KiwiLean.R007.TwoSizeFiberLikelihood
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! Push the exact TWO integer area fibers to the complete outside
record. The joint likelihood is their product and identifies the
whole finite measure, not just its unmarked mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

def twoPins {Ω:Type*}(T U:Ω→ℕ)(n m:ℕ):Set (Ω×(ℕ×ℕ)) :=
  {z|T z.1+z.2.1=n ∧ U z.1+z.2.2=m}

def outsidePin {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(ν η:Measure ℕ)(T U:Ω→ℕ)(n m:ℕ):Measure Ω:=
  ((μ.prod (ν.prod η)).restrict (twoPins T U n m)).map Prod.fst

theorem residual_mem_unit (ν:Measure ℕ)[IsProbabilityMeasure ν](n t:ℕ):
    0≤residualMass ν n t ∧ residualMass ν n t≤1:=by
  unfold residualMass
  split_ifs;exact ⟨measureReal_nonneg,measureReal_le_one⟩;norm_num

theorem outsidePin_exact {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (ν η:Measure ℕ)[IsProbabilityMeasure ν][IsProbabilityMeasure η](T U:Ω→ℕ)
    (ht:Measurable T)(hu:Measurable U)(n m:ℕ):
    outsidePin μ ν η T U n m=μ.withDensity (fun x=>ENNReal.ofReal
      (residualMass ν n (T x)*residualMass η m (U x))):=by
  let f:=fun x=>residualMass ν n (T x)*residualMass η m (U x)
  have fm:Measurable f:=((measurable_of_countable (residualMass ν n)).comp ht).mul
     ((measurable_of_countable (residualMass η m)).comp hu)
  have fn(x):0≤f x:=mul_nonneg (residual_mem_unit ..).1 (residual_mem_unit ..).1
  have fb(x):‖f x‖≤1:=by
    rw [Real.norm_of_nonneg (fn x)]
    exact (mul_le_of_le_one_right (residual_mem_unit _ _ _).1 (residual_mem_unit _ _ _).2).trans (residual_mem_unit _ _ _).2
  ext s hs
  rw [outsidePin,Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs),withDensity_apply _ hs]
  change ((μ.prod (ν.prod η)) (Prod.fst ⁻¹' s ∩ twoPins T U n m))=∫⁻x in s,ENNReal.ofReal (f x) ∂μ
  have fi:Integrable f (μ.restrict s):=Integrable.of_bound fm.aestronglyMeasurable 1 (ae_of_all _ fb)
  rw [←ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ fn)]
  have I:=two_size_fiber_weight μ ν η T U ht hu s hs n m
  rw [←I,ofReal_measureReal (measure_ne_top _ _)]
  rfl

theorem outsidePin_test {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (ν η:Measure ℕ)[IsProbabilityMeasure ν][IsProbabilityMeasure η](T U:Ω→ℕ)
    (ht:Measurable T)(hu:Measurable U)(n m:ℕ)(f:Ω→ℝ):
    (∫x,f x ∂outsidePin μ ν η T U n m)=(∫x,f x*(residualMass ν n (T x)*residualMass η m (U x)) ∂μ):=by
  rw [outsidePin_exact μ ν η T U ht hu n m]
  let w:=fun x=>residualMass ν n (T x)*residualMass η m (U x)
  have wm:Measurable w:=((measurable_of_countable (residualMass ν n)).comp ht).mul
     ((measurable_of_countable (residualMass η m)).comp hu)
  change (∫x,f x ∂μ.withDensity (ENNReal.ofReal ∘ w))=(∫x,f x*w x ∂μ)
  rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp wm)
         (ae_of_all μ (fun _=>ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae;apply ae_of_all;intro x
  change (ENNReal.ofReal (w x)).toReal • f x=f x*w x
  rw [ENNReal.toReal_ofReal (show 0≤w x from mul_nonneg (residual_mem_unit ..).1 (residual_mem_unit ..).1),smul_eq_mul]
  exact mul_comm _ _

#print axioms outsidePin_exact
#print axioms outsidePin_test
end KiwiLean.R007.BlockFourier.MacroBridge
