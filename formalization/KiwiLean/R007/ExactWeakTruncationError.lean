import KiwiLean.R007.ExactWeakRecordTail
/-! Remove compact support from lattice-price convergence without
discarding any real mass on a moving outside space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal BoundedContinuousFunction

theorem bounded_record_integrable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {f:Ω→ℝ}{A:ℝ}(fm:AEStronglyMeasurable f μ)(fb:∀x,‖f x‖≤A):Integrable f μ:=
  Integrable.of_bound fm A (ae_of_all _ fb)

theorem truncation_price_error {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f w e:Ω→ℝ)(A B:ℝ)(fm:AEStronglyMeasurable f μ)(wm:AEStronglyMeasurable w μ)
    (em:AEStronglyMeasurable e μ)(fb:∀x,‖f x‖≤A)(wb:∀x,‖w x‖≤B)(eb:∀x,0≤e x ∧ e x≤1):
    |(∫x,f x*w x ∂μ)-(∫x,f x*(1-e x)*w x ∂μ)|≤(A*B)*(∫x,e x ∂μ):=by
  obtain ⟨x₀,_⟩:=(ae_of_all μ (fun _:Ω=>True.intro)).exists
  have nA:0≤A:=(norm_nonneg _).trans (fb x₀)
  have fw:Integrable (fun x=>f x*w x) μ:=bounded_record_integrable μ (fm.mul wm)
    (fun x=>by rw[norm_mul];exact mul_le_mul (fb x) (wb x) (norm_nonneg _) nA)
  have epow:Integrable e μ:=bounded_record_integrable μ em
    (fun x=>by rw[Real.norm_of_nonneg (eb x).1];exact (eb x).2)
  have fwe:Integrable (fun x=>f x*(1-e x)*w x) μ:=bounded_record_integrable μ
    ((fm.mul (aestronglyMeasurable_const.sub em)).mul wm) (A:=A*B) (by
      intro x;rw[norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (eb x).2)]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (sub_le_self 1 (eb x).1)).trans (fb x))
        (wb x) (norm_nonneg _) nA)
  rw [←integral_sub fw fwe,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_ae (fw.sub fwe).norm (epow.const_mul _)
  apply ae_of_all;intro x
  change ‖f x*w x-f x*(1-e x)*w x‖≤(A*B)*e x
  rw [show f x*w x-f x*(1-e x)*w x=(f x*w x)*e x by ring,norm_mul,norm_mul,Real.norm_of_nonneg (eb x).1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (fb x) (wb x) (norm_nonneg _) nA) (eb x).1

#print axioms truncation_price_error
end KiwiLean.R007.BlockFourier.MacroBridge
