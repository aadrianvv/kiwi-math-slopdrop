import KiwiLean.S0003.BallChartDensityRead
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! Bind all three terms of the two-collar estimate to actual pulled
Dirichlet and squared-value fields. The inner domains use the disjoint
images; outer domains only use the single global Poincaré bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal NNReal
variable {H X:Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem physical_chart_reads (μ:Measure H) (ξ:Measure X) (φ:H→X) (φm:Measurable φ)
    (J:H→ℝ≥0∞) (j:ℝ≥0) (jp:0<j) {U V:Set H} {m:Set X}
    (um:MeasurableSet U) (vm:MeasurableSet V) (mm:MeasurableSet m) (sub:U⊆V) (pr:MapsTo φ U m)
    (low:∀x∈V,(j:ℝ≥0∞)≤J x) (chart:((μ.restrict V).withDensity J).map φ≤ξ)
    (v w:H→ℝ) (g F:X→ℝ) (vi:IntegrableOn v V μ) (wi:IntegrableOn w V μ)
    (gi:Integrable g ξ) (g0:∀x,0≤g x) (fi:Integrable (fun x=>(F x)^2) ξ)
    {Q P:ℝ} (q0:0≤Q) (eng:∀x∈V,v x≤Q*g (φ x)) (val:∀x∈V,w x=(F (φ x))^2)
    (poin:(∫x,(F x)^2 ∂ξ)≤P*(∫p,g p ∂ξ)) :
    (∫x in U,v x ∂μ)≤(Q/(j:ℝ))*(∫p in m,g p ∂ξ) ∧
    (∫x in V,v x ∂μ)≤(Q/(j:ℝ))*(∫p,g p ∂ξ) ∧
    (∫x in V,w x ∂μ)≤(P/(j:ℝ))*(∫p,g p ∂ξ) := by
  have iv:∀ᵐx ∂μ.restrict V,x∈V:=ae_restrict_mem vm
  have iu:∀ᵐx ∂μ.restrict U,x∈U:=ae_restrict_mem um
  have l:=chart_jacobian_restrict μ ξ φ φm J um vm mm sub pr chart
  refine ⟨chart_density_read (μ.restrict U) (ξ.restrict m) φ φm J j jp
    (iu.mono (fun _ hx=>low _ (sub hx))) l v (vi.mono_set sub) g gi.integrableOn g0 q0
    (iu.mono (fun _ hx=>eng _ (sub hx))),?_,?_⟩
  · exact chart_density_read (μ.restrict V) ξ φ φm J j jp (iv.mono low) chart v vi g gi g0 q0
      (iv.mono eng)
  · have step:=chart_density_read (μ.restrict V) ξ φ φm J j jp (iv.mono low) chart w wi
      (fun p=>(F p)^2) fi (fun _=>sq_nonneg _) (show (0:ℝ)≤1 by norm_num)
      (iv.mono (fun x hx=>by simpa only [one_mul] using (val x hx).le))
    have step2:=mul_le_mul_of_nonneg_left poin (show (0:ℝ)≤1/(j:ℝ) by positivity)
    exact step.trans (step2.trans_eq (by ring))

#print axioms physical_chart_reads
end KiwiLean.S0003
