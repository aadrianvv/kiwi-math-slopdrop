import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
/-! Genuine all-direction polar disintegration for (not necessarily radial)
integrable energy densities; no manifold or angular formula assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set Metric
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem weighted_positive_radius (m:ℕ) (g:ℝ→ℝ) :
    (∫r:Ioi (0:ℝ),g r.1 ∂Measure.volumeIoiPow m) =
      ∫x in Ioi (0:ℝ),x^m*g x := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun x:ℝ=>(x^m).toNNReal • g x)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hx.out.le _),smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Full angular, radial Fubini identity for Haar measure in a finite-dimensional
real normed vector space. In contrast to the radial-function formula, g
may depend arbitrarily on direction, as does a Dirichlet energy density. -/
theorem actual_angular_disintegration (μ:Measure H) [μ.IsAddHaarMeasure]
    (g:H→ℝ) (gi:Integrable g μ) :
    (∫z,g z ∂μ) = ∫θ:sphere (0:H) 1,
      (∫r in Ioi (0:ℝ),r^(Module.finrank ℝ H-1)*g (r • (θ:H))) ∂μ.toSphere := by
  let e:=homeomorphUnitSphereProd H
  let K:=fun w:sphere (0:H) 1 × Ioi (0:ℝ) => g (e.symm w).val
  have E:K ∘ e = fun x:({0}ᶜ:Set H)=>g x.val := by ext x;simp [K]
  have sub : Integrable (fun x:({0}ᶜ:Set H)=>g x.val) (μ.comap ((↑):({0}ᶜ:Set H)→H)) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:H)).compl).mp gi.integrableOn
  have kp := μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (e.measurableEmbedding) (g:=K) |>.mp (E ▸ sub)
  calc
    _ = ∫x:({0}ᶜ:Set H),g x.val ∂(μ.comap ((↑):({0}ᶜ:Set H)→H)) := by
      rw [integral_subtype_comap (measurableSet_singleton (0:H)).compl g,restrict_compl_singleton]
    _ = ∫w,K w ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ H-1)) := by
      have hh:=μ.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding K
      change (∫x,(K ∘ e) x ∂_) = _ at hh
      rw [E] at hh
      exact hh
    _ = _ := by
      rw [integral_prod K kp]
      apply integral_congr_ae
      filter_upwards with θ
      change (∫r:Ioi (0:ℝ),K (θ,r) ∂_) = _
      simpa only [K,e,homeomorphUnitSphereProd_symm_apply_coe] using
        weighted_positive_radius (Module.finrank ℝ H-1) (fun r:ℝ=>g (r • (θ:H)))

#print axioms actual_angular_disintegration
end KiwiLean.S0003
