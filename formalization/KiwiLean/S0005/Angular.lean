import KiwiLean.S0005.Occupation
import KiwiLean.S0005.PlanarMoments
import KiwiLean.S0005.ModeRecovery
import Mathlib.MeasureTheory.Group.Circle

/-! S0005. The observed angular probability measure on the unit circle.
The convention at zero is irrelevant because the Brownian path spends
zero time there almost surely. All Fourier coefficients are continuous
on the probability measures with their weak topology. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Filter Topology BoundedContinuousFunction
set_option autoImplicit false

abbrev AngularLaw := ProbabilityMeasure Circle

def phase (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / (‖z‖ : ℂ),mem_sphere_zero_iff_norm.mpr
    (by simp [div_self (norm_ne_zero_iff.mpr h)])⟩

theorem phase_measurable : Measurable phase := by
  rw [Circle.measurable_iff]
  have e (z : ℂ) : (phase z : ℂ) = if z = 0 then 1 else z/(‖z‖:ℂ) := by
    unfold phase
    by_cases hz : z = 0 <;> simp [hz]
  simp_rw [e]
  exact Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const (by fun_prop)

def angular (w : ℝ → ℂ) : AngularLaw := unitTime.map (phase ∘ w)
def fourier (k : ℤ) (ν : AngularLaw) : ℂ := ∫ u, (u:ℂ)^k ∂(ν : Measure Circle)

theorem fourier_continuous (k : ℤ) : Continuous (fourier k) := by
  let f : Circle →ᵇ ℂ := mkOfCompact ⟨fun u => (u:ℂ)^k,
    continuous_subtype_val.zpow₀ k (fun u => Or.inl (Circle.coe_ne_zero u))⟩
  rw [continuous_iff_continuousAt]
  intro ν
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 ν)) f

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ → Ω → ℂ}
theorem Brownian.ae_nonzero (h : Brownian μ W) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(unitTime : Measure ℝ), W s ω ≠ 0 := by
  have meas : MeasurableSet {x : ℝ × Ω | W x.1 x.2 ≠ 0} :=
    h.measurable (measurableSet_singleton (0:ℂ)).compl
  apply (Measure.ae_ae_comm (μ := (unitTime : Measure ℝ)) (ν := μ) (p := fun s ω => W s ω ≠ 0) meas).mp
  change ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1), ∀ᵐ ω ∂μ, W s ω ≠ 0
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact h.nonzero hs.1 hs.2

omit [IsProbabilityMeasure μ] in
theorem Brownian.path_measurable (h : Brownian μ W) (ω : Ω) : Measurable (fun s => W s ω) :=
  h.measurable.comp (measurable_id.prodMk measurable_const)

theorem Brownian.angular_coeff (h : Brownian μ W) (k : ℤ) :
    ∀ᵐ ω ∂μ, fourier k (angular (fun s => W s ω)) = (Observations.path W).U ⟨0,k⟩ ω := by
  filter_upwards [h.ae_nonzero] with ω hw
  rw [fourier,angular,ProbabilityMeasure.toMeasure_map,
    integral_map (phase_measurable.comp (h.path_measurable ω)).aemeasurable
      ((continuous_subtype_val : Continuous (fun u : Circle => (u:ℂ))).zpow₀ k (fun u => Or.inl (Circle.coe_ne_zero u))).measurable.aestronglyMeasurable]
  apply integral_congr_ae (μ := (unitTime : Measure ℝ))
  filter_upwards [hw] with s hs
  simp [phase,hs,Mode.H,harmonic]

theorem Brownian.recover_of_dynkin (h : Brownian μ W)
    (d : DynkinMoments μ (Observations.path W)) :
    ∃ D : AngularLaw → PlaneLaw, @Measurable _ _ (borel AngularLaw) (borel PlaneLaw) D ∧
      ∀ᵐ ω ∂μ, D (angular (fun s => W s ω)) = occupation (fun s => W s ω) := by
  let : MeasurableSpace AngularLaw := borel AngularLaw
  have : BorelSpace AngularLaw := ⟨rfl⟩
  refine occupation_of_modes (μ := μ) (g := fun ω => angular (fun s => W s ω))
    (W := W) h.path_measurable h.continuous (d.recover ?_)
  exact fun k => ⟨fourier k,(fourier_continuous k).measurable,h.angular_coeff k⟩

#print axioms Brownian.recover_of_dynkin
end KiwiLean.S0005
