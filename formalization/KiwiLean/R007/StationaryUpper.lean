import KiwiLean.R007.RateConjugate
import KiwiLean.R007.CanonicalPersistenceRate
import KiwiLean.R007.GraphicalUpper
import KiwiLean.R007.GraphicalPower

/-! # The partition upper exponent is controlled by stationary persistence

Here the exponent is identified by the **actual** stationary cusp process
with covariance (1+|t|/2) exp(-|t|/2). Its countable observation event
uses a dense clipped rational grid. A continuous modification exists by
`Gaussian.continuous_white_field`. No local comparison, coupling, pin,
or spectral hypothesis is needed.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Classical Topology

/-- All realizations give the same log rate and stationary prefactor. -/
def StationaryPrefactor (θ D : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)},
    (∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) →
    Tendsto (fun t => exp (θ*t) * P.real (freeGrid J t)) atTop (𝓝 D) ∧
    Tendsto (fun t => -log (P.real (freeGrid J t))/t) atTop (𝓝 θ)

theorem stationary_upper :
    ∃ θ D : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ StationaryPrefactor θ D ∧
      ∀ σ : ℝ, σ < θ/2 →
        Tendsto (fun n : ℕ => (n:ℝ)^σ * (conjugateProbability n).toReal) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^σ * (graphicalProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨Ω,m,P,p,J,law⟩ := exists_family Driving
  obtain ⟨θ,D,hθ,hD,hg,h⟩ := Switch.Low.Rate.subcritical law
  refine ⟨θ,D,hθ,?_,hD,?_,?_⟩
  · by_contra! hlt
    obtain ⟨c,hc,hl⟩ := graphical_quarter_lower
    obtain ⟨n,hn,hu⟩ := (hl.and ((h (1/4) (by linarith)).eventually (gt_mem_nhds hc))).exists
    exact hu.not_ge hn.1
  · intro Ω' _ Q I law'
    have he (t : ℝ) : Q.real (freeGrid I t) = P.real (freeGrid J t) := by
      let v (i : ℚ) := load (KiwiLean.P4a.grid t i)
      have hm : MeasurableSet {z : ℚ → ℝ | ∀ i, z i ≤ 0} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
      exact congrArg ENNReal.toReal
        ((joint_gram_law law' law v v (fun _ _ => rfl)).measure_mem_eq hm)
    simp_rw [he]
    exact ⟨hg,log_rate_of_positive_prefactor hD hg⟩
  · intro σ hσ
    refine ⟨h σ hσ,tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (h σ hσ) (fun n => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun n => mul_le_mul_of_nonneg_left (Switch.graphical_le_conjugate n) (by positivity))⟩

#print axioms stationary_upper
end KiwiLean.R007
