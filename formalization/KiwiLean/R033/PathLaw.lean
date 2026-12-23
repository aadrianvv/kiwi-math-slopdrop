import KiwiLean.R033.ContinuousNoise
import KiwiLean.P4b.GaussianGrid
/-! Package a genuine continuous reference process in a reusable form.
This does not insert a persistence inequality or exponent as data. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
structure PathLaw (K:ℝ→ℝ→ℝ) where
  Ω:Type
  [space:MeasurableSpace Ω]
  μ:Measure Ω
  [prob:IsProbabilityMeasure μ]
  X:ℝ→Ω→ℝ
  meas:∀t,Measurable (X t)
  cont:∀ω,Continuous (fun t=>X t ω)
  gaussian:IsGaussianProcess X μ
  mean:∀t,(∫ω,X t ω ∂μ)=0
  covar:∀s t,cov[X s,X t;μ]=K s t
attribute [instance] PathLaw.space PathLaw.prob
def PathLaw.samples {K:ℝ→ℝ→ℝ} (L:PathLaw K) (ω:L.Ω) (t:ℝ):ℝ:=L.X t ω

theorem path_exists {K:ℝ→ℝ→ℝ} (h:ContinuousReference K):Nonempty (PathLaw K):=by
  obtain ⟨Ω,ms,μ,p,X,m,c,g,M,C⟩:=h;exact ⟨⟨Ω,μ,X,m,c,g,M,C⟩⟩
theorem PathLaw.grid {K:ℝ→ℝ→ℝ} (L:PathLaw K) {ι:Type} [Fintype ι] (t:ι→ℝ):
    Centered (L.μ.map (fun ω i=>L.X (t i) ω)) (fun i j=>K (t i) (t j)) :=
  centered_grid L.gaussian L.mean L.covar t
theorem PathLaw.scaled {K:ℝ→ℝ→ℝ} (L:PathLaw K) (σ:ℝ→ℝ) {ι:Type} [Fintype ι] (t:ι→ℝ):
    Centered (L.μ.map (fun ω i=>σ (t i)*L.X (t i) ω)) (fun i j=>σ (t i)*σ (t j)*K (t i) (t j)) := by
  refine centered_grid (K:=fun s u=>σ s*σ u*K s u) (L.gaussian.smul σ) ?_ ?_ t
  · intro j;simp [smul_eq_mul,integral_const_mul,L.mean]
  · intro i j
    simp only [smul_eq_mul,covariance_const_mul_left,covariance_const_mul_right,L.covar]
    ring
#print axioms path_exists
#print axioms PathLaw.scaled
end KiwiLean.R033
