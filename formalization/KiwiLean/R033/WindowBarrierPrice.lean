import KiwiLean.R033.SechUnitPrice
import KiwiLean.R007.GaussianBlockPrice
/-! An actual finite cutoff of the stationary Kac white-noise representation.
Relative cost of changing a unit block, uniformly in window, original
barrier, outside constraints and outside-event rarity. The abstract
Gaussian blending and association theorems are reused from R007. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real MeasureTheory ProbabilityTheory Set KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem window_cov_nonneg {a b:ℝ} (ab:a<b) (Q:PathLaw (windowKernel a b)) (s t:ℝ):
    0≤cov[Q.X s,Q.X t;Q.μ]:=by
  rw [Q.covar]
  exact (mul_nonneg (mul_nonneg (scale_pos s ab).le (scale_pos t ab).le)
    (inv_pos.mpr (cosh_pos _)).le).trans (window_comparison s t ab)

/-- Countable testing, with a continuous law. The block may overlap the
outside tests; their barriers and their times are arbitrary. -/
theorem kac_window_block_cost : ∃ K:ℝ,0≤K ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)),
    ∀{ι κ:Type} [Countable ι] [Countable κ] (u:ℝ) (t:ι→ℝ) (x:κ→ℝ) (b₀:ι→ℝ) (k:κ→ℝ),
    (∀j,x j∈Icc u (u+1))→(∀j,a≤exp (x j) ∧ exp (x j)≤b)→(∀j,0≤k j)→
    let A: Set Q.Ω := {w|∀i,Q.X (t i) w≤b₀ i}
    let B:=fun d:ℝ=>{w|∀j,Q.X (x j) w≤k j+d}
    (∀e:ℝ,0≤e→Q.μ.real (A∩B e)≤exp (K*min e 1)*Q.μ.real (A∩B 0)) ∧
    (∀e:ℝ,0≤e→e≤1→Q.μ.real (A∩B 0)-Q.μ.real (A∩B (-e))≤K*e*Q.μ.real (A∩B 0)) := by
  obtain ⟨L⟩:=path_exists continuous_stationary_reference
  obtain ⟨p,hp,p1,W⟩:=bounded_negative_countable L
  refine ⟨-log p,neg_nonneg.mpr (log_nonpos hp.le p1),?_⟩
  intro a b ha hab Q ι κ _ _ u t x b₀ k unit band hc
  have pos:=window_cov_nonneg (show a<b by linarith only [ha,hab]) Q
  have one:=W ha hab Q u x unit band
  constructor
  · intro e he
    exact KiwiLean.R007.Gaussian.gaussian_block_price Q.gaussian Q.meas Q.mean pos t x b₀ k hc hp p1 he one
  · intro e he h1
    exact KiwiLean.R007.Gaussian.gaussian_block_band Q.gaussian Q.meas Q.mean pos t x b₀ k hc hp he h1 one
#print axioms kac_window_block_cost
end KiwiLean.R033
