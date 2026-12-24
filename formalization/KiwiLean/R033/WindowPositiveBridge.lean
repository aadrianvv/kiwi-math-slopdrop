import KiwiLean.R033.WindowPositiveInput
import KiwiLean.R033.WindowExcision
import KiwiLean.R033.SechCompact
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open KiwiLean.P4b.Gauss Set ProbabilityTheory MeasureTheory Filter Real Finset
theorem physical_window_mass_pos {a b:ℝ}(p:0<a)(ab:a<b)(Q:PathLaw (windowKernel a b))
    (S:Set ℝ)(range:∀x∈S,a≤exp x ∧ exp x≤b)(k:ℝ→ℝ)(hk:∀x∈S,0≤k x):
    0<Q.μ.real (below Q.X S k):=by
  obtain ⟨L⟩:=path_exists continuous_stationary_reference
  let T:=log b-log a
  have t0:0≤T:=sub_nonneg.mpr (Real.log_le_log p ab.le)
  have comp:below Q.X (Icc (log a) (log a+T)) 0 ⊆ below Q.X S k:=by
    intro w h x hx
    apply (h x ?_).trans (hk x hx)
    obtain ⟨l,r⟩:=range x hx
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log p l
    · have u:=Real.log_le_log (exp_pos x) r
      rw [Real.log_exp] at u;dsimp only [T];linarith
  exact ((sech_survival_pos L t0).trans_le (window_interval_lower L p.le ab Q (log a) t0)).trans_le (measureReal_mono comp)


theorem window_positive_ready : WindowPositiveInput := physical_window_mass_pos
#print axioms window_positive_ready
end KiwiLean.R033
