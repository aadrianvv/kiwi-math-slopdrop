import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Identifies a positive exact amplitude with the customary logarithmic
persistence exponent. In particular two positive asymptotic equivalents
of a single survival function cannot encode two different exponents. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Filter Real
open scoped Topology
theorem log_rate_of_positive_prefactor {F:ℝ→ℝ} {a c:ℝ} (hc:0<c)
    (H:Tendsto (fun t=>exp (a*t)*F t) atTop (𝓝 c)):
    Tendsto (fun t=> -log (F t)/t) atTop (𝓝 a) := by
  have E:Tendsto (fun t:ℝ=>log (exp (a*t)*F t)/t) atTop (𝓝 0):=
    (H.log hc.ne').div_atTop tendsto_id
  have L:Tendsto (fun t:ℝ=>a-log (exp (a*t)*F t)/t) atTop (𝓝 a):=by
    simpa only [sub_zero] using tendsto_const_nhds.sub E
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),H.eventually (lt_mem_nhds hc)] with t ht hF
  have hn:F t≠0:=right_ne_zero_of_mul (ne_of_gt hF)
  rw [log_mul (exp_ne_zero _) hn,log_exp]
  field_simp [ht.ne'] <;> ring
theorem positive_prefactor_unique {F:ℝ→ℝ} {a b c d:ℝ} (hc:0<c) (hd:0<d)
    (H:Tendsto (fun t=>exp (a*t)*F t) atTop (𝓝 c))
    (K:Tendsto (fun t=>exp (b*t)*F t) atTop (𝓝 d)): a=b ∧ c=d := by
  have eq:=tendsto_nhds_unique (log_rate_of_positive_prefactor hc H) (log_rate_of_positive_prefactor hd K)
  subst b
  exact ⟨rfl,tendsto_nhds_unique H K⟩
#print axioms log_rate_of_positive_prefactor
#print axioms positive_prefactor_unique
end KiwiLean.R007.Gaussian
