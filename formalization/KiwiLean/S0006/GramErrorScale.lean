import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dimension-uniform simplification of the physical-versus-Gaussian
L¹ bound after dividing by k√n/d. Valid including fixed codimension 3. -/
namespace KiwiLean.S0006
open Filter Real
open scoped Topology

noncomputable def gramRelErr (m : ℝ) : ℝ := 2*sqrt (2/(m-2))+2/(m-2)

theorem normalized_gram_error_bound {n m k d V C err : ℝ}
    (hn : 0<n) (hm : 2<m) (hmn : m≤n) (hk : 0<k) (hd : 3≤d)
    (hV0 : 0≤V) (hV : sqrt n*V≤C)
    (he : err ≤ gramRelErr m * (V*(k*((m-2)/(d-2))))) :
    err/(k*sqrt n/d) ≤ 3*C*gramRelErr m := by
  have hs : 0<sqrt n := sqrt_pos.mpr hn
  have hC0 : 0≤C := (mul_nonneg hs.le hV0).trans hV
  have hd0 : 0<d := by linarith
  have hd2 : 0<d-2 := by linarith
  have hm2 : 0<m-2 := by linarith
  have he0 : 0≤gramRelErr m := by unfold gramRelErr; positivity
  have hr1 : (m-2)/n ≤ 1 := (div_le_one hn).2 (by linarith)
  have hr2 : d/(d-2)≤3 := (div_le_iff₀ hd2).2 (by linarith)
  have heq : gramRelErr m * (V*(k*((m-2)/(d-2)))) / (k*sqrt n/d) =
    gramRelErr m * ((sqrt n * V) * ((m-2)/n) * (d/(d-2))) := by
    field_simp [hs.ne',hk.ne',hd0.ne',hn.ne',hd2.ne']
    ring_nf
    rw [Real.sq_sqrt hn.le]
  calc _ ≤ _ := div_le_div_of_nonneg_right he (by positivity : 0≤k*sqrt n/d)
       _ = _ := heq
       _ ≤ gramRelErr m * (C * 1 * 3) := by
           gcongr
       _ = _ := by ring

theorem gramRelErr_tendsto_zero {m : ℕ→ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => gramRelErr (m n)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n => (2:ℝ)/(m n-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2:ℝ) hm)
  have hs := (continuous_sqrt.tendsto 0).comp hdiv
  simpa [gramRelErr,Function.comp_def] using (hs.const_mul 2).add hdiv

end KiwiLean.S0006
#print axioms KiwiLean.S0006.normalized_gram_error_bound
#print axioms KiwiLean.S0006.gramRelErr_tendsto_zero
