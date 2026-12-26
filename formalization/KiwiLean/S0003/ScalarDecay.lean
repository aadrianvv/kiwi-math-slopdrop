import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! Dissipation with a uniform bound near zero. No continuity
of killed trajectories at the initial time is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Rayleigh

theorem scalar_decay {f E : ℝ → ℝ} {a V : ℝ}
    (b : ∀ t, 0 ≤ t → f t ≤ V)
    (d : ∀ t, 0 < t → HasDerivAt f (-E t) t)
    (e : ∀ t, 0 < t → a * f t ≤ E t)
    {t : ℝ} (tp : 0 ≤ t) : f t ≤ V * exp (-a*t) := by
  rcases tp.eq_or_lt with rfl|p
  · simpa only [mul_zero,exp_zero,mul_one] using b 0 le_rfl
  let G := fun s => f s * exp (a*s)
  let G' := fun s => (a * f s - E s) * exp (a*s)
  have D (s : ℝ) (sp : 0 < s) : HasDerivAt G (G' s) s := by
    have H := (d s sp).mul (((hasDerivAt_id' s).const_mul a).exp)
    exact H.congr_deriv (by unfold G'; ring)
  have M : AntitoneOn G (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := G') (convex_Ioi _)
    · exact fun s sp => (D s sp).continuousAt.continuousWithinAt
    · exact fun s sp => (D s (interior_subset sp)).hasDerivWithinAt
    exact fun s sp => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (e s (interior_subset sp))) (exp_pos _).le
  have H : G t ≤ V := by
    have L : Tendsto (fun s => V * exp (a*s)) (𝓝[>] (0:ℝ)) (𝓝 V) := by
      simpa [Pi.mul_def] using
        (((continuous_const.mul (continuous_const.mul continuous_id').rexp :
          Continuous (fun s : ℝ => V * exp (a*s))).continuousAt (x := 0)).continuousWithinAt
          (s := Ioi 0)).tendsto
    apply ge_of_tendsto L
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with s sp q
    exact (M sp p (show s < t from q).le).trans (mul_le_mul_of_nonneg_right (b s (show 0 < s from sp).le) (exp_pos _).le)
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact H

end Rayleigh
end KiwiLean.S0003
