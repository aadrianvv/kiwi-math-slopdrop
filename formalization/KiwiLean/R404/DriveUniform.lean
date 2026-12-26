import KiwiLean.R404.DriveTerminal

/-! Uniform convergence of reverse conformal maps on every compact
subdisk when clocks converge and driver samples approach a continuous
function. Only the values at the actual round starts need to converge. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem error_small {U t : ℕ → ℝ} {d T e : ℝ} (ep : 0 < e)
    (tiny : Tendsto U atTop (𝓝 0)) (target : Tendsto t atTop (𝓝 T)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, error d T (t n) (U n) ρ < e := by
  have a : Continuous (fun ρ => error d T T 0 ρ) := by
    unfold error budget rate
    fun_prop
  have zero : error d T T 0 0 = 0 := by simp [error,budget,rate]
  have positive : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,p,c⟩ := (positive.and
    ((a.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
      (gt_mem_nhds (zero.trans_lt ep)))).exists
  have f : Continuous (fun q : ℝ × ℝ => error d T q.1 q.2 ρ) := by
    unfold error budget rate
    fun_prop
  have h := (f.tendsto (T,0)).comp (target.prodMk_nhds tiny)
  exact ⟨ρ,p,h.eventually (gt_mem_nhds c)⟩

namespace ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config) (k : ℕ → ℕ)
    {a : ℝ → ℝ} {T : ℝ} (ca : Continuous a)
    (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    (target : Tendsto (fun n => clock (P n) (ω n) (k n)) atTop (𝓝 T))
    (drivers : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ j < k n,
      |a (clock (P n) (ω n) j) - start (P n) (ω n) j| ≤ e)

include ca tiny target drivers in
theorem uniformly_near {ρ : ℝ} (rp : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ j < k n,
      ∀ x ∈ Icc (clock (P n) (ω n) j) (clock (P n) (ω n) (j+1)),
        |a x-start (P n) (ω n) j| ≤ ρ := by
  obtain ⟨d,dp,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (ca.continuousOn (s:=Icc 0 (T+1))))
    (ρ/2) (by positivity)
  have fine : Tendsto (fun n => 2*mesh (ε n)^2) atTop (𝓝 0) := by
    simpa using (tiny.pow 2).const_mul 2
  filter_upwards [target.eventually_lt_const (show T < T+1 by linarith),
    fine.eventually_lt_const dp,drivers _ (half_pos rp)] with n stop sm near j lt x hx
  have p := ((clock_zero (P n) (ω n)).symm.trans_le (clock_mono (P n) (ω n) (Nat.zero_le j)))
  have l := hx.2.trans ((clock_mono (P n) (ω n) lt).trans stop.le)
  have dist : dist x (clock (P n) (ω n) j) < d := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact ((sub_le_sub_right hx.2 _).trans (duration_bounds (P n) (ω n) j).2).trans_lt sm
  have close := u x ⟨p.trans hx.1,l⟩ _ ⟨p,hx.1.trans l⟩ dist
  rw [Real.dist_eq] at close
  exact (abs_sub_le _ _ _).trans ((add_le_add close.le (near j lt)).trans_eq (add_halves _))

include ca tiny target drivers in
theorem conformal_limit (hk : ∀ n, k n ≤ (U n).ncard) {r : ℝ} (rs : r < 1) :
    TendstoUniformlyOn (fun n => back (P n) (ω n) 0 (k n)) (flow a T)
      atTop (closedBall 0 r) := by
  have tp : 0 ≤ T := ge_of_tendsto target (.of_forall fun n =>
    (clock_zero (P n) (ω n)).symm.trans_le (clock_mono (P n) (ω n) (Nat.zero_le _)))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e ep
  have dp := sub_pos.mpr rs
  obtain ⟨ρ,rp,err⟩ := error_small (d:=1-r) ep tiny target
  have size : Tendsto (fun n => 2*mesh (ε n)) atTop (𝓝 0) := by simpa using tiny.const_mul 2
  filter_upwards [size.eventually_lt_const dp,err,uniformly_near P ω k ca tiny target drivers rp]
    with n fine small near z hz
  rw [mem_closedBall,dist_zero_right] at hz
  rw [dist_comm,dist_eq_norm]
  exact (terminal (P n) (ω n) tp ca dp (sub_le_sub_left hz 1) fine.le rp.le (hk n) near).trans_lt small

end ChartPlan
#print axioms ChartPlan.conformal_limit

end
end KiwiLean.R404.Triangular.Drive
