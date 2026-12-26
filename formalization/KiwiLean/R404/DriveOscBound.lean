import KiwiLean.R404.DriveEqui

/-! The one-unit oscillation bound and the initial condition
give pointwise compactness at every point of the chosen horizon. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem Osc.bound {T δ : ℝ} {a : ℝ → ℝ} (h : Osc T 1 δ a) (az : a 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) (len : t ≤ k*δ) : |a t| ≤ k := by
  induction k generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at len
    rw [le_antisymm len ht.1,az,abs_zero,Nat.cast_zero]
  | succ k ih =>
    push_cast at len ⊢
    by_cases small : t ≤ k*δ
    · exact (ih ht small).trans (le_add_of_nonneg_right zero_le_one)
    have pos : 0 < δ := by
      by_contra! no
      exact small ((len.trans (by linarith only [no] : (k+1:ℝ)*δ ≤ k*δ)))
    have kt := (lt_of_not_ge small).le
    have mem : (k:ℝ)*δ ∈ Icc 0 T := ⟨by positivity,kt.trans ht.2⟩
    have p := h t ht _ mem (by rw [abs_of_nonneg (sub_nonneg.mpr kt)];linarith)
    have b := ih mem le_rfl
    have e := abs_add_le (a t - a (k*δ)) (a (k*δ))
    rw [sub_add_cancel] at e
    linarith only [p,b,e]

namespace Calm
variable {T : ℝ} {a : ℕ → ℝ → ℝ} (h : Calm T a)
include h

theorem point {u : Ultrafilter ℕ} (tail : (u : Filter ℕ) ≤ atTop)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ x : ℝ, Tendsto (fun n => a n t) u (𝓝 x) := by
  obtain ⟨δ,p,good⟩ := h.2 1 zero_lt_one
  obtain ⟨k,large⟩ := exists_nat_gt (t/δ)
  obtain ⟨x,_,e⟩ := (isCompact_closedBall (0:ℝ) k).ultrafilter_le_nhds'
    (Ultrafilter.map (fun n => a n t) u) (by
      apply Ultrafilter.mem_map.mpr
      filter_upwards [good.filter_mono tail] with n hn
      change a n t ∈ closedBall (0:ℝ) k
      rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
      exact hn.bound (h.1 n) ht k ((div_lt_iff₀ p).mp large).le)
  exact ⟨x,e⟩

end Calm
#print axioms Calm.point

end
end KiwiLean.R404.Triangular.Drive
