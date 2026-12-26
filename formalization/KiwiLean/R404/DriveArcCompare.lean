import KiwiLean.R404.DriveArcHit

/-! One-round bound on the auxiliary angular correction, relative
to the clipped angular ODE started at any fixed angle c. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

namespace TrackArc
open ChartPlan
variable {U : Set Site} {ε K A M b p : ℝ} {P : ChartPlan U ε K A M b}
    (T : TrackArc P p) (ω : Config)


variable {d L ρ c : ℝ} {a f : ℝ → ℝ}
def gap (c : ℝ) (f : ℝ → ℝ) (j : ℕ) :=
  |T.correction ω j - c - f (clock P ω j)|

theorem compare (h : Reference d L (fun x => a x + c) f)
    (dp : 0 < d) (ds : d ≤ 1/4) (ep : 0 < ε) (kp : 3072 ≤ K)
    (ap : 384 ≤ A) (ak : A ≤ K) (thin : 2*K*mesh ε ≤ d/10)
    (low : ∀ t ∈ Icc 0 L, -ρ ≤ a t + c + f t)
    {j : ℕ} (hj : j < T.hit ω d) (ht : clock P ω (j+1) ≤ L)
    (near : ∀ v ∈ Icc (clock P ω j) (clock P ω (j+1)), |a v - ChartPlan.start P ω j| ≤ ρ) :
    T.gap ω c f (j+1) ≤ max (T.gap ω c f j) (slack d ρ (mesh ε) K) +
      penalty d (mesh ε) A (inc P ω j) (fee P ω j) := by
  let s := clock P ω j
  let t := clock P ω (j+1)
  have st : s ≤ t := clock_mono P ω (Nat.le_succ j)
  have sp : 0 ≤ s := (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le _))
  have dl : d ≤ π := by linarith [Real.two_le_pi]
  have sec : ∃ v ∈ Icc s t, f t - f s = angular d (a v + c + f v) * inc P ω j := by
    rcases st.eq_or_lt with same|lt
    · refine ⟨s,left_mem_Icc.mpr st,?_⟩
      change f t - f s = _ * (t-s)
      rw [same,sub_self,sub_self,mul_zero]
    obtain ⟨v,hv,e⟩ := h.secant sp lt ht
    exact ⟨v,Ioo_subset_Icc_self hv,e⟩
  obtain ⟨v,hv,e⟩ := sec
  let u := mesh ε
  have up : 0 < u := mesh_pos ep
  have tick : t-s ≤ 2*u^2 := (duration_bounds P ω j).2
  have osc : |f v-f s| ≤ π/d*(2*u^2) := (h.bound dp dl sp hv.1 (hv.2.trans ht)).trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub hv.2 (le_refl s)).trans tick) (by positivity))
  have near' := near v hv
  have eq : |T.angle ω j - (a v + c + f v) - (T.correction ω j - c - f s)| ≤
      ρ + π/d*(2*u^2) := by
    rw [correction]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp near').1,(abs_le.mp near').2,
      (abs_le.mp osc).1,(abs_le.mp osc).2]
  have wide := T.before ω d hj
  have safe : T.angle ω j ≤ 2*π-d := sub_le_sub_left wide.le _
  have lb : -(ρ+π/d*(2*u^2)) ≤ a v + c + f v :=
    (neg_le_neg (le_add_of_nonneg_right (by positivity))).trans
      (low v ⟨sp.trans hv.1,hv.2.trans ht⟩)
  have tiny : 40*u ≤ d := by linarith only [mul_le_mul_of_nonneg_right kp up.le,up,thin]
  have step := T.angular_step ω ep (by linarith only [ds,tiny]) kp ap
    (by linarith only [thin,ds]) (hj.trans_le (T.hit_bound ω d))
    (tiny.trans (le_sub_comm.mp safe))
  have B := step.balance dp ds up (by linarith only [kp]) (by linarith only [ap]) ak
    thin tick safe lb eq
  rw [← e,show T.correction ω j - c - f s +
    (T.correction ω (j+1)-T.correction ω j) - (f t - f s) =
      T.correction ω (j+1)-c-f t by ring] at B
  exact B

#print axioms compare

end TrackArc

end Shadow

end
end KiwiLean.R404.Triangular.Drive
