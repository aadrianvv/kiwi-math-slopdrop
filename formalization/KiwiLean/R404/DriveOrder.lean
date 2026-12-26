import KiwiLean.R404.DriveCorrection
import KiwiLean.R404.DriveBalance
import KiwiLean.R404.DriveReflect
import KiwiLean.R404.DriveCompare

/-! A physical step compared to the angular equation on its
own time interval. The error budget uses only the supremum distance
between the actual and comparison drivers. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def slack (d ρ u K : ℝ) :=
  2*(ρ+π/d*(2*u^2))+d+(K+2)*u+π/d*(2*u^2)

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def lagGap (f : ℝ → ℝ) (j : ℕ) := |lag P ω j - f (clock P ω j)|

theorem order_step {d T ρ : ℝ} {a f : ℝ → ℝ} (h : Reference d T a f)
    (dp : 0 < d) (ds : d ≤ 1/4) (ep : 0 < ε) (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K)
    (thin : 2*K*mesh ε ≤ d/10) (low : ∀ t ∈ Icc 0 T, -ρ ≤ a t + f t)
    {j : ℕ} (hj : j < layerHit P.toPlan d ω) (ht : clock P ω (j+1) ≤ T)
    (near : ∀ v ∈ Icc (clock P ω j) (clock P ω (j+1)), |a v - start P ω j| ≤ ρ) :
    lagGap P ω f (j+1) ≤ max (lagGap P ω f j) (slack d ρ (mesh ε) K) +
      penalty d (mesh ε) A (inc P ω j) (fee P ω j) := by
  let s := clock P ω j
  let t := clock P ω (j+1)
  have st : s ≤ t := clock_mono P ω (Nat.le_succ j)
  have sp : 0 ≤ s := (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le _))
  have dl : d ≤ π := by linarith [Real.two_le_pi]
  have sec : ∃ v ∈ Icc s t, f t - f s = angular d (a v + f v) * inc P ω j := by
    rcases st.eq_or_lt with same|lt
    · refine ⟨s,left_mem_Icc.mpr st,?_⟩
      change f t - f s = _ * (t-s)
      rw [same,sub_self,sub_self,mul_zero]
    obtain ⟨v,hv,e⟩ := h.secant sp lt ht
    exact ⟨v,Ioo_subset_Icc_self hv,e⟩
  obtain ⟨v,hv,e⟩ := sec
  let u := mesh ε
  have tick : t-s ≤ 2*u^2 := (duration_bounds P ω j).2
  have osc : |f v-f s| ≤ π/d*(2*u^2) := (h.bound dp dl sp hv.1 (hv.2.trans ht)).trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub hv.2 (le_refl s)).trans tick) (by positivity))
  have near' := near v hv
  have eq : |theta P.toPlan ω j - (a v + f v) - (lag P ω j - f s)| ≤
      ρ + π/d*(2*u^2) := by
    rw [lag]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp near').1,(abs_le.mp near').2,
      (abs_le.mp osc).1,(abs_le.mp osc).2]
  have safe : theta P.toPlan ω j ≤ 2*π-d := by
    have H : ¬2*π-theta P.toPlan ω j ≤ d := fun c => hj.not_ge (hit_le P.toPlan (.inr c))
    linarith
  have lb : -(ρ+π/d*(2*u^2)) ≤ a v + f v :=
    (neg_le_neg (le_add_of_nonneg_right (by positivity))).trans
      (low v ⟨sp.trans hv.1,hv.2.trans ht⟩)
  have step := lag_control P ω ep kp (hj.trans_le (hit_bound P.toPlan d ω))
  have B := step.balance dp ds (mesh_pos ep) kp ap ak thin tick safe lb eq
  rw [← e,show lag P ω j - f s + (lag P ω (j+1)-lag P ω j) - (f t - f s) =
      lag P ω (j+1)-f t by ring] at B
  exact B

end ChartPlan
#print axioms ChartPlan.order_step

end
end KiwiLean.R404.Triangular.Drive
