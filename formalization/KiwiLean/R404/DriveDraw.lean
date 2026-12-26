import KiwiLean.R404.DriveReconstruct
import KiwiLean.R404.DriveTerminalFit
import KiwiLean.R404.DriveModulus

/-! A grid of independently continued increments controls every
preterminal lift on the same field, uniformly in the independent
continuation samples. An arbitrary small perturbation of the grid
data is allowed. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace Polygon
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b)
    {m T : ℕ} {h δ e : ℝ}

def sampleGrid (m : ℕ) (δ : ℝ) :=
  continued P.toPlan (fun i : Fin m => line δ i) (fun i => line δ (i.val+1))

theorem approx {ω : Config} (z : Fin m → ℝ) (dp : 0 < δ) (hp : 0 ≤ h)
    (wide : T ≤ line δ m) (calm : ω ∉ bad P.toPlan T h δ)
    {s : ℝ} (sp : 0 ≤ s) (st : s ≤ T) (early : s ≤ P.clock ω U.ncard) :
    |path h δ (sampleGrid P m δ (ω,z)) s - driver P.toPlan ω s| ≤ 2*h := by
  have zero : driver P.toPlan ω 0 = 0 := by
    have e := P.real_lift ω 0 (Nat.zero_le _)
    rw [ChartPlan.start,P.clock_zero,Finset.sum_range_zero] at e
    exact e
  have bound (u v : ℝ) (up : 0 ≤ u) (uv : u ≤ v) (vs : v ≤ s) (small : v-u ≤ δ) :
      |driver P.toPlan ω v - driver P.toPlan ω u| ≤ h := by
    refine le_of_not_ge fun high => calm ⟨v,⟨up.trans uv,vs.trans st⟩,u,
      ⟨up,uv.trans (vs.trans st)⟩,?_,high⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr uv)]
  have fit (i : Fin m) (le : line δ (i.val+1) ≤ s) :
      sampleGrid P m δ (ω,z) i =
        driver P.toPlan ω (line δ (i.val+1)) - driver P.toPlan ω (line δ i) := by
    have t : line δ (i.val+1) ≤ time P.toPlan ω U.ncard := le.trans early
    have u : line δ i ≤ time P.toPlan ω U.ncard :=
      (show line δ i ≤ line δ (i.val+1) by rw [next];linarith).trans t
    simp [sampleGrid,continued,residual,min_eq_left t,min_eq_left u]
  have result := (reconstruct dp hp sp zero bound (sampleGrid P m δ (ω,z)) fit).1
  rwa [min_eq_left (st.trans wide)] at result

theorem close {ω : Config} (z : Fin m → ℝ) (dp : 0 < δ) (hp : 0 ≤ h)
    (wide : T ≤ line δ m) (calm : ω ∉ bad P.toPlan T h δ)
    {y : Fin m → ℝ} (pert : ∀ i, |y i - sampleGrid P m δ (ω,z) i| ≤ e)
    (noise : m*e ≤ h) (tiny : (m*h/δ)*(2*mesh ε^2) ≤ h) :
    P.closeDriver ω (path h δ y) T (4*h) := by
  intro j hj v hv vt
  have sp := (P.clock_zero ω).symm.trans_le (P.clock_mono ω (Nat.zero_le j))
  have a := approx P z dp hp wide calm sp (hv.1.trans vt) (P.clock_mono ω hj)
  have b := (stable pert h δ (P.clock ω j)).trans noise
  have c := path_lip hp dp y v (P.clock ω j)
  rw [abs_of_nonneg (sub_nonneg.mpr hv.1)] at c
  have d := c.trans ((mul_le_mul_of_nonneg_left
    ((sub_le_sub hv.2 (le_refl _)).trans (P.duration_bounds ω j).2) (by positivity)).trans tiny)
  rw [ChartPlan.start]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,
    (abs_le.mp b).2,(abs_le.mp d).1,(abs_le.mp d).2]

end Polygon
#print axioms Polygon.close

end
end KiwiLean.R404.Triangular.Drive
