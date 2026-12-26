import KiwiLean.R404.DriveInset

/-! For any fixed dilation the inner rhombi can be chosen at exactly
its odd mesh sizes. Their distances from all walls grow linearly. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Inset
open White

variable {m w : ℕ}

variable {d K : ℕ}

def stride (K d n : ℕ) := (n-n/(K+2)-1)/(2*d)

def side (K d n : ℕ) := odd (d*stride K d n)

def space (K d n : ℕ) := (n-side K d n)/2

theorem half (K n : ℕ) : 2*(n/(K+2)) ≤ n :=
  (Nat.mul_le_mul_right _ (by omega : 2 ≤ K+2)).trans (Nat.mul_div_le _ _)

theorem grow (K : ℕ) (dp : 0 < d) : Tendsto (stride K d) atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  filter_upwards [eventually_ge_atTop (2*(u*(2*d))+2)] with n h
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mpr
  have := half K n
  omega

theorem margin (K : ℕ) (dp : 0 < d) :
    ∀ᶠ n in atTop, Gap n (side K d n) (space K d n) ∧
      n/(2*(K+2)) ≤ space K d n ∧ space K d n + 1 ≤ n/(K+2) := by
  filter_upwards [eventually_ge_atTop ((2*d+2)*(K+2))] with n big
  have l := (Nat.le_div_iff_mul_le (by omega : 0 < K+2)).mpr big
  have h := half K n
  have a := Nat.mul_div_le (n-n/(K+2)-1) (2*d)
  have b := Nat.mod_add_div (n-n/(K+2)-1) (2*d)
  have c := Nat.mod_lt (n-n/(K+2)-1) (by omega : 0 < 2*d)
  have r : side K d n = (2*d)*((n-n/(K+2)-1)/(2*d))+1 := by
    unfold side odd stride
    rw [mul_assoc]
  rw [mul_comm 2 (K+2),← Nat.div_div_eq_div_mul]
  unfold space
  exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩

#print axioms grow
#print axioms margin

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
