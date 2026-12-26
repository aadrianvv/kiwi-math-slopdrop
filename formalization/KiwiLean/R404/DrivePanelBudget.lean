import KiwiLean.R404.DrivePanelGeometry

/-! Uniform four-wall stability of every interior terminal
in the fixed rhombus, with a physical enlargement chosen first. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

open KiwiLean.R404.GPSRoom GPSPlane
variable {k n : ℕ} {P : Rect}

def chargeAt (k : ℕ) (P : Rect) (n r : ℕ) (s : Side) :=
  Exact.loss (stretch (board k) n) (stretch P n) (stretch (wall k s) n) r

theorem port_budget (kp : 0 < k) {ε : ℝ} (pos : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∃ r : ℕ, r ≤ n ∧ 2*(a*(k*n:ℕ)) ≤ r ∧
      ∀ P, InteriorPort k P → Exact.mass (⋃ s, chargeAt k P n r s) ≤ ε := by
  obtain ⟨m,mp,cost⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (cheap (board k) (show 0 < ε/4 by positivity))).exists
  have two : (2:ℝ) ≤ m := by exact_mod_cast mp
  have p : 0 < 1/(m:ℝ) := by positivity
  have q : (1:ℝ)/m ≤ 1/2 := by gcongr
  let a := (1/(m:ℝ))/(4*k)
  have ap : 0 < a := by unfold a;positivity
  have lower := (cellsAt_scaled meshRadius mesh_pos mesh_big p.le).eventually_const_lt
    (half_lt_self p)
  refine ⟨a,ap,?_⟩
  filter_upwards [cost,lower,eventually_gt_atTop (0:ℕ)] with n good low np
  let r := cellsAt (meshRadius n) (1/(m:ℝ))
  have floor : (r:ℝ) ≤ meshRadius n * (1/(m:ℝ)) :=
    Nat.floor_le (mul_nonneg (mesh_pos n).le p.le)
  have one : (1:ℝ) ≤ n := by exact_mod_cast np
  have upper : (r:ℝ) ≤ n := floor.trans
    ((mul_le_mul_of_nonneg_left q (mesh_pos n).le).trans (by unfold meshRadius;linarith))
  have tiny : 2*(a*(k*n:ℕ)) ≤ r := by
    apply le_trans _ ((lt_div_iff₀ (mesh_pos n)).mp low).le
    have eq : 2*(a*(k*n:ℕ)) = 1/(m:ℝ)/2*n := by
      unfold a
      push_cast
      field_simp
      norm_num
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by unfold meshRadius;linarith) (half_pos p).le
  refine ⟨r,by exact_mod_cast upper,tiny,?_⟩
  intro P pin
  have each (s : Side) : Exact.mass (chargeAt k P n r s) ≤ ε/4 := by
    apply good _ _ (scale_inside pin.inside _) (scale_inside (wall_inside _ s) _)
      (pin.active.at_scale _) ((wall_active _ s).at_scale _)
    intro x hx y hy
    exact (stretch_gap (pin.separate s) np hx hy).trans (by omega)
  apply (measureReal_iUnion_fintype_le _).trans
  apply (Finset.sum_le_sum (fun s _ => each s)).trans
  simp [Side]
  linarith

#print axioms port_budget

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
