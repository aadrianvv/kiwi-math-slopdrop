import KiwiLean.R404.RingRoughBarComb
import KiwiLean.R404.RingRoughBarCount

/-! The same successive choices of integer refinements work
for any fixed finite list of tests. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

theorem scale {m M : ℕ} (mp : 0 < m) (large : 6 < M) : 2*reach m < M*m := by
  have h := Nat.mul_le_mul_right m (show 7 ≤ M by omega)
  unfold reach
  omega

theorem cheap_comb (T : Query) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      mass (errors (T.vote (M*m*n)) (comb T (M*m) m n)) ≤ ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨j,jp,c⟩ := ((eventually_gt_atTop (0:ℕ)).and (cheap T.D e)).exists
  obtain ⟨N,ok⟩ := eventually_atTop.mp c
  have h := T.geometry
  filter_upwards [eventually_gt_atTop 6,eventually_ge_atTop (3*j)] with M large much
  filter_upwards [low h.src.active M e,low h.dst.active M e,eventually_gt_atTop 0] with m p q mp
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n big np
  have sm := scale mp large
  have kp : 0 < M*m := by omega
  have pos := Nat.mul_pos kp np
  have enough : reach m*j ≤ M*m := by
    have le := Nat.mul_le_mul_right j (show reach m ≤ 3*m by unfold reach;omega)
    rw [mul_right_comm] at le
    exact le.trans (Nat.mul_le_mul_right m much)
  have pay := ok (M*m*n) (big.trans (Nat.le_mul_of_pos_left n kp)) _ _
    (scale_inside h.first _) (scale_inside h.last _)
    (h.src.active.at_scale _) (h.dst.active.at_scale _)
    (fun _ hx _ hy => (stretch_gap h.off pos hx hy).trans (by omega))
  have sub := discrepancy T (by omega : reach m < M*m) mp np (size_paid jp enough n)
  apply (measureReal_mono sub).trans
  exact (measureReal_union_le ..).trans ((add_le_add
    ((measureReal_union_le ..).trans (add_le_add ((bad_price _ _ np _).trans p)
      ((bad_price _ _ np _).trans q))) pay).trans_eq (by ring))

#print axioms cheap_comb

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
