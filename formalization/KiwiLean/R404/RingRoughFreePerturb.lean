import KiwiLean.R404.RingRoughFreeBudget

/-! The perturbed and exact events agree with high probability
on the same field. The estimate is valid for both colors before and
after taking the complement used to make each test increasing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {D P Q : Rect} {K n m j k : ℕ} {ε : ℝ}

theorem scale_inside (p : P.inside D) (n : ℕ) : (stretch P n).inside (stretch D n) :=
  ⟨mul_le_mul_of_nonneg_right p.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right p.2.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right p.2.2.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right p.2.2.2 (Int.natCast_nonneg n)⟩

theorem size_paid (mp : 0 < m) (small : j*m ≤ K) (n : ℕ) :
    j*n ≤ cellsAt (meshRadius (K*n)) (1/(m:ℝ)) := by
  apply Nat.le_floor
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast mp : 0 < (m:ℝ))]
  unfold meshRadius
  push_cast
  have sm : j*n*m ≤ K*n := by rw [mul_right_comm];exact Nat.mul_le_mul_right _ small
  exact_mod_cast sm.trans (Nat.le_succ _)

theorem Geometry.perturb (h : Geometry D P Q) (b : Bool) (jp : 0 < j) (kp : 0 < k)
    (ep : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      mass (errors (event D P Q b (K*n))
        (event (stretch D K) (move D P K j) (move D Q K k) b n)) ≤ ε := by
  obtain ⟨m,mp,c⟩ := ((eventually_gt_atTop (0:ℕ)).and (cheap D (half_pos ep))).exists
  obtain ⟨N,ok⟩ := eventually_atTop.mp c
  filter_upwards [eventually_gt_atTop (2*(j+k)),eventually_ge_atTop (j*m),
    eventually_ge_atTop (k*m)] with K sm a d
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n big np
  have Kp : 0 < K := by omega
  have pos := Nat.mul_pos Kp np
  have budget := ok (K*n) (big.trans (Nat.le_mul_of_pos_left n Kp))
  have h' := h.moved sm jp kp
  have inside := scale_inside h'.first n
  have last := scale_inside h'.last n
  rw [twice] at inside last
  have charge1 := budget _ _ inside last (h'.src.active.at_scale n) (h'.dst.active.at_scale n)
    (fun _ hx _ hy => moved_gap h sm np hx hy)
  have charge2 := budget _ _ (scale_inside h.first _) (scale_inside h.last _)
    (h.src.active.at_scale _) (h.dst.active.at_scale _) (fun _ hx _ hy =>
      (stretch_gap h.off pos hx hy).trans (by omega))
  obtain ⟨p,q⟩ := Exact.moved (K:=K) D P (size_paid mp a n)
  obtain ⟨u,v⟩ := Exact.moved (K:=K) D Q (size_paid mp d n)
  have f := (measureReal_mono (μ:=siteLaw critical) (loss_sub q v (stretch D (K*n)) b)).trans charge1
  have g := (measureReal_mono (μ:=siteLaw critical) (loss_sub p u (stretch D (K*n)) b)).trans charge2
  have total := (measureReal_union_le ..).trans ((add_le_add f g).trans_eq (add_halves ε))
  unfold event signed
  split
  · simpa only [openPath,twice,errors,mass] using total
  simp only [openPath,twice,errors,mass]
  apply le_trans (measureReal_mono _) total
  tauto_set

#print axioms Geometry.perturb

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
