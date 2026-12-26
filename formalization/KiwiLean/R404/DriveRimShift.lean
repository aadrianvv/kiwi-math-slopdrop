import KiwiLean.R404.DriveArcSide
import KiwiLean.R404.RingRoughFreeAll

/-! Move just the first terminal into the interior, preserving the
second terminal exactly on the wall. The displacement is shared by
all segments so that common points stay common. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSRoom.Signals
namespace Margin
variable {K : ℕ} {D Q : Rect} {c : Bool} {x : Site}

def relocate (D : Rect) (K : ℕ) (x : Site) : Site :=
  (change K 1 D.xhi x.1,change K 1 D.yhi x.2)

theorem move_keep (h : x ∈ P.sites) (sm : 2 < K) (D : Rect) :
    relocate D K x ∈ (Exact.move D P K 1).sites := by
  have monotone (u : ℤ) : Monotone (change K 1 u) :=
    StrictMono.monotone (fun _ _ lt => change_lt sm lt)
  exact ⟨monotone _ h.1,monotone _ h.2.1,monotone _ h.2.2.1,monotone _ h.2.2.2⟩

theorem shift_price (h : Geometry D P Q) (c : Bool) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Exact.mass (errors (event D P Q c (K*n))
        (event (stretch D K) (Exact.move D P K 1) (stretch Q K) c n)) ≤ ε := by
  obtain ⟨m,mp,cost⟩ := ((eventually_gt_atTop (0:ℕ)).and (cheap D (half_pos ep))).exists
  obtain ⟨N,ok⟩ := eventually_atTop.mp cost
  filter_upwards [eventually_gt_atTop 2,eventually_ge_atTop m] with K sm high
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n big np
  have kp : 0 < K := by omega
  have pos := Nat.mul_pos kp np
  have budget := ok (K*n) (big.trans (Nat.le_mul_of_pos_left n kp))
  have inside := scale_inside (move_inside h.src h.first h.size (j:=1) sm one_pos).inside n
  rw [Exact.twice] at inside
  have last := scale_inside h.last (K*n)
  have tail := h.dst.active.at_scale (K*n)
  have gap {z y : Site} (m : z ∈ (stretch (Exact.move D P K 1) n).sites)
      (w : y ∈ (stretch Q (K*n)).sites) : K*n ≤ 2*latticeDist z y := by
    have eq : Exact.move D Q K 0 = stretch Q K := by simp [Exact.move,change,stretch]
    exact moved_gap (j:=1) (k:=0) h sm np m (by rwa [eq,Exact.twice])
  have charge1 := budget _ _ inside last ((move_segment h.src D (j:=1) sm).active.at_scale n)
    tail (fun _ hx _ hy => gap hx hy)
  have charge2 := budget _ _ (scale_inside h.first _) last (h.src.active.at_scale _) tail
    (fun _ hx _ hy => (stretch_gap h.off pos hx hy).trans (by omega))
  obtain ⟨p,q⟩ := Exact.moved (K:=K) D P (size_paid (j:=1) mp (by simpa using high) n)
  have f := (measureReal_mono (μ:=siteLaw critical)
    (loss_sub q (Rect.self_grow (stretch Q (K*n)) _) (stretch D (K*n)) c)).trans charge1
  have g := (measureReal_mono (μ:=siteLaw critical)
    (loss_sub p (Rect.self_grow (stretch Q (K*n)) _) (stretch D (K*n)) c)).trans charge2
  have total := (measureReal_union_le ..).trans ((add_le_add f g).trans_eq (add_halves ε))
  unfold event signed
  split
  · simpa only [openPath,Exact.twice,errors,Exact.mass] using total
  simp only [openPath,Exact.twice,errors,Exact.mass]
  apply le_trans (measureReal_mono _) total
  tauto_set

#print axioms shift_price

end Margin

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
