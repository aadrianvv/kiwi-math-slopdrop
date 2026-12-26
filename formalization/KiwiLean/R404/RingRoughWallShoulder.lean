import KiwiLean.R404.RingRoughWallCluster

/-! A fixed lattice collar around the conditioning square eventually
sees a constant atlas. When both terminals reach the collar, the
first outside lattice layer already contains many common sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
open Metric
variable {k i : ℕ}

theorem wider_clean (clear : atlasClean k i) (J : ℕ) :
    ∀ᶠ n in atTop, ∀ T : Palette k, ∀ j, ∀ x y : Site,
      latticeDist 0 x ≤ ⌊panelStep i*meshRadius n⌋₊+J →
      latticeDist 0 y ≤ ⌊panelStep i*meshRadius n⌋₊+J →
      x ∈ atlasPanel T (meshRadius n) j → y ∈ atlasPanel T (meshRadius n) j := by
  let d (p : atlas k) := |dist (0:ℝ × ℝ) p.val.1-p.val.2| - panelStep i
  have pos (p : atlas k) : 0 < d p := sub_pos.mpr (clear p)
  have fine (p : atlas k) : ∀ᶠ n in atTop, (J:ℝ) ≤ d p/2*meshRadius n :=
    (mesh_big.const_mul_atTop (half_pos (pos p))).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_all.mpr fine] with n small T j x y hx hy mem
  obtain ⟨p,hp,px⟩ := mem
  have ip := panel_step_pos i
  have np := mesh_pos n
  have near (z : Site) (h : latticeDist 0 z ≤ ⌊panelStep i*meshRadius n⌋₊+J) :
      dist (nativeAxes (scaled (meshRadius n) z)) 0 ≤ panelStep i + d p/2 := by
    rw [dist_zero_right]
    apply (center_in_hole np (show 0 ≤ panelStep i + d p/2 from
      add_nonneg ip.le (half_pos (pos p)).le) z).mpr
    apply h.trans
    apply Nat.le_floor
    rw [Nat.cast_add,add_mul]
    exact add_le_add (Nat.floor_le (mul_nonneg ip.le np.le)) (small p)
  refine ⟨p,hp,?_⟩
  rw [mem_ball] at px ⊢
  have one := dist_triangle 0 (nativeAxes (scaled (meshRadius n) x)) p.val.1
  rw [dist_comm 0 (nativeAxes (scaled (meshRadius n) x))] at one
  have two := dist_triangle (nativeAxes (scaled (meshRadius n) y)) 0 p.val.1
  have cut : panelStep i + d p/2 < |dist (0:ℝ × ℝ) p.val.1-p.val.2| := by
    unfold d
    linarith only [clear p]
  rcases lt_abs.mp cut with h|h
  · linarith only [one,px,h,near x hx]
  linarith only [two,h,near y hy]

theorem shoulder_line {M r : ℕ} (size : M ≤ r) (j : Fin M) :
    let z : Site := ((r:ℤ)+1,j.val)
    latticeDist 0 z ≤ r+1 ∧ z ∉ boxAround 0 r ∧ z ∈ shore (boxAround 0 r) := by
  refine ⟨?_,?_,((r:ℤ),j.val),?_,?_⟩
  · simp only [latticeDist,sub_zero,siteRadius];omega
  · simp only [boxAround,mem_ofPred_eq,latticeDist,sub_zero,siteRadius];omega
  · simp only [boxAround,mem_ofPred_eq,latticeDist,sub_zero,siteRadius];omega
  left
  simp

#print axioms wider_clean
#print axioms shoulder_line
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
