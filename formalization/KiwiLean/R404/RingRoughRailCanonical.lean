import KiwiLean.R404.RingRoughRailSquare

/-! The exact-cut hypothesis is automatic at both roots of the
angular recursion. Saturated subtraction in the hole radius occurs
at only finitely many meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
theorem scaled_cut {d : ℚ} (dp : 0 < (d:ℝ)) {k : ℕ} (kp : 1 ≤ k) (t : ℕ) :
    Slope (fun n => ((k*⌊(d:ℝ)*meshRadius n⌋₊ - t : ℕ) : ℤ)) ((k*d:ℚ):ℝ) := by
  have sm := ((Slope.floor d).mul k).add (-(t:ℤ))
  rw [Int.cast_natCast] at sm
  rw [Rat.cast_mul,Rat.cast_natCast]
  apply sm.congr'
  filter_upwards [(tendsto_nat_floor_atTop.comp (mesh_big.const_mul_atTop dp)).eventually
    (eventually_ge_atTop t)] with n high
  have big : t ≤ k*⌊(d:ℝ)*meshRadius n⌋₊ := le_trans
    (show t ≤ ⌊(d:ℝ)*meshRadius n⌋₊ from high) (Nat.le_mul_of_pos_left _ kp)
  simp only [Nat.cast_sub big,Nat.cast_mul,
    Int.natCast_floor_eq_floor (mul_nonneg dp.le (mesh_pos n).le),sub_eq_add_neg]

theorem canonical_punch {F : Finset Pixel} (gen : GenericRaster F)
    {d : ℚ} (dp : 0 < (d:ℝ)) {k : ℕ} (kp : 1 ≤ k) (t : ℕ) :
    Canonical (remove (pixels F) (box (fun _ => 0)
      (fun n => k*⌊(d:ℝ)*meshRadius n⌋₊ - t))) := by
  have sp : 0 < ((k*d:ℚ):ℝ) := by rw [Rat.cast_mul,Rat.cast_natCast];positivity
  have lim := scaled_cut dp kp t
  exact ((stamped_pixels lim gen).remove (stamped_box lim sp)).canonical

theorem canonical_portals {z : ℕ → Site} {M : PortalCutoff} {H : Probe}
    (mem : H ∈ portals z M) : Canonical H.D := by
  simp only [portals,mem_iUnion,mem_range] at mem
  obtain ⟨v,u,a,vu,ap,_,C,_,m,_,⟨b,i,j⟩,rfl⟩ := mem
  have lp : 0 < C*m := by have := i.isLt; omega
  let d : ℚ := a/(C*m:ℕ)
  have val : (d:ℝ) = (a:ℝ)/(C*m:ℕ) := by simp [d]
  have dp : 0 < (d:ℝ) := by rw [val]; positivity
  have ok := canonical_punch (F:=Rim.portalGrid v u vu)
    (Rim.flat_disk vu).choose_spec.1 dp lp 1
  simp only [val,div_mul_eq_mul_div] at ok
  exact ok

theorem canonical_panels {H : Probe} (mem : H ∈ panels) : Canonical H.D := by
  simp only [panels,mem_iUnion,mem_range] at mem
  obtain ⟨k,i,_,T,j,rfl⟩ := mem
  let d : ℚ := ((i:ℚ)+1)⁻¹
  have val : (d:ℝ) = panelStep i := by simp [d,panelStep]
  have dp : 0 < (d:ℝ) := by rw [val]; exact panel_step_pos i
  have eq : colors T 0 = pixels (entries T) := by
    rw [entries,pixels,Finset.image_image];rfl
  have ok := canonical_punch (entries_ok T) dp (k:=1) le_rfl 0
  simp only [val,one_mul,Nat.sub_zero,← eq] at ok
  exact ok

#print axioms canonical_portals
#print axioms canonical_panels
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
