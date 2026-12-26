import KiwiLean.R404.RingRoughLiteralClip

/-! A clipped terminal with vanishing physical diameter can be
discarded at every center. Only convergence of scaled endpoints
and separation from the other terminal are used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {H : Probe} {p q : Tile} {f g : Level}

theorem narrow (a : Known (fun n => f n-1)) (b : Known g)
    (sm : ¬Spaced f g) {d : ℝ} (pos : 0 < d) :
    ∀ᶠ n in atTop, g n - f n ≤ ⌊d*meshRadius n⌋ := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,k⟩ := b
  have s : Slope f x := by simpa only [sub_add_cancel] using h.add 1
  have lt : y ≤ x := le_of_not_gt fun gt => sm (s.wide k gt)
  exact (k.minus s).order (Slope.floor d) (by linarith)

theorem Rated.long (a : Rated p) (live : Live p) (far : Remote p q) (ok : ¬Tiny H p q) :
    Long p := by
  by_contra small
  rw [Long,not_or] at small
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at a
  obtain ⟨c,cp,gap⟩ := far
  apply ok
  intro K
  let d := c/((K:ℝ)+1)
  have dp : 0 < d := by unfold d;positivity
  have low := narrow a.1 a.2.1 small.1 dp
  have high := narrow a.2.2.1 a.2.2.2 small.2 dp
  filter_upwards [low,high,live,gap,
    (tendsto_nat_floor_atTop.comp (mesh_big.const_mul_atTop dp)).eventually
      (eventually_ge_atTop (20:ℕ))] with n xl yl present price large
  obtain ⟨x,hx⟩ := present
  let r := ⌊d*meshRadius n⌋₊
  refine ⟨x,r,large,?_,?_⟩
  · have eq : (r:ℤ) = ⌊d*meshRadius n⌋ :=
      Int.natCast_floor_eq_floor (mul_nonneg dp.le (mesh_pos n).le)
    intro z hz _
    rw [boxAround_eq_prod]
    simp only [Rect.sites,Set.mem_ofPred_eq] at hx hz
    simp only [Set.mem_prod,Set.mem_Icc]
    omega
  intro y hy _ near
  have small : (K:ℝ)*r < c*meshRadius n := by
    calc
      _ ≤ (K:ℝ)*(d*meshRadius n) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg dp.le (mesh_pos n).le)) (by positivity)
      _ < ((K:ℝ)+1)*(d*meshRadius n) :=
        mul_lt_mul_of_pos_right (by linarith) (mul_pos dp (mesh_pos n))
      _ = c*meshRadius n := by unfold d; field_simp
  exact small.not_ge ((price x hx y hy).trans (by
    exact_mod_cast (show latticeDist x y ≤ K*r from near)))

#print axioms Rated.long
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
