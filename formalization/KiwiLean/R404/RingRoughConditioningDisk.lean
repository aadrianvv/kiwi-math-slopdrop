import KiwiLean.R404.RingRoughCompactSwitch
import KiwiLean.R404.DiskCompare

/-! The exact four-arm ring conditioning at the origin, including the
first exterior sites, is supported strictly inside the deep chart disk.
The same is true of the actual axial square used for the switch. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404 KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

theorem origin_ring_reads (R : ℝ) (s : ℕ) :
    ReadsColors {x | euclideanRadius x < R+2} (Rim.rings R s {0}) := by
  have move {u v : Config} (same : EqOn u v {x | euclideanRadius x < R+2})
      (hit : u ∈ Rim.rings R s {0}) : v ∈ Rim.rings R s {0} := by
    intro i hi
    have iz := Finset.mem_singleton.mp hi
    subst i
    obtain ⟨A⟩ := hit 0 (Finset.mem_singleton_self _)
    have agree (x : Site) (hx : euclideanRadius x < R+2) :
        shiftConfig 0 v x = shiftConfig 0 u x := by
      simpa only [shiftConfig,zero_add] using (same hx).symm
    have low (j : Fin 4) (x : Site) (hx : x ∈ A.trace j) : euclideanRadius x < R :=
      (A.sub j hx).1
    refine ⟨{ A with color := ?_, lastColor := ?_ }⟩
    · intro j x hx
      exact (agree x (by linarith only [low j x hx])).trans (A.color j x hx)
    intro j
    have edge := low j _ (Walk.target_mem (A.path j))
    exact (agree _ (by linarith only [edge,adjacent_euclideanRadius_le (A.edge j)])).trans
      (A.lastColor j)
  exact fun _ _ e => ⟨move e,move e.symm⟩

theorem physical_center_deep {V : Set Site} (D : Pointed V) {x : Site}
    (small : euclideanRadius x ≤ radius V / 5000) :
    x ∈ V ∩ D.deepSites (1/4) := by
  have low : ‖center x‖ ≤ radius V/5000 := by rwa [center_norm]
  have near : ‖center x‖ < radius V/1024 := by linarith only [low,D.pos]
  have vx : x ∈ V := by
    by_contra out
    apply tile_outside out (center_tile x)
    exact center_room D.toDiskMap (by rwa [Metric.mem_ball,dist_zero_right])
  refine ⟨vx,(D.deepSites_iff vx _).mpr ?_⟩
  have ratio : ‖center x‖/radius V ≤ 1/5000 :=
    (div_le_iff₀ D.pos).mpr (by linarith only [low])
  have sq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) D.pos.le) ratio 2
  have err := project_error D.toDiskMap near
  rw [dist_eq_norm] at err
  have upper := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans err)).2
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos] at upper
  rw [relative,norm_mul,norm_inv,D.unit,inv_one,one_mul]
  linarith only [upper,sq,ratio]

theorem physical_square_deep {V : Set Site} (D : Pointed V) {N δ : ℝ}
    (np : 0 < N) (size : N ≤ radius V) (dp : 0 ≤ δ) (ds : δ ≤ 1/10000) :
    boxAround 0 ⌊δ*N⌋₊ ⊆ V ∩ D.deepSites (1/4) := by
  intro x hx
  have low : (latticeDist 0 x:ℝ) ≤ δ*N :=
    (Nat.cast_le.mpr (show latticeDist 0 x ≤ ⌊δ*N⌋₊ from hx)).trans (Nat.floor_le (mul_nonneg dp np.le))
  exact D.physical_center_deep (by
    linarith only [euclideanRadius_le_two_latticeDist_zero x,low,mul_le_mul_of_nonneg_right ds np.le,size])

#print axioms origin_ring_reads
#print axioms physical_square_deep
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
