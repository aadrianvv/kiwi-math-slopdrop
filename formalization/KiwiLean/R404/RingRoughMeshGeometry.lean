import KiwiLean.R404.RingRoughMeshRead

/-! Rounding the mesh size moves every bounded physical point by
less than a third of its prescribed buffer. This is uniform in the
shape and scale of the moving charts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter Metric
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude
open scoped Topology Classical

def CloseMesh (B d N : ℝ) : Prop :=
  ∀ z : ℂ, ‖z/(N:ℂ)‖ ≤ B ∨ ‖z/(anchor N:ℂ)‖ ≤ B →
    dist (z/(anchor N:ℂ)) (z/(N:ℂ)) < d

theorem close_mesh (B : ℝ) {d : ℝ} (dp : 0 < d) :
    ∀ᶠ N in atTop, CloseMesh B d N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (anchor_big.const_mul_atTop dp).eventually (eventually_gt_atTop B)] with N np gap
  obtain ⟨le,small⟩ := anchor_bounds np
  have ap : 0 < anchor N := mesh_pos _
  have rp : 0 < N := zero_lt_one.trans_le np
  intro z bound
  have low : ‖z/(N:ℂ)‖ ≤ B := by
    rcases bound with h | h
    · exact h
    refine le_trans ?_ h
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos ap]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ap le
  have eq : z/(anchor N:ℂ)-z/(N:ℂ) = z/(N:ℂ)*((N:ℂ)-anchor N)/(anchor N:ℂ) := by
    have na : (anchor N:ℂ) ≠ 0 := by exact_mod_cast ap.ne'
    have nr : (N:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
    field_simp
  rw [dist_eq_norm,eq,norm_div,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr le),Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap,
    div_lt_iff₀ ap]
  exact ((mul_le_of_le_one_right (norm_nonneg _) (by linarith only [small])).trans low).trans_lt gap

theorem anchor_squeeze {h B : ℝ} {n : ℕ} (big : B+1 ≤ n) (fine : panelStep n ≤ min (h/3) 1)
    {N M : ℝ} (cn : CloseMesh (B+2) (min (h/3) 1) N) (cm : CloseMesh (B+2) (min (h/3) 1) M)
    {S T : PathPanel} (bound : inBox B N S) (room : panelRoom h N M S T) :
    ∃ U : Palette n, S ≤ atlasPanel U (anchor N) ∧ atlasPanel U (anchor M) ≤ T := by
  let d := min (h/3) 1
  have a : d ≤ 1 := min_le_right ..
  have b : d ≤ h/3 := min_le_left ..
  have near (i) (x) (hx : x ∈ S i) :
      dist (KiwiLean.R398.Arm.center x/(anchor N:ℂ)) (KiwiLean.R398.Arm.center x/(N:ℂ)) < d :=
    cn _ (.inl ((bound i x hx).trans (by linarith)))
  have cap : inBox (B+1) (anchor N) S := by
    intro i x hx
    exact (norm_le_norm_add_const_of_dist_le (near i x hx).le).trans (add_le_add (bound i x hx) a)
  apply atlas_squeeze big fine cap
  intro i x hx y hit
  apply room i x hx y
  have yb : ‖KiwiLean.R398.Arm.center y/(anchor M:ℂ)‖ ≤ B+2 := by
    exact (norm_le_norm_add_const_of_dist_le hit.le).trans (by linarith only [cap i x hx,a])
  have nearY := cm _ (.inr yb)
  rw [dist_comm] at nearY
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add nearY
    ((dist_triangle _ _ _).trans_lt (add_lt_add hit (near i x hx)))).trans_le
      (by linarith only [b]))

#print axioms anchor_squeeze
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
